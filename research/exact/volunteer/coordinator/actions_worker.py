#!/usr/bin/env python3
"""Daily Actions worker: lease one WU, compute it natively, and record trusted golden hashes."""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import threading
import urllib.error
import urllib.request
import uuid
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "py"))
from volunteer import campaign as campaign_module  # noqa: E402
from volunteer import transition  # noqa: E402
from volunteer.formats import PartResult, canon_wu  # noqa: E402
from volunteer.ledger import Ledger  # noqa: E402


class GoldenConflict(Exception):
    def __init__(self, conflicts: list[dict]):
        super().__init__(f"conflicting trusted golden result for part(s) {', '.join(str(x['R']) for x in conflicts)}")
        self.conflicts = conflicts


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def request_json(url: str, *, method: str = "GET", data: dict | None = None,
                 token: str | None = None, timeout: int = 30) -> dict:
    headers = {"Accept": "application/json", "User-Agent": "knot-volunteer-actions-worker"}
    if data is not None:
        headers["Content-Type"] = "application/json"
    if token:
        headers["Authorization"] = f"Bearer {token}"
    body = json.dumps(data).encode() if data is not None else None
    req = urllib.request.Request(url, data=body, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as response:
            return json.loads(response.read())
    except urllib.error.HTTPError as error:
        detail = error.read(2048).decode("utf-8", "replace")
        raise RuntimeError(f"HTTP {error.code}: {detail}") from None


def report_action(base: str, campaign: str, token: str, run_id: str, job: str,
                  status: str, wu: int | None = None, part: int | None = None,
                  total: int | None = None) -> None:
    request_json(f"{base.rstrip('/')}/{campaign}/actions", method="POST", token=token,
                 data={"run_id": run_id, "job": job, "status": status, "wu": wu,
                       "part": part, "total": total})


def golden_plan(parts: list[PartResult], trusted: dict[int, str]) -> tuple[list[PartResult], list[dict]]:
    """Return new trusted parts and any canon conflicts, without mutating the ledger."""
    additions = []
    conflicts = []
    for part in parts:
        old = trusted.get(part.R)
        canon = part.canon()
        if old is None:
            additions.append(part)
        elif old != canon:
            conflicts.append({"R": part.R, "existing_canon": old, "reported_canon": canon})
    return additions, conflicts


def append_ndjson(path: Path, record: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as file:
        file.write(json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n")


def record_golden(campaign, ledger: Ledger, parts: list[PartResult], *,
                  run_id: str, commit_sha: str, ledger_commit_sha: str,
                  engine_hash: str, binary_hash: str, wu: int) -> str:
    """Append idempotent trusted part hashes or record a conflict without replacing a golden."""
    additions, conflicts = golden_plan(parts, ledger.trusted())
    now = utc_now()
    provenance = {
        "wu": wu, "run_id": run_id, "commit_sha": commit_sha,
        "ledger_commit_sha": ledger_commit_sha, "engine_sha256": engine_hash,
        "binary_sha256": binary_hash, "canon_wu": canon_wu(parts), "time": now,
    }

    def update_status() -> None:
        state, status = transition.decide(
            campaign, ledger.results(), ledger.trusted(), ledger.ringers(),
            os.environ.get("VOL_SECRET") or None, datetime.now(timezone.utc),
            ledger.golden_conflicts(),
        )
        ledger.write_state(state)
        ledger.write_status(status)

    if conflicts:
        path = ledger.dir / "golden-conflicts.ndjson"
        previous = {
            (int(row["R"]), row["existing_canon"], row["reported_canon"])
            for row in ledger._read_ndjson(path)
        }
        for conflict in conflicts:
            key = (conflict["R"], conflict["existing_canon"], conflict["reported_canon"])
            if key not in previous:
                append_ndjson(path, {**conflict, **provenance, "time": now})
                previous.add(key)
        append_ndjson(ledger.dir / "golden-runs.ndjson", {**provenance, "outcome": "conflict"})
        update_status()
        raise GoldenConflict(conflicts)

    for part in additions:
        ledger.append_trusted(part.R, part.canon(), run_id, source="actions-golden",
                              commit_sha=commit_sha, ledger_commit_sha=ledger_commit_sha,
                              engine_sha256=engine_hash, binary_sha256=binary_hash)
    append_ndjson(ledger.dir / "golden-runs.ndjson", {
        **provenance, "outcome": "recorded" if additions else "duplicate",
    })
    update_status()
    return "recorded" if additions else "duplicate"


def run_campaign(campaign_path: Path, binary: str) -> bool:
    base = os.environ.get("VOL_COORDINATOR_URL", "").rstrip("/")
    coordinator_token = os.environ.get("VOL_COORDINATOR_TOKEN", "")
    if not base or not coordinator_token:
        raise RuntimeError("VOL_COORDINATOR_URL and VOL_COORDINATOR_TOKEN must be configured")

    run_id = os.environ.get("GITHUB_RUN_ID", "")
    commit_sha = os.environ.get("GITHUB_SHA", "")
    ledger_commit_sha = os.environ.get("VOL_LEDGER_COMMIT", "")
    is_sha = lambda value: len(value) in (40, 64) and all(c in "0123456789abcdef" for c in value.lower())
    if not run_id or not is_sha(commit_sha) or not is_sha(ledger_commit_sha):
        raise RuntimeError("GitHub run, repository commit, and ledger commit provenance are required")

    campaign = campaign_module.load(campaign_path)
    cid = campaign.id
    client_id = uuid.uuid4().hex + uuid.uuid4().hex[:16]
    claim = request_json(
        f"{base}/{cid}/claim", method="POST", token=coordinator_token,
        data={"clientId": client_id},
    ).get("lease")
    if not claim:
        print(f"{cid}: no unleased first-pass WU available")
        return False

    wu = int(claim["wu"])
    job = f"{cid}-golden-wu-{wu}"
    binary_hash = hashlib.sha256(Path(binary).read_bytes()).hexdigest()
    engine_hash = str(campaign.engine["sha256_wasm"])
    stopping = threading.Event()
    heartbeat_error: list[Exception] = []
    progress = {"done": 0, "total": len(campaign_module.wu_parts(campaign, wu)), "part": None}

    def heartbeat() -> None:
        while not stopping.wait(60):
            try:
                request_json(
                    f"{base}/{cid}/heartbeat", method="POST", token=coordinator_token,
                    data={"clientId": client_id, "leaseId": claim["id"], "token": claim["token"],
                          "progress": progress["done"], "total": progress["total"],
                          "part": progress["part"]},
                )
            except Exception as error:
                heartbeat_error.append(error)
                return

    worker = threading.Thread(target=heartbeat, daemon=True)
    worker.start()
    try:
        report_action(base, cid, coordinator_token, run_id, job, "running", wu,
                      total=progress["total"])
        parts = []
        for R in campaign_module.wu_parts(campaign, wu):
            if heartbeat_error:
                raise RuntimeError(f"coordinator lease lost: {heartbeat_error[0]}")
            progress["part"] = R
            report_action(base, cid, coordinator_token, run_id, job, "running", wu, R,
                          progress["total"])
            command = [binary, str(campaign.N), str(R)]
            if campaign.P:
                command.append(str(campaign.P))
            result = subprocess.run(command, capture_output=True, check=False)
            part = PartResult(
                campaign.N, R, campaign.P, result.returncode,
                result.stdout.decode("utf-8"), result.stderr.decode("utf-8"),
            )
            if result.returncode:
                raise RuntimeError(f"check42 failed on part {R} with exit {result.returncode}")
            parts.append(part)
            progress["done"] += 1

        ledger_root = Path(os.environ.get(
            "VOL_LEDGER_ROOT", str(Path(__file__).resolve().parents[1] / "ledger")))
        ledger = Ledger(ledger_root, cid)
        outcome = record_golden(
            campaign, ledger, parts, run_id=run_id,
            commit_sha=commit_sha, ledger_commit_sha=ledger_commit_sha,
            engine_hash=engine_hash, binary_hash=binary_hash, wu=wu,
        )

        request_json(
            f"{base}/{cid}/complete", method="POST", token=coordinator_token,
            data={"clientId": client_id, "leaseId": claim["id"], "token": claim["token"],
                  "total": progress["total"]},
        )
        report_action(base, cid, coordinator_token, run_id, job, "completed", wu,
                      progress["part"], progress["total"])
        print(f"{cid}: WU {wu} golden record {outcome}; run {run_id}; "
              f"engine {engine_hash}; native binary {binary_hash}")
        return True
    except GoldenConflict:
        try:
            report_action(base, cid, coordinator_token, run_id, job, "conflict", wu,
                          progress["part"], progress["total"])
        except Exception:
            pass
        # Leave the lease to expire. Releasing immediately could duplicate a partly written record.
        raise
    except Exception:
        try:
            report_action(base, cid, coordinator_token, run_id, job, "failed", wu,
                          progress["part"], progress["total"])
        except Exception:
            pass
        # Leave the lease to expire. Releasing immediately could duplicate a partly written record.
        raise
    finally:
        stopping.set()
        worker.join(timeout=2)


def main() -> int:
    if len(sys.argv) != 2:
        raise SystemExit("usage: actions_worker.py CAMPAIGN.json")
    binary = os.environ.get("VOL_BIN", "")
    if not binary or not Path(binary).is_file():
        raise SystemExit("VOL_BIN must name the built check42 executable")
    try:
        max_wus = max(1, min(32, int(os.environ.get("VOL_GOLDEN_MAX_WUS") or "4")))
    except ValueError:
        raise SystemExit("VOL_GOLDEN_MAX_WUS must be an integer from 1 to 32")
    try:
        done = 0
        while done < max_wus and run_campaign(Path(sys.argv[1]), binary):
            done += 1
        print(f"daily golden worker completed {done} WU(s); limit {max_wus}")
    except GoldenConflict as error:
        print(f"CONFLICT: {error}", file=sys.stderr)
        return 2
    except Exception as error:
        print(f"Actions golden worker: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
