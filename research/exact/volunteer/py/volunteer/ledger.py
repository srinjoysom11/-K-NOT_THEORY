"""The ledger: the files of one campaign on the vol/ledger branch.

Layout (PLAN_WASM_CODING.md, section 2.3), under <root>/<campaign>/:
  results.ndjson          one line per accepted submission (appended by intake)
  blobs/<wu>/<acc>.json.gz  the accepted submission, gzipped (written by intake)
  trusted.ndjson          one line per part run on Actions and made public (appended by audit)
  ringers.json            hidden ringer checks: {hmac_id(R): hmac_canon(R, canon)} (written by audit)
  state.json              per work unit decisions, plus strikes (rewritten by transition)
  status.json             the public status for the page (rewritten by transition)
"""
from __future__ import annotations

import gzip
import json
import re
from datetime import datetime, timezone
from pathlib import Path

ACCOUNT_RE = re.compile(r"^[a-z0-9-]{1,39}$")


def _ndjson_line(rec: dict) -> str:
    return json.dumps(rec, sort_keys=True, separators=(",", ":")) + "\n"


class Ledger:
    """Reads and writes the files of one campaign.  root is volunteer/ledger."""

    def __init__(self, root: Path, campaign_id: str):
        self.root = Path(root)
        self.campaign_id = campaign_id
        self.dir = self.root / campaign_id

    # --- helpers -------------------------------------------------------------------------------

    def _file(self, name: str) -> Path:
        return self.dir / name

    @staticmethod
    def _read_ndjson(path: Path) -> list[dict]:
        if not path.exists():
            return []
        return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]

    @staticmethod
    def _account(account: str) -> str:
        """The lowercased account name, checked against ^[a-z0-9-]{1,39}$ (ValueError otherwise)."""
        acc = account.lower()
        if not ACCOUNT_RE.match(acc):
            raise ValueError(f"bad account name {account!r}")
        return acc

    # --- results -------------------------------------------------------------------------------

    def results(self) -> list[dict]:
        """All accepted submissions, in the order they were appended."""
        return self._read_ndjson(self._file("results.ndjson"))

    def append_result(self, rec: dict) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        with open(self._file("results.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))

    # --- trusted parts -------------------------------------------------------------------------

    def trusted(self) -> dict[int, str]:
        """Part number R -> canon, for the parts run on Actions and made public.  Last line wins."""
        out: dict[int, str] = {}
        for rec in self._read_ndjson(self._file("trusted.ndjson")):
            out[int(rec["R"])] = str(rec["canon"])
        return out

    def golden_conflicts(self) -> list[dict]:
        """Recorded disagreements between a golden Actions result and an existing trusted canon."""
        return self._read_ndjson(self._file("golden-conflicts.ndjson"))

    def append_trusted(self, R: int, canon: str, run_id: str, **provenance: str) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        rec = {"R": R, "canon": canon, "run_id": run_id,
               "time": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
        rec.update(provenance)
        with open(self._file("trusted.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))

    # --- ringers -------------------------------------------------------------------------------

    def ringers(self) -> dict[str, str]:
        """hmac_id -> hmac_canon for every ringer that has been built.  Empty if none."""
        path = self._file("ringers.json")
        if not path.exists():
            return {}
        return {str(k): str(v) for k, v in json.loads(path.read_text(encoding="utf-8")).items()}

    def set_ringer(self, hid: str, hcanon: str) -> None:
        r = self.ringers()
        r[hid] = hcanon
        self.dir.mkdir(parents=True, exist_ok=True)
        self._file("ringers.json").write_text(json.dumps(r, sort_keys=True, indent=1) + "\n", encoding="utf-8")

    # --- blobs ---------------------------------------------------------------------------------

    def blob_path(self, wu: int, account: str) -> Path:
        return self.dir / "blobs" / str(wu) / f"{self._account(account)}.json.gz"

    def write_blob(self, wu: int, account: str, submission_json: dict) -> Path:
        """Store the submission as gzip of its JSON.  mtime is 0, so the bytes are reproducible."""
        path = self.blob_path(wu, account)
        path.parent.mkdir(parents=True, exist_ok=True)
        data = json.dumps(submission_json, separators=(",", ":")).encode("utf-8")
        path.write_bytes(gzip.compress(data, mtime=0))
        return path

    def read_blob(self, wu: int, account: str) -> dict:
        return json.loads(gzip.decompress(self.blob_path(wu, account).read_bytes()).decode("utf-8"))

    # --- state and status ----------------------------------------------------------------------

    def read_state(self) -> dict | None:
        """The last state written by transition, or None if transition has not run."""
        path = self._file("state.json")
        return json.loads(path.read_text(encoding="utf-8")) if path.exists() else None

    def write_state(self, state: dict) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        self._file("state.json").write_text(json.dumps(state, sort_keys=True, indent=1) + "\n", encoding="utf-8")

    def write_status(self, status: dict) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        self._file("status.json").write_text(json.dumps(status, sort_keys=True, indent=1) + "\n", encoding="utf-8")
