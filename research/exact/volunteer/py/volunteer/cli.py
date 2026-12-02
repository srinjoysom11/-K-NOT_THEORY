"""Command line: python3 -m volunteer <command> (run from research/exact/volunteer/py).

Secrets come from the environment, never from arguments:
  VOL_PRIVATE_KEY  the campaign private JWK, as JSON text (intake)
  VOL_SECRET       the 32-byte secret in hex (transition: optional; audit-queue, audit-record: required)
Exit codes: 0 success; 1 failure; 2 missing secret or bad usage; 3 intake rejected the submission.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from dataclasses import asdict
from datetime import datetime, timezone
from pathlib import Path

from volunteer import attest, audit, campaign as camp, crypto, intake, transition
from volunteer.formats import PartResult, Submission, canon_wu
from volunteer.ledger import Ledger

VOLUNTEER_DIR = Path(__file__).resolve().parents[2]   # .../research/exact/volunteer
VECTORS_DIR = VOLUNTEER_DIR / "spec" / "vectors"


def _now() -> datetime:
    return datetime.now(timezone.utc)


def _parse_iso(s: str) -> datetime:
    dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
    if dt.tzinfo is None:
        raise ValueError("timestamp needs a time zone, e.g. 2026-12-02T10:00:00Z")
    return dt


class MissingSecret(Exception):
    """A required environment secret is not set (exit status 2)."""


def _secret_from_env(required: bool) -> str | None:
    s = os.environ.get("VOL_SECRET", "")
    if not s:
        if required:
            raise MissingSecret("VOL_SECRET is not set")
        return None
    return s


def cmd_campaign_new(a: argparse.Namespace) -> int:
    out = Path(a.out) / a.id / "campaign.json"
    if out.exists():
        print(f"error: {out} already exists", file=sys.stderr)
        return 1
    c, priv = camp.new(a.id, a.N, a.P, a.wu_size, a.engine_dist, a.repo)
    camp.save(c, out)
    print(f"wrote {out}", file=sys.stderr)
    print("private key (store it as the VOL_PRIVATE_KEY secret; it is shown once):", file=sys.stderr)
    print(json.dumps(priv, sort_keys=True))
    return 0


def cmd_intake(a: argparse.Namespace) -> int:
    key_text = os.environ.get("VOL_PRIVATE_KEY", "")
    if not key_text:
        raise MissingSecret("VOL_PRIVATE_KEY is not set")
    c = camp.load(a.campaign)
    text = Path(a.envelope).read_bytes().decode("utf-8")
    verdict = intake.process(text, campaign=c, ledger=Ledger(Path(a.ledger), c.id),
                             private_jwk=json.loads(key_text), issue=a.issue, author=a.author,
                             author_created=_parse_iso(a.author_created), now=_now())
    print(json.dumps(asdict(verdict), sort_keys=True))
    return 0 if verdict.accepted else 3


def _decide(c: camp.Campaign, ledger: Ledger, secret: str | None) -> tuple[dict, dict]:
    return transition.decide_ledger(c, ledger, secret, _now())


def cmd_transition(a: argparse.Namespace) -> int:
    c = camp.load(a.campaign)
    ledger = Ledger(Path(a.ledger), c.id)
    state, status = _decide(c, ledger, _secret_from_env(required=False))
    ledger.write_state(state)
    ledger.write_status(status)
    print(json.dumps(status, sort_keys=True))
    return 0


def cmd_audit_queue(a: argparse.Namespace) -> int:
    c = camp.load(a.campaign)
    ledger = Ledger(Path(a.ledger), c.id)
    secret = _secret_from_env(required=True)
    state, _status = _decide(c, ledger, secret)
    for R in transition.audit_queue(c, state, ledger.trusted(), ledger.ringers(), secret):
        print(R)
    return 0


def cmd_audit_record(a: argparse.Namespace) -> int:
    c = camp.load(a.campaign)
    ledger = Ledger(Path(a.ledger), c.id)
    secret = _secret_from_env(required=True)
    part = PartResult(c.N, a.R, c.P, a.exit,
                      Path(a.stdout).read_bytes().decode("utf-8"),
                      Path(a.stderr).read_bytes().decode("utf-8"))
    audit.record(c, ledger, secret, a.R, part, a.run_id)
    return 0


def _read_json(path: str):
    return json.loads(Path(path).read_bytes().decode("utf-8"))


def cmd_attest_commit(a: argparse.Namespace) -> int:
    """Print the source commit S of the verified attestation (the workflow then asks GitHub whether
    S is part of our main)."""
    data = Path(a.result).read_bytes()
    S = attest.source_commit_of(_read_json(a.attestation), attest.sha256_bytes(data))
    if S is None:
        print("error: no source commit in the attestation", file=sys.stderr)
        return 1
    print(S)
    return 0


def cmd_attest_collect(a: argparse.Namespace) -> int:
    """Verify one fork run and write the ledger rows (not state.json and status.json: run `transition`
    next).  Writes the outcome to --out; exit 0 if the result was accepted (even if some work units are
    unfinished), 3 if it was refused, 4 if we failed or the fork is out of date (kind "stale")."""
    c = camp.load(a.campaign)
    ledger = Ledger(Path(a.ledger), c.id)
    def status_of(path):
        try:
            return _read_json(path).get("status") if path else None
        except (ValueError, OSError, AttributeError):
            return None

    status, min_status = status_of(a.compare), status_of(a.compare_min)
    wus = [int(x) for x in a.wus.split(",")]   # a bad list is a ValueError: exit status 1
    outcome = attest.collect(
        c, ledger, result_bytes=Path(a.result).read_bytes(), attestation=_read_json(a.attestation),
        fork=a.fork, run_id=a.run_id, assignment=a.assignment, compare_status=status,
        min_status=min_status, assigned_wus=wus)
    # state.json and status.json are written by the next workflow step (the transition command).
    Path(a.out).write_text(json.dumps(outcome.to_json(), sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(outcome.to_json(), sort_keys=True))
    return 0 if outcome.accepted else (4 if outcome.error else 3)


def cmd_verify_vectors(_a: argparse.Namespace) -> int:
    """Check the contract vectors in spec/vectors against formats.py and crypto.py."""
    part_doc = json.loads((VECTORS_DIR / "part_n24.json").read_text(encoding="utf-8"))
    part = PartResult.from_json(part_doc["part"])
    if part.canon() != part_doc["canon"]:
        print(f"FAIL: canon of part_n24 is {part.canon()}, stored {part_doc['canon']}")
        return 1
    if canon_wu([part]) != part_doc["canon_wu"]:
        print(f"FAIL: canon_wu of part_n24 is {canon_wu([part])}, stored {part_doc['canon_wu']}")
        return 1
    priv = json.loads((VECTORS_DIR / "TEST_ONLY_key.priv.jwk").read_text(encoding="utf-8"))
    envelope = (VECTORS_DIR / "sealed_by_js.vres.txt").read_text(encoding="utf-8")
    try:
        campaign_id, sub_json = crypto.open_envelope(priv, envelope)
    except crypto.SealError as e:
        print(f"FAIL: sealed_by_js does not open: {e}")
        return 1
    expected = json.loads((VECTORS_DIR / "submission_n24.json").read_text(encoding="utf-8"))
    if sub_json != expected:
        print("FAIL: the decrypted submission differs from submission_n24.json")
        return 1
    sub = Submission.from_json(sub_json)
    if canon_wu(sub.parts) != part_doc["canon_wu"]:
        print("FAIL: canon_wu of the sealed submission differs from part_n24")
        return 1
    print(f"verify-vectors OK: part canon {part.canon()}")
    print(f"  canon_wu {part_doc['canon_wu']}")
    print(f"  sealed_by_js.vres.txt opens (campaign {campaign_id}) to submission_n24.json")
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="volunteer", description=__doc__.split("\n")[0])
    sub = p.add_subparsers(dest="command", required=True)

    s = sub.add_parser("campaign-new", help="make a campaign and its key pair")
    s.add_argument("--id", required=True)
    s.add_argument("--N", type=int, required=True)
    s.add_argument("--P", type=int, default=0, choices=[0, 1])
    s.add_argument("--wu-size", type=int, required=True)
    s.add_argument("--engine-dist", required=True, help="directory with SHA256SUMS and targets.json")
    s.add_argument("--repo", required=True)
    s.add_argument("--out", required=True, help="directory; the campaign goes to DIR/<id>/campaign.json")
    s.set_defaults(func=cmd_campaign_new)

    s = sub.add_parser("intake", help="validate one envelope and record it if it passes")
    s.add_argument("--campaign", required=True)
    s.add_argument("--ledger", required=True)
    s.add_argument("--envelope", required=True)
    s.add_argument("--issue", type=int, required=True)
    s.add_argument("--author", required=True)
    s.add_argument("--author-created", required=True, help="ISO 8601 with a time zone")
    s.set_defaults(func=cmd_intake)

    s = sub.add_parser("transition", help="decide every work unit; write state.json and status.json")
    s.add_argument("--campaign", required=True)
    s.add_argument("--ledger", required=True)
    s.set_defaults(func=cmd_transition)

    s = sub.add_parser("audit-queue", help="print the part numbers to run now (needs VOL_SECRET)")
    s.add_argument("--campaign", required=True)
    s.add_argument("--ledger", required=True)
    s.set_defaults(func=cmd_audit_queue)

    s = sub.add_parser("audit-record", help="store a natively run part (needs VOL_SECRET)")
    s.add_argument("--campaign", required=True)
    s.add_argument("--ledger", required=True)
    s.add_argument("--R", type=int, required=True)
    s.add_argument("--stdout", required=True)
    s.add_argument("--stderr", required=True)
    s.add_argument("--exit", type=int, required=True)
    s.add_argument("--run-id", required=True)
    s.set_defaults(func=cmd_audit_record)

    s = sub.add_parser("attest-commit", help="print the source commit of a verified attestation")
    s.add_argument("--result", required=True)
    s.add_argument("--attestation", required=True, help="output of gh attestation verify --format json")
    s.set_defaults(func=cmd_attest_commit)

    s = sub.add_parser("attest-collect", help="verify one fork run and record its parts as trusted")
    s.add_argument("--campaign", required=True)
    s.add_argument("--ledger", required=True)
    s.add_argument("--result", required=True)
    s.add_argument("--attestation", required=True)
    s.add_argument("--compare", help="output of the compare API for S...main (its status field is used)")
    s.add_argument("--compare-min", help="output of the compare API for min_commit...S (its status field is used)")
    s.add_argument("--fork", required=True)
    s.add_argument("--run-id", required=True)
    s.add_argument("--assignment", required=True)
    s.add_argument("--wus", required=True, help="the work units the controller gave this assignment, comma separated")
    s.add_argument("--out", required=True, help="file for the outcome JSON")
    s.set_defaults(func=cmd_attest_collect)

    s = sub.add_parser("verify-vectors", help="check the contract vectors in spec/vectors")
    s.set_defaults(func=cmd_verify_vectors)
    return p


def main(argv: list[str] | None = None) -> int:
    a = build_parser().parse_args(argv)
    try:
        return a.func(a)
    except MissingSecret as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    except (ValueError, OSError, KeyError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
