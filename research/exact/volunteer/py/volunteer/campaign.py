"""A campaign: one search (for one N and plane flag P) split into parts and work units.

A campaign is stored as campaign.json (see PLAN_WASM_CODING.md, section 2.1).  The public key is
the only key the volunteer side ever sees.  The private key lives in the VOL_PRIVATE_KEY secret.
"""
from __future__ import annotations

import json
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path

from volunteer import crypto

CAMPAIGN_ID_RE = re.compile(r"^[A-Za-z0-9-]{1,40}$")
COMMIT_RE = re.compile(r"^[0-9a-f]{40}$")

# The policy fields that new() accepts, with their defaults.
POLICY_DEFAULTS: dict = {
    "quorum": 2,
    "audit_rate": 0.02,
    "audit_parts": 2,
    "ringer_rate": 0.01,
    "min_account_age_days": 30,
    "ledger_branch": "vol/ledger",
    "open": True,
}


@dataclass
class Campaign:
    id: str
    N: int
    P: int                    # 0 = rcMain, 1 = rcPlane
    M: int                    # number of parts of length N
    wu_size: int              # parts per work unit
    engine: dict              # {"sha256_wasm", "sha256_mjs", "base_url"}
    targets: list[dict]       # [{"name": str, "L": int}, ...] in campaign order
    quorum: int               # accounts that must agree on a work unit
    audit_rate: float         # chance that an accepted work unit is re-run on Actions
    audit_parts: int          # parts re-run for each audited work unit
    ringer_rate: float        # chance that a part is a hidden ringer
    min_account_age_days: int
    public_key: dict          # P-256 public JWK
    repo: str                 # "owner/name" of the GitHub repository
    ledger_branch: str        # branch that holds the ledger, e.g. "vol/ledger"
    open: bool                # False stops all intake for this campaign
    runner: dict | None = None  # fork runs: {source_commit, max_jobs, assignment_wus, deadline_hours}


def _need(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _is_rate(x: object) -> bool:
    return isinstance(x, (int, float)) and not isinstance(x, bool) and 0.0 <= x <= 1.0


def _validate(c: Campaign) -> None:
    """Raise ValueError if any field has the wrong type or an out-of-range value."""
    _need(isinstance(c.id, str) and CAMPAIGN_ID_RE.match(c.id) is not None, "campaign id")
    for name in ("N", "P", "M", "wu_size", "quorum", "audit_parts", "min_account_age_days"):
        v = getattr(c, name)
        _need(isinstance(v, int) and not isinstance(v, bool), f"{name} must be an integer")
    _need(c.N >= 1, "N must be positive")
    _need(c.P in (0, 1), "P must be 0 or 1")
    _need(c.M >= 1, "M must be positive")
    _need(c.wu_size > 0, "wu_size must be positive")
    _need(c.quorum >= 1, "quorum must be at least 1")
    _need(c.audit_parts >= 0, "audit_parts must not be negative")
    _need(c.min_account_age_days >= 0, "min_account_age_days must not be negative")
    composite = [t["name"] for t in c.targets if isinstance(t, dict) and isinstance(t.get("name"), str) and "#" in t["name"]] \
        if isinstance(c.targets, list) else []
    _need(not (c.P == 1 and composite),
          f"P = 1 (the plane test, rcPlane) is not allowed with composite targets {composite}: "
          "its Lemma 3 is proved in the paper but not in Lean, and it is used for prime targets only; "
          "run the composite targets in a separate campaign with P = 0")
    for name in ("audit_rate", "ringer_rate"):
        _need(_is_rate(getattr(c, name)), f"{name} must be a number in [0, 1]")
    for name in ("engine", "public_key"):
        _need(isinstance(getattr(c, name), dict), f"{name} must be an object")
    _need(isinstance(c.targets, list) and all(
        isinstance(t, dict) and isinstance(t.get("name"), str) and isinstance(t.get("L"), int)
        for t in c.targets), "targets must be a list of {name, L}")
    _need(isinstance(c.repo, str), "repo must be a string")
    _need(isinstance(c.ledger_branch, str), "ledger_branch must be a string")
    _need(isinstance(c.open, bool), "open must be a boolean")
    if c.runner is not None:
        _validate_runner(c.runner)


def _validate_runner(r: object) -> None:
    """The campaign.runner block (FORKS.md, section 3)."""
    _need(isinstance(r, dict), "runner must be an object")
    _need(isinstance(r.get("source_commit"), str) and COMMIT_RE.match(r["source_commit"]) is not None,
          "runner.source_commit must be 40 hex digits")
    _need(isinstance(r.get("min_commit"), str) and COMMIT_RE.match(r["min_commit"]) is not None,
          "runner.min_commit must be 40 hex digits")
    for name in ("max_jobs", "assignment_wus", "deadline_hours"):
        v = r.get(name)
        _need(isinstance(v, int) and not isinstance(v, bool), f"runner.{name} must be an integer")
    _need(1 <= r["max_jobs"] <= 20, "runner.max_jobs must be in 1..20")
    _need(r["assignment_wus"] >= 1, "runner.assignment_wus must be at least 1")
    _need(1 <= r["deadline_hours"] <= 24, "runner.deadline_hours must be in 1..24")


def load(path) -> Campaign:
    """Read and validate campaign.json."""
    d = json.loads(Path(path).read_text(encoding="utf-8"))
    names = [f for f in Campaign.__dataclass_fields__ if f != "runner"]
    missing = [n for n in names if n not in d]
    _need(not missing, f"campaign file lacks {missing}")
    c = Campaign(**{n: d[n] for n in names}, runner=d.get("runner"))
    _validate(c)
    return c


def save(c: Campaign, path) -> None:
    """Write campaign.json (indented, keys sorted)."""
    _validate(c)
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(asdict(c), indent=1, sort_keys=True) + "\n", encoding="utf-8")


def parts_for_n(N: int) -> int:
    """The number of parts M for a given N, as in the rcMain table of the Lean code."""
    if N <= 28:
        return 1
    table = {30: 4, 32: 16, 34: 64, 36: 256, 38: 1024, 40: 4096}
    return table.get(N, 16384)


def n_wus(c: Campaign) -> int:
    """Number of work units: ceil(M / wu_size)."""
    return (c.M + c.wu_size - 1) // c.wu_size


def wu_parts(c: Campaign, wu: int) -> list[int]:
    """The part numbers R of work unit wu, in increasing order."""
    if not (0 <= wu < n_wus(c)):
        raise ValueError(f"work unit {wu} out of range [0, {n_wus(c)})")
    return list(range(wu * c.wu_size, min(c.M, (wu + 1) * c.wu_size)))


def expected_targets(c: Campaign) -> list[str]:
    """Names of the targets that a part of length c.N must report, in campaign order.

    A target with bound L is reported only when c.N < L (a longer knot cannot be shorter than L).
    """
    return [t["name"] for t in c.targets if c.N < t["L"]]


def new(id: str, N: int, P: int, wu_size: int, engine_dist_dir, repo: str, **policy) -> tuple[Campaign, dict]:
    """Make a new campaign from an engine build directory.

    Reads SHA256SUMS (for the engine hashes) and targets.json from engine_dist_dir, sets M from N,
    and makes a new key pair.  Returns (campaign, private JWK).  The private JWK must be stored as
    the VOL_PRIVATE_KEY secret; it is not written to the campaign file.
    """
    _need(bool(CAMPAIGN_ID_RE.match(id)), "campaign id must match ^[A-Za-z0-9-]{1,40}$")
    unknown = set(policy) - set(POLICY_DEFAULTS)
    _need(not unknown, f"unknown policy fields {sorted(unknown)}")
    dist = Path(engine_dist_dir)
    hashes: dict[str, str] = {}
    for line in (dist / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        if line.strip():
            digest, name = line.split(None, 1)
            hashes[name.strip().lstrip("*")] = digest
    _need("check42.wasm" in hashes and "check42.mjs" in hashes, "SHA256SUMS lacks the engine files")
    targets = json.loads((dist / "targets.json").read_text(encoding="utf-8"))["targets"]
    pub, priv = crypto.keygen()
    fields = dict(POLICY_DEFAULTS, **policy)
    c = Campaign(
        id=id, N=N, P=P, M=parts_for_n(N), wu_size=wu_size,
        engine={"sha256_wasm": hashes["check42.wasm"], "sha256_mjs": hashes["check42.mjs"],
                "base_url": "engine/"},
        targets=targets, quorum=fields["quorum"], audit_rate=fields["audit_rate"],
        audit_parts=fields["audit_parts"], ringer_rate=fields["ringer_rate"],
        min_account_age_days=fields["min_account_age_days"], public_key=pub, repo=repo,
        ledger_branch=fields["ledger_branch"], open=fields["open"],
    )
    _validate(c)
    return c, priv
