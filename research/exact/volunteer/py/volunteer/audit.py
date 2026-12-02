"""Audit: store a part that Actions has run natively.

A part is either public or hidden:
  * a ringer part that is not needed for the public record is hidden: its keyed canon goes to
    ringers.json, so that volunteers can be checked against it without learning the answer;
  * every other part is public: it goes to trusted.ndjson, with its canon.
A ringer part is kept public when it is needed for a disputed work unit, or for an audited work
unit.  The reason is that the public record must be able to decide those work units.
"""
from __future__ import annotations

from volunteer.campaign import Campaign, wu_parts
from volunteer.formats import PartResult
from volunteer.ledger import Ledger
from volunteer.secrets_ import audit_parts, audit_pick, hmac_canon, hmac_id, is_ringer


def _needed_public(c: Campaign, ledger: Ledger, secret: str, R: int) -> bool:
    """True when part R belongs to a disputed work unit, or to an audit set of an audited work unit.
    The decision comes from the last state.json (written by transition).  No state means False."""
    state = ledger.read_state()
    if state is None or R >= c.M:
        return False
    w = R // c.wu_size
    entry = state["wus"][w]
    if entry["status"] == "disputed":
        return True
    if entry["status"] == "accepted" and entry["how"] == "quorum" and \
            audit_pick(secret, c.id, w, c.audit_rate):
        return R in audit_parts(secret, c.id, w, wu_parts(c, w), c.audit_parts)
    return False


def record(c: Campaign, ledger: Ledger, secret: str, R: int, part: PartResult, run_id: str) -> None:
    """Store part R, run on Actions.  Computes its canon, then either hides it as a ringer or
    appends it to the public trusted file (see the module docstring)."""
    if not secret:
        raise ValueError("audit needs the secret (VOL_SECRET)")
    if part.R != R or part.N != c.N or part.P != c.P:
        raise ValueError(f"part header (N={part.N}, R={part.R}, P={part.P}) does not match the campaign")
    canon = part.canon()
    if is_ringer(secret, c.id, R, c.ringer_rate) and not _needed_public(c, ledger, secret, R):
        ledger.set_ringer(hmac_id(secret, c.id, R), hmac_canon(secret, c.id, R, canon))
    else:
        ledger.append_trusted(R, canon, run_id)
