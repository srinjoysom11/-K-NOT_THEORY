"""Keyed helpers for ringers and audits (PLAN_WASM_CODING.md, section 2.5).

Every function takes the secret VOL_SECRET as a hex string: 32 random bytes written in hex.  The
HMAC key is those bytes (bytes.fromhex).  Volunteers never see the secret, so they cannot predict
which parts are ringers or which work units are audited.  The maintainers can recompute all of it.
"""
from __future__ import annotations

import hashlib
import hmac
import re

_HEX_RE = re.compile(r"^(?:[0-9a-fA-F]{2})+$")
_TWO_64 = 2 ** 64


def hmac_hex(secret_hex: str, msg: str) -> str:
    """HMAC-SHA256 of the UTF-8 message, keyed by the secret bytes.  Returns 64 hex characters."""
    if not _HEX_RE.match(secret_hex or ""):
        raise ValueError("secret must be a non-empty hex string")
    key = bytes.fromhex(secret_hex)
    return hmac.new(key, msg.encode("utf-8"), hashlib.sha256).hexdigest()


def hmac_id(secret: str, campaign: str, R: int) -> str:
    """Public identifier of the ringer candidate R.  It hides R, but a ringer's canon can be checked
    against it.  Used as the key in ringers.json."""
    return hmac_hex(secret, f"ringer-id:{campaign}:{R}")


def hmac_canon(secret: str, campaign: str, R: int, canon: str) -> str:
    """Keyed hash of the canonical hash of part R.  A volunteer's result for R is compared with this
    value, so a volunteer cannot learn the canon of a ringer from the public files."""
    return hmac_hex(secret, f"ringer-canon:{campaign}:{R}:{canon}")


def _fraction(secret: str, msg: str) -> float:
    """The first 64 bits of the HMAC, as an integer compared with a rate times 2**64."""
    return int(hmac_hex(secret, msg)[:16], 16)


def is_ringer(secret: str, campaign: str, R: int, rate: float) -> bool:
    """True when part R is a ringer: about a fraction `rate` of all parts are ringers."""
    return _fraction(secret, f"ringer-pick:{campaign}:{R}") < rate * _TWO_64


def audit_pick(secret: str, campaign: str, wu: int, rate: float) -> bool:
    """True when work unit wu is picked for an audit: about a fraction `rate` of work units."""
    return _fraction(secret, f"audit-pick:{campaign}:{wu}") < rate * _TWO_64


def audit_parts(secret: str, campaign: str, wu: int, parts: list[int], k: int) -> list[int]:
    """The k parts of an audited work unit that are re-run.  They are the k parts with the smallest
    keyed hash, so the choice is random but reproducible.  Returned in increasing R."""
    ranked = sorted(parts, key=lambda R: hmac_hex(secret, f"audit-part:{campaign}:{wu}:{R}"))
    return sorted(ranked[:k])
