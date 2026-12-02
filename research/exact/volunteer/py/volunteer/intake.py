"""Intake: validate one sealed submission and, if it passes, record it in the ledger.

process() is the only public function.  It writes nothing unless every check passes.  Its checks
run in the order given in PLAN_WASM_CODING.md, section 3.4.  The first failure returns a Verdict
with accepted=False and the reason.
"""
from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timedelta, timezone

from volunteer import crypto
from volunteer.campaign import Campaign
from volunteer.checks import check_submission
from volunteer.formats import Submission, canon_wu
from volunteer.ledger import ACCOUNT_RE, Ledger


@dataclass
class Verdict:
    accepted: bool
    reason: str
    wu: int | None = None
    record: dict | None = None


def _iso_utc(dt: datetime) -> str:
    if dt.tzinfo is None:
        raise ValueError("datetimes must be timezone-aware")
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def process(envelope_text: str, *, campaign: Campaign, ledger: Ledger, private_jwk: dict,
            issue: int, author: str, author_created: datetime, now: datetime) -> Verdict:
    """Validate one envelope.  Returns the Verdict; writes the blob and the result line on accept.

    Steps, in order:
      1. open the envelope (crypto.open_envelope).  The envelope's campaign must be campaign.id
         ("wrong campaign"), and campaign.open must be true ("campaign closed");
      2. the ciphertext hash must not be in the ledger already ("copied envelope");
      3. the account must be at least min_account_age_days old ("account too young");
      4. the submission must parse and pass check_submission ("malformed submission" or the errors);
         the account name must match ^[a-z0-9-]{1,39}$;
      5. no result may exist for the same (work unit, account) ("duplicate");
      6. accept: write the blob, append the result record (see the table in section 2.3).
    """
    try:
        env_campaign, sub_json = crypto.open_envelope(private_jwk, envelope_text)
    except crypto.SealError as e:
        return Verdict(False, str(e))
    if env_campaign != campaign.id:
        return Verdict(False, f"wrong campaign {env_campaign!r}")
    if not campaign.open:
        return Verdict(False, "campaign closed")

    ct = crypto.ct_sha256(envelope_text)
    results = ledger.results()
    if any(r.get("ct_sha256") == ct for r in results):
        return Verdict(False, "copied envelope")

    if now - author_created < timedelta(days=campaign.min_account_age_days):
        return Verdict(False, f"account is younger than {campaign.min_account_age_days} days")

    try:
        sub = Submission.from_json(sub_json)
    except (KeyError, TypeError, ValueError) as e:
        return Verdict(False, f"malformed submission: {type(e).__name__}")
    errors, ok_false = check_submission(sub, campaign, author)
    if errors:
        return Verdict(False, "; ".join(errors[:5]))
    account = author.lower()
    if not ACCOUNT_RE.match(account):
        return Verdict(False, "bad account name")

    if any(r.get("wu") == sub.wu and r.get("account") == account for r in results):
        return Verdict(False, "duplicate")

    parts = sorted(sub.parts, key=lambda p: p.R)
    record = {
        "wu": sub.wu,
        "account": account,
        "client": sub.client,
        "issue": issue,
        "ct_sha256": ct,
        "canon_wu": canon_wu(parts),
        "canon_parts": [p.canon() for p in parts],
        "engine_sha256": sub.engine_sha256,
        "ok_false": [[R, target] for R, target in ok_false],
        "received": _iso_utc(now),
    }
    ledger.write_blob(sub.wu, account, sub_json)
    ledger.append_result(record)
    return Verdict(True, "accepted", sub.wu, record)
