"""Intake: validate one sealed submission and, if it passes, record it in the ledger.

process() takes one envelope that holds a whole work unit (the attachment flow).  process_parts()
takes the envelopes of one issue in the forwarding flow, where the page seals and posts each part
as soon as it is done: it merges them, returns "incomplete" until every part of the work unit is
there, and then runs the same checks as process().  It writes nothing unless every check passes.  Its checks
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
    incomplete: bool = False       # process_parts only: valid so far, but parts are missing

HEADER = ("v", "campaign", "wu", "account", "client", "engine_sha256")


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
    return _validate(sub_json, [crypto.ct_sha256(envelope_text)], campaign=campaign, ledger=ledger,
                     issue=issue, author=author, author_created=author_created, now=now)


def merge_parts(subs: list[dict]) -> tuple[dict | None, str]:
    """Merge partial submissions of one work unit.  Returns (merged submission, "") or (None, reason).

    Every partial must have the same header fields (HEADER) and a list of parts.  A part number may
    appear more than once only with identical content.  started is the earliest, finished the latest."""
    if not subs:
        return None, "no submissions"
    for s in subs:
        if not isinstance(s, dict) or not isinstance(s.get("parts"), list):
            return None, "malformed submission: no parts"
    head = {k: subs[0].get(k) for k in HEADER}
    for s in subs[1:]:
        for k in HEADER:
            if s.get(k) != head[k]:
                return None, f"the parts disagree on {k}"
    by_r: dict = {}
    for s in subs:
        for p in s["parts"]:
            if not isinstance(p, dict) or not isinstance(p.get("R"), int):
                return None, "malformed submission: bad part"
            if p["R"] in by_r and by_r[p["R"]] != p:
                return None, f"two different results for part {p['R']}"
            by_r[p["R"]] = p
    starts = [str(s.get("started", "")) for s in subs]
    ends = [str(s.get("finished", "")) for s in subs]
    merged = dict(head, started=min(starts), finished=max(ends),
                  parts=[by_r[r] for r in sorted(by_r)])
    return merged, ""


def process_parts(envelope_texts: list[str], *, campaign: Campaign, ledger: Ledger, private_jwk: dict,
                  issue: int, author: str, author_created: datetime, now: datetime) -> Verdict:
    """The forwarding flow: open every envelope, merge the parts, and validate when complete.

    Returns Verdict(incomplete=True) while parts of the work unit are missing (nothing is written);
    otherwise the same verdicts as process()."""
    from volunteer.campaign import wu_parts
    subs = []
    for text in envelope_texts:
        try:
            env_campaign, sub_json = crypto.open_envelope(private_jwk, text)
        except crypto.SealError as e:
            return Verdict(False, str(e))
        if env_campaign != campaign.id:
            return Verdict(False, f"wrong campaign {env_campaign!r}")
        subs.append(sub_json)
    if not campaign.open:
        return Verdict(False, "campaign closed")
    merged, why = merge_parts(subs)
    if merged is None:
        return Verdict(False, why)
    wu = merged.get("wu")
    if isinstance(wu, int) and 0 <= wu * campaign.wu_size < campaign.M:
        have = {p["R"] for p in merged["parts"]}
        need = set(wu_parts(campaign, wu))
        if have < need:
            return Verdict(False, f"{len(have)} of {len(need)} parts so far", wu, incomplete=True)
    return _validate(merged, [crypto.ct_sha256(t) for t in envelope_texts], campaign=campaign,
                     ledger=ledger, issue=issue, author=author, author_created=author_created, now=now)


def _validate(sub_json: dict, cts: list[str], *, campaign: Campaign, ledger: Ledger, issue: int,
              author: str, author_created: datetime, now: datetime) -> Verdict:
    """Steps 2 to 6 of process(), for an opened submission and the hashes of its ciphertexts."""
    results = ledger.results()
    seen = set()
    for r in results:
        seen.add(r.get("ct_sha256"))
        seen.update(r.get("ct_parts") or [])
    if any(ct in seen for ct in cts):
        return Verdict(False, "copied envelope")
    import hashlib
    ct = cts[0] if len(cts) == 1 else hashlib.sha256("\n".join(sorted(cts)).encode()).hexdigest()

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
        **({"ct_parts": sorted(cts)} if len(cts) > 1 else {}),
        "canon_wu": canon_wu(parts),
        "canon_parts": [p.canon() for p in parts],
        "engine_sha256": sub.engine_sha256,
        "ok_false": [[R, target] for R, target in ok_false],
        "received": _iso_utc(now),
    }
    ledger.write_blob(sub.wu, account, sub_json)
    ledger.append_result(record)
    return Verdict(True, "accepted", sub.wu, record)
