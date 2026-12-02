#!/usr/bin/env python3
"""The workflow's orchestrator: validate the open result issues, record the good ones, decide.

Run by vol-intake.yml as:  python3 -I research/exact/volunteer/py/run_intake.py
Under -I the script's directory is not on sys.path, so this file adds it.

Every external call goes through one small function: gh(*args), git(*args), download(url).
The tests replace them with fakes.  Nothing in an issue body or title is ever put into a shell
string: subprocess is called with argument lists only.

Environment: GH_TOKEN, VOL_PRIVATE_KEY, GITHUB_REPOSITORY, GITHUB_RUN_ID (required);
VOL_SECRET (optional here: without it transition skips the ringer checks).
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))  # needed under python3 -I, which does not add the script directory

from volunteer import campaign as camp  # noqa: E402
from volunteer import intake, transition  # noqa: E402
from volunteer.ledger import Ledger  # noqa: E402

VOLUNTEER_DIR = HERE.parent                      # research/exact/volunteer
REPO_ROOT = VOLUNTEER_DIR.parents[2]             # the git checkout
CAMPAIGNS_DIR = VOLUNTEER_DIR / "campaigns"
LEDGER_ROOT = VOLUNTEER_DIR / "ledger"

RESULT_LABEL = "vol-result"
REJECT_LABEL = "vol-rejected"
LOGIN_RE = re.compile(r"^[A-Za-z0-9-]{1,39}$")
CAMPAIGN_DIR_RE = re.compile(r"^[A-Za-z0-9-]{1,40}$")
ATTACH_RE = re.compile(
    r"https://github\.com/user-attachments/files/\d+/[A-Za-z0-9._-]+\.vres\.txt"
    r"|https://github\.com/[^/\s]+/[^/\s]+/files/\d+/[A-Za-z0-9._-]+\.vres\.txt")
MAX_ENVELOPE_BYTES = 16 * 1024 * 1024
# Forwarding flow: the page opens an issue whose body holds FORWARD_MARK, then posts each part as a
# comment with one sealed envelope in a ```vres code block.  Only the issue author's comments count.
FORWARD_MARK = "<!-- vol-forward v1 -->"
VRES_RE = re.compile(r"```vres[ \t]*\r?\n(\{.*?\})[ \t]*\r?\n```", re.S)
MAX_PART_ENVELOPE_CHARS = 1024 * 1024
_REPO = [""]                    # owner/name, set by run() from GITHUB_REPOSITORY
STALE_DAYS = 7                  # a forwarding issue with no new part for this long is closed
MAX_PER_AUTHOR = 20
DOWNLOAD_TIMEOUT_S = 60
REQUIRED_ENV = ("GH_TOKEN", "VOL_PRIVATE_KEY", "GITHUB_REPOSITORY", "GITHUB_RUN_ID")


# --- the only external calls --------------------------------------------------------------------

def gh(*args: str) -> str:
    """Run the gh CLI with the repository from GITHUB_REPOSITORY.  Returns stdout; raises on failure."""
    env = dict(os.environ)
    if env.get("GITHUB_REPOSITORY"):
        env["GH_REPO"] = env["GITHUB_REPOSITORY"]
    r = subprocess.run(["gh", *args], capture_output=True, text=True, env=env, cwd=REPO_ROOT, check=False)
    if r.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args[:2])} failed: {r.stderr.strip()[:300]}")
    return r.stdout


def git(*args: str) -> str:
    """Run git in the checkout.  Returns stdout; raises on failure."""
    r = subprocess.run(["git", *args], capture_output=True, text=True, cwd=REPO_ROOT, check=False)
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args[:2])} failed: {r.stderr.strip()[:300]}")
    return r.stdout


def download(url: str) -> bytes:
    """Fetch url.  Reads at most MAX_ENVELOPE_BYTES + 1 bytes, so the caller can detect an oversize file."""
    import urllib.request
    req = urllib.request.Request(url, headers={"User-Agent": "knot-volunteer-intake"})
    with urllib.request.urlopen(req, timeout=DOWNLOAD_TIMEOUT_S) as resp:
        return resp.read(MAX_ENVELOPE_BYTES + 1)


# --- helpers ------------------------------------------------------------------------------------

def _parse_utc(s: str) -> datetime:
    dt = datetime.fromisoformat(s.strip().replace("Z", "+00:00"))
    if dt.tzinfo is None:
        raise ValueError(f"timestamp without a time zone: {s!r}")
    return dt


def _login(issue: dict) -> str:
    author = issue.get("author")
    if isinstance(author, dict):
        return str(author.get("login", ""))
    return str(author or "")


def _is_result_issue(issue: dict) -> bool:
    labels = [lab.get("name") if isinstance(lab, dict) else lab for lab in issue.get("labels") or []]
    title = str(issue.get("title") or "")
    return RESULT_LABEL in labels or title == RESULT_LABEL or title.startswith(RESULT_LABEL + " ")


def _author_envelopes(n: int, login: str) -> list[str]:
    """The ```vres blocks in the comments of issue n written by login, oldest first."""
    repo = _REPO[0] or os.environ.get("GITHUB_REPOSITORY", "")
    out = gh("api", "--paginate", f"repos/{repo}/issues/{n}/comments",
             "--jq", ".[] | {login: .user.login, body: .body} | tojson")
    texts = []
    for line in out.splitlines():
        if not line.strip():
            continue
        c = json.loads(line)
        if str(c.get("login", "")).lower() != login.lower():
            continue
        texts.extend(m.group(1) for m in VRES_RE.finditer(str(c.get("body") or "")))
    return texts


def _forwarded(issue: dict, login: str, campaigns_dir: Path, ledger_root: Path, private_jwk: dict,
               created: datetime, now: datetime, run_id: str) -> tuple[str, str | None]:
    """The forwarding flow for one issue (see FORWARD_MARK)."""
    n = int(issue["number"])
    try:
        texts = _author_envelopes(n, login)
    except (RuntimeError, ValueError) as e:
        print(f"issue #{n}: reading comments failed ({e}); left open", file=sys.stderr)
        return "retry", None
    stale = False
    if issue.get("updatedAt"):
        try:
            stale = (now - _parse_utc(str(issue["updatedAt"]))).days >= STALE_DAYS
        except ValueError:
            stale = False
    if not texts:
        if stale:
            _close_without_label(n, f"no parts arrived in {STALE_DAYS} days; closed")
            return "closed", None
        return "waiting", None
    if any(len(t) > MAX_PART_ENVELOPE_CHARS for t in texts):
        _reject(n, "a part envelope is larger than 1 MiB")
        return "rejected", None
    try:
        cid = json.loads(texts[0]).get("campaign")
    except (json.JSONDecodeError, AttributeError):
        _reject(n, "a part is not a JSON envelope")
        return "rejected", None
    if not isinstance(cid, str) or not CAMPAIGN_DIR_RE.match(cid) or \
            not (campaigns_dir / cid / "campaign.json").exists():
        _reject(n, "unknown campaign")
        return "rejected", None
    c = camp.load(campaigns_dir / cid / "campaign.json")
    ledger = Ledger(ledger_root, c.id)
    verdict = intake.process_parts(texts, campaign=c, ledger=ledger, private_jwk=private_jwk, issue=n,
                                   author=login, author_created=created, now=now)
    if verdict.incomplete:
        if stale:
            _close_without_label(n, f"incomplete ({verdict.reason}) and no new part in {STALE_DAYS} days; closed")
            return "closed", None
        return "waiting", None
    if not verdict.accepted:
        _reject(n, verdict.reason)
        return "rejected", None
    _accept(n, verdict.wu, login, verdict.record["canon_wu"], c, ledger, run_id)
    return "accepted", c.id


def _reject(n: int, reason: str) -> None:
    """Comment the reason, label the issue vol-rejected, and close it."""
    gh("issue", "comment", str(n), "--body", f"rejected: {reason}")
    gh("issue", "edit", str(n), "--add-label", REJECT_LABEL)
    gh("issue", "close", str(n))


def _close_without_label(n: int, message: str) -> None:
    gh("issue", "comment", str(n), "--body", message)
    gh("issue", "close", str(n))


def _accept(n: int, wu: int, login: str, canon_wu: str, c: camp.Campaign, ledger: Ledger,
            run_id: str) -> None:
    """Commit the result through a branch and a pull request, then close the issue."""
    msg = f"vol: {c.id} WU {wu} by @{login} (issue #{n})"
    branch = f"vol/inbox/issue-{n}"
    paths = [str(ledger.dir / "results.ndjson"), str(ledger.blob_path(wu, login))]
    git("switch", "-c", branch)
    git("add", "--", *paths)
    git("commit", "-m", msg)
    git("push", "origin", "HEAD")
    pr = gh("pr", "create", "--base", c.ledger_branch,
            "--head", branch, "--title", msg, "--body", f"Validated by vol-intake run {run_id}.").strip()
    gh("pr", "merge", "--squash", "--delete-branch", pr)
    git("switch", c.ledger_branch)
    git("pull", "--ff-only")
    gh("issue", "comment", str(n), "--body", f"accepted: WU {wu}, canonical hash {canon_wu[:12]}")
    gh("issue", "close", str(n))


def _handle_issue(issue: dict, campaigns_dir: Path, ledger_root: Path, private_jwk: dict,
                  now: datetime, run_id: str) -> tuple[str, str | None]:
    """Process one issue.  Returns (outcome, campaign id).  outcome is 'accepted', 'rejected',
    'closed' (no attachment), 'retry' (a fetch failed: the issue stays open for the next run), or
    'waiting' (a forwarding issue whose parts are still arriving)."""
    n = int(issue["number"])
    login = _login(issue)
    if not LOGIN_RE.match(login):
        _reject(n, "invalid account name")
        return "rejected", None
    try:
        created = _parse_utc(gh("api", f"users/{login}", "--jq", ".created_at"))
    except (RuntimeError, ValueError) as e:
        print(f"issue #{n}: account lookup failed ({e}); left open", file=sys.stderr)
        return "retry", None

    body = str(issue.get("body") or "")
    if FORWARD_MARK in body:
        return _forwarded(issue, login, campaigns_dir, ledger_root, private_jwk, created, now, run_id)
    m = ATTACH_RE.search(body)
    if not m:
        _close_without_label(n, "no .vres.txt attachment found")
        return "closed", None

    try:
        data = download(m.group(0))
    except OSError as e:
        print(f"issue #{n}: download failed ({e}); left open", file=sys.stderr)
        return "retry", None
    if len(data) > MAX_ENVELOPE_BYTES:
        _reject(n, "attachment is larger than 16 MiB")
        return "rejected", None
    try:
        text = data.decode("utf-8")
        envelope = json.loads(text)
        cid = envelope.get("campaign") if isinstance(envelope, dict) else None
    except (UnicodeDecodeError, json.JSONDecodeError):
        _reject(n, "attachment is not a JSON envelope")
        return "rejected", None
    if not isinstance(cid, str) or not CAMPAIGN_DIR_RE.match(cid) or \
            not (campaigns_dir / cid / "campaign.json").exists():
        _reject(n, "unknown campaign")
        return "rejected", None

    c = camp.load(campaigns_dir / cid / "campaign.json")
    ledger = Ledger(ledger_root, c.id)
    verdict = intake.process(text, campaign=c, ledger=ledger, private_jwk=private_jwk, issue=n,
                             author=login, author_created=created, now=now)
    if not verdict.accepted:
        _reject(n, verdict.reason)
        return "rejected", None
    _accept(n, verdict.wu, login, verdict.record["canon_wu"], c, ledger, run_id)
    return "accepted", c.id


def _transition_and_commit(cid: str, campaigns_dir: Path, ledger_root: Path, secret: str | None,
                           now: datetime) -> bool:
    """Decide one campaign.  If state.json or status.json changed, commit them to the ledger branch.
    Returns True if they changed."""
    c = camp.load(campaigns_dir / cid / "campaign.json")
    ledger = Ledger(ledger_root, c.id)
    files = [ledger.dir / "state.json", ledger.dir / "status.json"]
    before = [f.read_bytes() if f.exists() else None for f in files]
    state, status = transition.decide(c, ledger.results(), ledger.trusted(), ledger.ringers(), secret, now)
    ledger.write_state(state)
    ledger.write_status(status)
    changed = [str(f) for f, b in zip(files, before) if f.read_bytes() != b]
    if not changed:
        return False
    git("add", "--", *changed)
    git("commit", "-m", f"vol: status {cid}")
    git("push", "origin", "HEAD")
    return True


def run(*, env: dict, campaigns_dir: Path = CAMPAIGNS_DIR, ledger_root: Path = LEDGER_ROOT,
        now: datetime | None = None) -> dict:
    """Process every open result issue, oldest first.  Returns a summary dict."""
    now = now or datetime.now(timezone.utc)
    private_jwk = json.loads(env["VOL_PRIVATE_KEY"])
    run_id = env["GITHUB_RUN_ID"]
    _REPO[0] = env.get("GITHUB_REPOSITORY", "")
    secret = env.get("VOL_SECRET") or None

    # Select by title as well as by label: GitHub drops the label that a new-issue link or an API
    # call asks for when the author cannot triage the repository, which is the case for volunteers.
    listing = gh("issue", "list", "--state", "open", "--limit", "200",
                 "--json", "number,author,title,body,labels,updatedAt")
    issues = sorted((i for i in json.loads(listing or "[]") if _is_result_issue(i)),
                    key=lambda i: int(i["number"]))

    summary: dict = {"accepted": [], "rejected": [], "closed": [], "retry": [], "skipped": [],
                     "waiting": [], "transitioned": []}
    per_author: dict[str, int] = {}
    touched: list[str] = []
    for issue in issues:
        n = int(issue["number"])
        key = _login(issue).lower()
        if per_author.get(key, 0) >= MAX_PER_AUTHOR:
            summary["skipped"].append(n)
            continue
        per_author[key] = per_author.get(key, 0) + 1
        outcome, cid = _handle_issue(issue, campaigns_dir, ledger_root, private_jwk, now, run_id)
        summary[outcome].append(n)
        if cid is not None and cid not in touched:
            touched.append(cid)

    for cid in touched:
        if _transition_and_commit(cid, campaigns_dir, ledger_root, secret, now):
            summary["transitioned"].append(cid)
    return summary


def main() -> int:
    missing = [k for k in REQUIRED_ENV if not os.environ.get(k)]
    if missing:
        print(f"error: missing environment variables {missing}", file=sys.stderr)
        return 2
    summary = run(env=dict(os.environ))
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
