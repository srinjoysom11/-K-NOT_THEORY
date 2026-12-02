"""Tests of run_intake.py with fake gh, git and download.  Nothing talks to GitHub."""
import json
import os
import re
import unittest
from unittest import mock

import run_intake
from tests.util import NOW, TEST_PRIV, TempDirCase, make_campaign, make_submission, seal_text
from volunteer import campaign as camp

ENV = {"GH_TOKEN": "t", "VOL_PRIVATE_KEY": json.dumps(TEST_PRIV), "GITHUB_REPOSITORY": "o/r",
       "GITHUB_RUN_ID": "77"}


class FakeGh:
    def __init__(self, issues, created):
        self.issues, self.created, self.calls = issues, created, []

    def __call__(self, *args):
        self.calls.append(("gh",) + args)
        if args[:2] == ("issue", "list"):
            return json.dumps(self.issues)
        if args[0] == "api":
            return self.created[args[1].split("/", 1)[1]] + "\n"
        if args[:2] == ("pr", "create"):
            return "https://github.com/o/r/pull/99\n"
        return ""


class FakeGit:
    def __init__(self):
        self.calls = []

    def __call__(self, *args):
        self.calls.append(("git",) + args)
        return ""


class FakeDownload:
    def __init__(self, files):
        self.files, self.urls = files, []

    def __call__(self, url):
        self.urls.append(url)
        if url not in self.files:
            raise OSError("no such file")
        return self.files[url]


def attachment_body(n):
    return f"Attach the file below.\nhttps://github.com/user-attachments/files/{100 + n}/f{n}.vres.txt"


def issue(n, login="alice", body=None):
    return {"number": n, "author": {"login": login}, "title": "vol-result", "body": body or attachment_body(n)}


class TestRunIntake(TempDirCase):
    def setUp(self):
        super().setUp()
        self.c = make_campaign(M=4, wu_size=2)
        self.campaigns = self.tmp / "campaigns"
        camp.save(self.c, self.campaigns / self.c.id / "campaign.json")
        self.ledger_root = self.tmp / "ledger"

    def run_with(self, issues, files, created=None):
        created = created or {"alice": "2020-01-01T00:00:00Z", "bob": "2020-01-01T00:00:00Z"}
        fg, gt, fd = FakeGh(issues, created), FakeGit(), FakeDownload(files)
        with mock.patch.object(run_intake, "gh", fg), mock.patch.object(run_intake, "git", gt), \
                mock.patch.object(run_intake, "download", fd):
            summary = run_intake.run(env=ENV, campaigns_dir=self.campaigns, ledger_root=self.ledger_root, now=NOW)
        return summary, fg, gt, fd

    def test_accepted_issue_commit_push_pr_merge_comment_close_in_order(self):
        url = attachment_body(5).split("\n")[1].split(" ")[0]
        env_text = seal_text(self.c, make_submission(self.c, 0, "alice"))
        summary, fg, gt, _ = self.run_with([issue(5)], {url: env_text.encode()})
        self.assertEqual(summary["accepted"], [5])
        self.assertEqual(summary["transitioned"], [self.c.id])
        self.assertEqual(fg.calls[0][:2], ("gh", "issue"))
        self.assertEqual(fg.calls[1], ("gh", "api", "users/alice", "--jq", ".created_at"))
        self.assertEqual(gt.calls[0], ("git", "switch", "-c", "vol/inbox/issue-5"))
        self.assertEqual(gt.calls[1][:3], ("git", "add", "--"))
        self.assertEqual(gt.calls[2], ("git", "commit", "-m", "vol: TEST-N24 WU 0 by @alice (issue #5)"))
        self.assertEqual(gt.calls[3], ("git", "push", "origin", "HEAD"))
        self.assertEqual(fg.calls[2], ("gh", "pr", "create", "--base", "vol/ledger", "--head", "vol/inbox/issue-5",
                                       "--title", "vol: TEST-N24 WU 0 by @alice (issue #5)",
                                       "--body", "Validated by vol-intake run 77."))
        self.assertEqual(fg.calls[3], ("gh", "pr", "merge", "--squash", "--delete-branch", "https://github.com/o/r/pull/99"))
        self.assertEqual(gt.calls[4], ("git", "switch", "vol/ledger"))
        self.assertEqual(gt.calls[5], ("git", "pull", "--ff-only"))
        self.assertEqual(fg.calls[4][:4], ("gh", "issue", "comment", "5"))
        self.assertTrue(re.match(r"accepted: WU 0, canonical hash [0-9a-f]{12}$", fg.calls[4][5]))
        self.assertEqual(fg.calls[5], ("gh", "issue", "close", "5"))
        # the status commit comes after the issue is closed
        self.assertEqual(gt.calls[6][:3], ("git", "add", "--"))
        self.assertEqual(gt.calls[7], ("git", "commit", "-m", "vol: status TEST-N24"))
        self.assertEqual(gt.calls[8], ("git", "push", "origin", "HEAD"))

    def test_rejected_issue_comment_label_close(self):
        url = attachment_body(6).split("\n")[1].split(" ")[0]
        bad = seal_text(self.c, make_submission(self.c, 0, "bob", engine_sha256="2" * 64))
        summary, fg, gt, _ = self.run_with([issue(6, "bob")], {url: bad.encode()}, )
        self.assertEqual(summary["rejected"], [6])
        self.assertEqual(gt.calls, [])
        self.assertEqual(fg.calls[2][:4], ("gh", "issue", "comment", "6"))
        self.assertTrue(fg.calls[2][5].startswith("rejected: "))
        self.assertEqual(fg.calls[3], ("gh", "issue", "edit", "6", "--add-label", "vol-rejected"))
        self.assertEqual(fg.calls[4], ("gh", "issue", "close", "6"))

    def test_status_commit_uses_credit_and_conflicts_like_the_cli(self):
        # run_intake and `cli transition` must decide the same way: the fork credit and the conflicts count
        from pathlib import Path
        from volunteer import cli
        from volunteer.ledger import Ledger
        L = Ledger(self.ledger_root, self.c.id)
        from tests.util import make_part
        for R in (0, 1):                                   # wu 0 is trusted, so it is accepted
            L.append_trusted(R, make_part(self.c, R).canon(), "9")
        L.append_credit(0, "carol", "9")
        L.append_conflict({"wu": 1, "R": 2, "trusted": "a", "new": "b", "fork": "carol/x", "run_id": "9", "assignment": "a" * 32})
        with mock.patch.object(run_intake, "git", FakeGit()):
            self.assertTrue(run_intake._transition_and_commit(self.c.id, self.campaigns, self.ledger_root, None, NOW))
        via_intake = json.loads((L.dir / "status.json").read_text())
        self.assertEqual(via_intake["credit"], {"carol": 1})   # lost if credit.ndjson is not passed
        self.assertIn(1, via_intake["disputed"])          # the conflict makes wu 1 disputed
        state, status = cli._decide(self.c, L, None)
        same = lambda x: {k: v for k, v in json.loads(json.dumps(x)).items() if k != "generated"}
        self.assertEqual(same(via_intake), same(status))
        self.assertEqual(same(json.loads((L.dir / "state.json").read_text())), same(state))

    def test_per_author_limit_of_20(self):
        issues = [issue(n, "alice", body="no attachment here") for n in range(1, 22)]
        summary, fg, _, _ = self.run_with(issues, {})
        self.assertEqual(summary["skipped"], [21])
        self.assertEqual(len(summary["closed"]), 20)
        comments = [c for c in fg.calls if c[:3] == ("gh", "issue", "comment")]
        self.assertEqual(len(comments), 20)

    def test_body_without_attachment_is_closed(self):
        summary, fg, _, fd = self.run_with([issue(8, body="just text")], {})
        self.assertEqual(summary["closed"], [8])
        self.assertEqual(fd.urls, [])
        self.assertEqual(fg.calls[2], ("gh", "issue", "comment", "8", "--body", "no .vres.txt attachment found"))
        self.assertEqual(fg.calls[3], ("gh", "issue", "close", "8"))

    def test_oversized_download_is_rejected(self):
        url = attachment_body(9).split("\n")[1].split(" ")[0]
        big = b"x" * (16 * 1024 * 1024 + 1)
        summary, fg, _, _ = self.run_with([issue(9)], {url: big})
        self.assertEqual(summary["rejected"], [9])
        self.assertIn("larger than 16 MiB", fg.calls[2][5])

    def test_invalid_login_is_rejected(self):
        summary, fg, _, _ = self.run_with([issue(10, "bad_name")], {})
        self.assertEqual(summary["rejected"], [10])
        self.assertEqual(fg.calls[1][:4], ("gh", "issue", "comment", "10"))
        self.assertEqual(fg.calls[1][5], "rejected: invalid account name")

    def test_unknown_campaign_is_rejected(self):
        url = attachment_body(11).split("\n")[1].split(" ")[0]
        summary, fg, _, _ = self.run_with([issue(11)], {url: json.dumps({"campaign": "NOPE"}).encode()})
        self.assertEqual(summary["rejected"], [11])
        self.assertEqual(fg.calls[2][5], "rejected: unknown campaign")

    def test_failed_download_leaves_issue_open(self):
        summary, fg, _, _ = self.run_with([issue(12)], {})
        self.assertEqual(summary["retry"], [12])
        self.assertFalse(any(c[:3] == ("gh", "issue", "close") for c in fg.calls))

    def test_missing_environment_exits_2(self):
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertEqual(run_intake.main(), 2)


if __name__ == "__main__":
    unittest.main()
