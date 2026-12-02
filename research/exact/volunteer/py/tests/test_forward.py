"""Tests of the forwarding flow: one sealed part per issue comment (run_intake + intake.process_parts)."""
import json
import unittest
from datetime import timedelta
from unittest import mock

import run_intake
from tests.test_run_intake import ENV, FakeDownload, FakeGit
from tests.util import NOW, TempDirCase, make_campaign, make_part, make_submission, seal_text
from volunteer import campaign as camp
from volunteer import intake
from volunteer.ledger import Ledger


class FakeGhComments:
    """gh with issue comments: comments = {issue number: [(login, body), ...]}."""

    def __init__(self, issues, comments, created=None):
        self.issues, self.comments, self.calls = issues, comments, []
        self.created = created or {"alice": "2020-01-01T00:00:00Z", "bob": "2020-01-01T00:00:00Z"}

    def __call__(self, *args):
        self.calls.append(("gh",) + args)
        if args[:2] == ("issue", "list"):
            return json.dumps(self.issues)
        if args[:2] == ("api", "--paginate"):
            n = int(args[2].split("/")[4])
            return "".join(json.dumps({"login": lg, "body": b}) + "\n" for lg, b in self.comments.get(n, []))
        if args[0] == "api":
            return self.created[args[1].split("/", 1)[1]] + "\n"
        if args[:2] == ("pr", "create"):
            return "https://github.com/o/r/pull/99\n"
        return ""


def fwd_issue(n, login="alice", updated="2026-12-02T11:00:00Z"):
    return {"number": n, "author": {"login": login}, "title": f"vol-result TEST-N24 WU 0",
            "body": "Sent by the compute page.\n" + run_intake.FORWARD_MARK, "labels": [], "updatedAt": updated}


def part_comment(c, R, account="alice", wu=0):
    sub = make_submission(c, wu, account=account, parts=[make_part(c, R)])
    return f"part {R}\n```vres\n{seal_text(c, sub)}\n```\n"


class TestForward(TempDirCase):
    def setUp(self):
        super().setUp()
        self.c = make_campaign(M=4, wu_size=2)
        self.campaigns = self.tmp / "campaigns"
        camp.save(self.c, self.campaigns / self.c.id / "campaign.json")
        self.ledger_root = self.tmp / "ledger"

    def run_with(self, issues, comments):
        fg, gt = FakeGhComments(issues, comments), FakeGit()
        with mock.patch.object(run_intake, "gh", fg), mock.patch.object(run_intake, "git", gt), \
                mock.patch.object(run_intake, "download", FakeDownload({})):
            summary = run_intake.run(env=ENV, campaigns_dir=self.campaigns, ledger_root=self.ledger_root, now=NOW)
        return summary, fg, gt

    def test_complete_parts_are_accepted(self):
        comments = {5: [("alice", part_comment(self.c, 1)), ("alice", part_comment(self.c, 0))]}
        summary, fg, gt = self.run_with([fwd_issue(5)], comments)
        self.assertEqual(summary["accepted"], [5])
        rec = Ledger(self.ledger_root, self.c.id).results()[0]
        self.assertEqual(rec["wu"], 0)
        self.assertEqual(len(rec["ct_parts"]), 2)
        self.assertIn(("gh", "issue", "close", "5"), fg.calls)

    def test_incomplete_waits_and_writes_nothing(self):
        summary, fg, gt = self.run_with([fwd_issue(6)], {6: [("alice", part_comment(self.c, 0))]})
        self.assertEqual(summary["waiting"], [6])
        self.assertEqual(Ledger(self.ledger_root, self.c.id).results(), [])
        self.assertFalse([c for c in fg.calls if c[1:3] in (("issue", "close"), ("issue", "comment"))])
        self.assertEqual(gt.calls, [])

    def test_no_parts_yet_waits(self):
        summary, _, _ = self.run_with([fwd_issue(7)], {})
        self.assertEqual(summary["waiting"], [7])

    def test_stale_incomplete_is_closed(self):
        old = (NOW - timedelta(days=8)).strftime("%Y-%m-%dT%H:%M:%SZ")
        summary, fg, _ = self.run_with([fwd_issue(8, updated=old)], {8: [("alice", part_comment(self.c, 0))]})
        self.assertEqual(summary["closed"], [8])
        self.assertIn(("gh", "issue", "close", "8"), fg.calls)

    def test_comments_by_others_are_ignored(self):
        comments = {9: [("alice", part_comment(self.c, 0)), ("bob", part_comment(self.c, 1, account="bob"))]}
        summary, _, _ = self.run_with([fwd_issue(9)], comments)
        self.assertEqual(summary["waiting"], [9])

    def test_part_of_another_account_is_rejected(self):
        comments = {10: [("alice", part_comment(self.c, 0)), ("alice", part_comment(self.c, 1, account="bob"))]}
        summary, _, _ = self.run_with([fwd_issue(10)], comments)
        self.assertEqual(summary["rejected"], [10])

    def test_same_part_twice_is_fine_if_identical(self):
        p0 = part_comment(self.c, 0)
        comments = {11: [("alice", p0), ("alice", p0), ("alice", part_comment(self.c, 1))]}
        summary, _, _ = self.run_with([fwd_issue(11)], comments)
        self.assertEqual(summary["accepted"], [11])

    def test_issue_found_by_title_without_label(self):
        comments = {12: [("alice", part_comment(self.c, 0)), ("alice", part_comment(self.c, 1))]}
        unrelated = {"number": 13, "author": {"login": "bob"}, "title": "a bug report", "body": "", "labels": []}
        summary, fg, _ = self.run_with([fwd_issue(12), unrelated], comments)
        self.assertEqual(summary["accepted"], [12])
        self.assertFalse([c for c in fg.calls if "13" in c])


class TestMerge(unittest.TestCase):
    def test_conflicting_parts(self):
        c = make_campaign(M=4, wu_size=2)
        a = make_submission(c, 0, parts=[make_part(c, 0)]).to_json()
        b = make_submission(c, 0, parts=[make_part(c, 0, nodes=7)]).to_json()
        merged, why = intake.merge_parts([a, b])
        self.assertIsNone(merged)
        self.assertIn("two different results", why)

    def test_header_must_agree(self):
        c = make_campaign(M=4, wu_size=2)
        a = make_submission(c, 0, parts=[make_part(c, 0)]).to_json()
        b = make_submission(c, 1, parts=[make_part(c, 2)]).to_json()
        self.assertEqual(intake.merge_parts([a, b])[1], "the parts disagree on wu")


if __name__ == "__main__":
    unittest.main()
