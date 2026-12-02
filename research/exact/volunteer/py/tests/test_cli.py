"""Tests of the command line (cli.py)."""
import contextlib
import io
import json
import os
import unittest
from unittest import mock

from tests.util import SECRET, TEST_PRIV, TEST_TARGETS, TempDirCase, make_campaign, make_part, make_result, make_submission, seal_text
from volunteer import campaign as camp
from volunteer.cli import main
from volunteer.ledger import Ledger


def run_cli(*argv, env=None):
    out, err = io.StringIO(), io.StringIO()
    with mock.patch.dict(os.environ, env or {}, clear=True), contextlib.redirect_stdout(out), \
            contextlib.redirect_stderr(err):
        code = main(list(argv))
    return code, out.getvalue(), err.getvalue()


class TestCli(TempDirCase):
    def setUp(self):
        super().setUp()
        self.c = make_campaign(M=4, wu_size=2)
        self.camp_file = self.tmp / "TEST-N24" / "campaign.json"
        camp.save(self.c, self.camp_file)
        self.ledger_root = self.tmp / "ledger"

    def test_campaign_new_writes_file_and_prints_private_key(self):
        dist = self.tmp / "dist"
        dist.mkdir()
        (dist / "SHA256SUMS").write_text("a" * 64 + "  check42.mjs\n" + "b" * 64 + "  check42.wasm\n")
        (dist / "targets.json").write_text(json.dumps({"targets": TEST_TARGETS}))
        out_dir = self.tmp / "out"
        code, out, _ = run_cli("campaign-new", "--id", "NEW-1", "--N", "24", "--wu-size", "1",
                               "--engine-dist", str(dist), "--repo", "o/r", "--out", str(out_dir))
        self.assertEqual(code, 0)
        self.assertIn("d", json.loads(out))
        self.assertTrue((out_dir / "NEW-1" / "campaign.json").exists())
        code2, _, _ = run_cli("campaign-new", "--id", "NEW-1", "--N", "24", "--wu-size", "1",
                              "--engine-dist", str(dist), "--repo", "o/r", "--out", str(out_dir))
        self.assertEqual(code2, 1)

    def test_intake_accepts_and_rejects_with_exit_codes(self):
        env_path = self.tmp / "env.txt"
        env_path.write_text(seal_text(self.c, make_submission(self.c, 0, "alice")))
        args = ["intake", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root),
                "--envelope", str(env_path), "--issue", "3", "--author", "alice",
                "--author-created", "2020-01-01T00:00:00Z"]
        key_env = {"VOL_PRIVATE_KEY": json.dumps(TEST_PRIV)}
        code, out, _ = run_cli(*args, env=key_env)
        self.assertEqual(code, 0)
        self.assertTrue(json.loads(out)["accepted"])
        code2, out2, _ = run_cli(*args, env=key_env)
        self.assertEqual(code2, 3)
        self.assertEqual(json.loads(out2)["reason"], "copied envelope")

    def test_intake_needs_private_key(self):
        code, _, err = run_cli("intake", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root),
                               "--envelope", "x", "--issue", "1", "--author", "a",
                               "--author-created", "2020-01-01T00:00:00Z", env={})
        self.assertEqual(code, 2)

    def test_transition_writes_state_and_status(self):
        Ledger(self.ledger_root, self.c.id).append_result(make_result(self.c, "alice", 0))
        code, out, _ = run_cli("transition", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root))
        self.assertEqual(code, 0)
        ledger = Ledger(self.ledger_root, self.c.id)
        self.assertEqual(ledger.read_state()["wus"][0]["status"], "need")
        self.assertEqual(json.loads(out)["need1"], [[0, "alice"]])

    def test_transition_keeps_golden_conflicts_disputed(self):
        ledger = Ledger(self.ledger_root, self.c.id)
        ledger.dir.mkdir(parents=True)
        (ledger.dir / "golden-conflicts.ndjson").write_text('{"R":0,"wu":0}\n', encoding="utf-8")
        code, out, _ = run_cli("transition", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root))
        self.assertEqual(code, 0)
        status = json.loads(out)
        self.assertEqual(status["disputed"], [0])
        self.assertEqual(status["golden_conflicts"], [0])

    def test_audit_queue_needs_secret_and_prints_parts(self):
        code, _, _ = run_cli("audit-queue", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root), env={})
        self.assertEqual(code, 2)
        code2, out, _ = run_cli("audit-queue", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root),
                                env={"VOL_SECRET": SECRET})
        self.assertEqual(code2, 0)
        from volunteer.secrets_ import is_ringer
        expected = [R for R in range(self.c.M) if is_ringer(SECRET, self.c.id, R, self.c.ringer_rate)]
        self.assertEqual([int(x) for x in out.split()], expected)

    def test_audit_record_writes_trusted(self):
        part = make_part(self.c, 2)
        stdout, stderr = self.tmp / "o.txt", self.tmp / "e.txt"
        stdout.write_text(part.stdout)
        stderr.write_text(part.stderr)
        code, _, _ = run_cli("audit-record", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root),
                             "--R", "2", "--stdout", str(stdout), "--stderr", str(stderr), "--exit", "0",
                             "--run-id", "42", env={"VOL_SECRET": SECRET})
        self.assertEqual(code, 0)
        from volunteer.secrets_ import is_ringer
        ledger = Ledger(self.ledger_root, self.c.id)
        if is_ringer(SECRET, self.c.id, 2, self.c.ringer_rate):
            self.assertEqual(len(ledger.ringers()), 1)
            self.assertEqual(ledger.trusted(), {})
        else:
            self.assertEqual(ledger.trusted(), {2: part.canon()})


if __name__ == "__main__":
    unittest.main()
