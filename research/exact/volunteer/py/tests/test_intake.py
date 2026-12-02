"""Tests of intake.process: each rule of spec section 3.4, in order."""
import json
import unittest

from tests.util import NOW, OLD, YOUNG, TEST_PRIV, WRONG_ENGINE_HASH, TempDirCase, make_campaign, make_part, make_submission, seal_text
from volunteer import intake
from volunteer.ledger import Ledger


class TestIntake(TempDirCase):
    def setUp(self):
        super().setUp()
        self.c = make_campaign(M=4, wu_size=2)
        self.ledger = Ledger(self.tmp / "ledger", self.c.id)

    def process(self, text, author="alice", created=OLD, c=None):
        return intake.process(text, campaign=c or self.c, ledger=self.ledger, private_jwk=TEST_PRIV,
                              issue=7, author=author, author_created=created, now=NOW)

    def test_honest_submission_accepted(self):
        sub = make_submission(self.c, 0, "alice")
        v = self.process(seal_text(self.c, sub))
        self.assertTrue(v.accepted, v.reason)
        self.assertEqual((v.reason, v.wu), ("accepted", 0))
        self.assertEqual(len(self.ledger.results()), 1)
        rec = self.ledger.results()[0]
        self.assertEqual(rec["account"], "alice")
        self.assertEqual(rec["issue"], 7)
        self.assertEqual(rec["received"], "2026-12-02T12:00:00Z")
        self.assertEqual(len(rec["canon_parts"]), 2)
        self.assertEqual(self.ledger.read_blob(0, "alice"), sub.to_json())

    def test_same_envelope_again_is_copied(self):
        text = seal_text(self.c, make_submission(self.c, 0, "alice"))
        self.assertTrue(self.process(text).accepted)
        v = self.process(text)
        self.assertEqual((v.accepted, v.reason), (False, "copied envelope"))

    def test_second_envelope_same_account_is_duplicate(self):
        self.assertTrue(self.process(seal_text(self.c, make_submission(self.c, 0, "alice"))).accepted)
        v = self.process(seal_text(self.c, make_submission(self.c, 0, "alice")))
        self.assertEqual((v.accepted, v.reason), (False, "duplicate"))
        self.assertEqual(len(self.ledger.results()), 1)

    def test_author_differs_from_account(self):
        v = self.process(seal_text(self.c, make_submission(self.c, 0, "alice")), author="bob")
        self.assertFalse(v.accepted)
        self.assertIn("not the author", v.reason)

    def test_young_account_rejected(self):
        v = self.process(seal_text(self.c, make_submission(self.c, 0, "alice")), created=YOUNG)
        self.assertFalse(v.accepted)
        self.assertIn("younger", v.reason)

    def test_wrong_engine_hash_rejected(self):
        v = self.process(seal_text(self.c, make_submission(self.c, 0, "alice", engine_sha256=WRONG_ENGINE_HASH)))
        self.assertFalse(v.accepted)
        self.assertIn("engine", v.reason)

    def test_missing_part_rejected(self):
        sub = make_submission(self.c, 0, "alice", parts=[make_part(self.c, 0)])
        v = self.process(seal_text(self.c, sub))
        self.assertFalse(v.accepted)
        self.assertIn("do not match", v.reason)

    def test_tampered_ciphertext_rejected(self):
        env = json.loads(seal_text(self.c, make_submission(self.c, 0, "alice")))
        env["ct"] = ("B" if env["ct"][0] == "A" else "A") + env["ct"][1:]
        v = self.process(json.dumps(env))
        self.assertFalse(v.accepted)
        self.assertIn("cannot open envelope", v.reason)
        self.assertEqual(self.ledger.results(), [])

    def test_closed_campaign_rejected(self):
        closed = make_campaign(M=4, wu_size=2, open=False)
        v = self.process(seal_text(closed, make_submission(closed, 0, "alice")), c=closed)
        self.assertEqual((v.accepted, v.reason), (False, "campaign closed"))

    def test_envelope_for_other_campaign_rejected(self):
        v = self.process(seal_text(self.c, make_submission(self.c, 0, "alice"), campaign_for_seal="OTHER-X"))
        self.assertFalse(v.accepted)
        self.assertIn("wrong campaign", v.reason)


if __name__ == "__main__":
    unittest.main()
