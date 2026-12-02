"""Tests of transition.decide and transition.audit_queue (spec section 3.6)."""
import unittest


from tests.util import NOW, SECRET, make_campaign, make_part, make_result
from volunteer import transition as tr
from volunteer.secrets_ import hmac_canon, hmac_id


def decide(c, results, trusted=None, ringers=None, secret=None):
    return tr.decide(c, results, trusted or {}, ringers or {}, secret, NOW)


class TestDecide(unittest.TestCase):
    def setUp(self):
        self.c = make_campaign(M=4, wu_size=2)
        self.good = {R: make_part(self.c, R) for R in range(4)}
        self.bad_R0 = make_part(self.c, 0, nodes=5)   # same words, different count line, so a different canon

    def test_two_agreeing_accounts_accepted_by_quorum(self):
        res = [make_result(self.c, "alice", 0, [self.good[0], self.good[1]]),
               make_result(self.c, "bob", 0, [self.good[0], self.good[1]])]
        state, status = decide(self.c, res)
        self.assertEqual(state["wus"][0]["status"], "accepted")
        self.assertEqual(state["wus"][0]["how"], "quorum")
        self.assertEqual(state["wus"][0]["accounts"], ["alice", "bob"])
        self.assertEqual(status["accepted"], 1)
        self.assertEqual(status["need0"], [1])

    def test_one_account_gives_need1(self):
        res = [make_result(self.c, "alice", 0, [self.good[0], self.good[1]])]
        state, status = decide(self.c, res)
        self.assertEqual(state["wus"][0]["status"], "need")
        self.assertEqual(status["need1"], [[0, "alice"]])
        self.assertEqual(status["need0"], [1])

    def test_two_disagreeing_accounts_disputed(self):
        res = [make_result(self.c, "alice", 0, [self.good[0], self.good[1]]),
               make_result(self.c, "bob", 0, [self.bad_R0, self.good[1]])]
        state, status = decide(self.c, res)
        self.assertEqual(state["wus"][0]["status"], "disputed")
        self.assertEqual(status["disputed"], [0])

    def test_trusted_disagreement_strikes_and_returns_to_need(self):
        trusted = {0: self.good[0].canon()}
        res = [make_result(self.c, "alice", 0, [self.bad_R0, self.good[1]])]
        state, status = decide(self.c, res, trusted=trusted)
        self.assertEqual(state["struck"], {"alice": "part 0 disagrees with trusted"})
        self.assertEqual(state["wus"][0]["status"], "need")
        self.assertEqual(state["wus"][0]["accounts"], [])
        self.assertIn(0, status["need0"])

    def test_ringer_mismatch_strikes_only_with_secret(self):
        ringers = {hmac_id(SECRET, self.c.id, 0): hmac_canon(SECRET, self.c.id, 0, self.good[0].canon())}
        res = [make_result(self.c, "alice", 0, [self.bad_R0, self.good[1]])]
        with_secret, _ = decide(self.c, res, ringers=ringers, secret=SECRET)
        self.assertEqual(with_secret["struck"], {"alice": "ringer 0"})
        without, _ = decide(self.c, res, ringers=ringers, secret=None)
        self.assertEqual(without["struck"], {})

    def test_honest_ringer_does_not_strike(self):
        ringers = {hmac_id(SECRET, self.c.id, 0): hmac_canon(SECRET, self.c.id, 0, self.good[0].canon())}
        res = [make_result(self.c, "alice", 0, [self.good[0], self.good[1]])]
        state, _ = decide(self.c, res, ringers=ringers, secret=SECRET)
        self.assertEqual(state["struck"], {})

    def test_fully_trusted_accepted_by_trusted(self):
        trusted = {R: self.good[R].canon() for R in range(4)}
        state, status = decide(self.c, [], trusted=trusted)
        self.assertEqual(state["wus"][0]["how"], "trusted")
        self.assertEqual(state["wus"][1]["how"], "trusted")
        self.assertEqual(status["accepted"], 2)

    def test_credit_counts_accepted_units(self):
        res = [make_result(self.c, "alice", 0, [self.good[0], self.good[1]]),
               make_result(self.c, "bob", 0, [self.good[0], self.good[1]]),
               make_result(self.c, "alice", 1, [self.good[2], self.good[3]]),
               make_result(self.c, "bob", 1, [self.good[2], self.good[3]]),
               make_result(self.c, "carol", 1, [self.good[2], self.good[3]])]
        _, status = decide(self.c, res)
        # carol agrees with alice and bob on WU 1, so she is in the accepted group and gets one credit
        self.assertEqual(status["credit"], {"alice": 2, "bob": 2, "carol": 1})
        self.assertEqual(status["accepted"], 2)
        self.assertEqual(status["campaign"], "TEST-N24")
        self.assertEqual(status["generated"], "2026-12-02T12:00:00Z")

    def test_output_identical_across_runs(self):
        res = [make_result(self.c, "alice", 0, [self.good[0], self.good[1]]),
               make_result(self.c, "bob", 0, [self.bad_R0, self.good[1]])]
        self.assertEqual(decide(self.c, res, secret=SECRET), decide(self.c, res, secret=SECRET))


class TestAuditQueue(unittest.TestCase):
    def test_unbuilt_ringers_in_queue(self):
        c = make_campaign(M=4, wu_size=2, ringer_rate=1.0, audit_rate=0.0)
        state = {"wus": [{"status": "need"}, {"status": "need"}], "struck": {}}
        self.assertEqual(tr.audit_queue(c, state, {}, {}, SECRET), [0, 1, 2, 3])
        ringers = {hmac_id(SECRET, c.id, 0): "x"}
        self.assertEqual(tr.audit_queue(c, state, {}, ringers, SECRET), [1, 2, 3])
        self.assertEqual(tr.audit_queue(c, state, {1: "y"}, ringers, SECRET), [2, 3])

    def test_audit_picks_and_disputed_parts(self):
        c = make_campaign(M=4, wu_size=2, ringer_rate=0.0, audit_rate=1.0, audit_parts=1)
        state = {"wus": [{"status": "accepted", "how": "quorum"},
                         {"status": "disputed", "how": None}], "struck": {}}
        q = tr.audit_queue(c, state, {}, {}, SECRET)
        self.assertEqual(len(q), 3)            # one audit part of WU 0, and both parts of WU 1
        self.assertTrue({2, 3} <= set(q))
        self.assertTrue(set(q) <= {0, 1, 2, 3})

    def test_needs_secret(self):
        c = make_campaign(M=4, wu_size=2)
        with self.assertRaises(ValueError):
            tr.audit_queue(c, {"wus": [], "struck": {}}, {}, {}, None)


if __name__ == "__main__":
    unittest.main()
