"""Tests of audit.record (spec section 3.7)."""
import unittest

from tests.util import SECRET, TempDirCase, make_campaign, make_part
from volunteer import audit
from volunteer.ledger import Ledger
from volunteer.secrets_ import hmac_canon, hmac_id


class TestAuditRecord(TempDirCase):
    def setUp(self):
        super().setUp()
        self.ledger = Ledger(self.tmp / "ledger", "TEST-N24")

    def test_ringer_part_goes_to_ringers(self):
        c = make_campaign(M=4, wu_size=2, ringer_rate=1.0)
        part = make_part(c, 0)
        audit.record(c, self.ledger, SECRET, 0, part, "run-1")
        self.assertEqual(self.ledger.ringers(),
                         {hmac_id(SECRET, c.id, 0): hmac_canon(SECRET, c.id, 0, part.canon())})
        self.assertEqual(self.ledger.trusted(), {})

    def test_ordinary_part_goes_to_trusted(self):
        c = make_campaign(M=4, wu_size=2, ringer_rate=0.0)
        part = make_part(c, 1)
        audit.record(c, self.ledger, SECRET, 1, part, "run-2")
        self.assertEqual(self.ledger.trusted(), {1: part.canon()})
        self.assertEqual(self.ledger.ringers(), {})

    def test_ringer_needed_for_disputed_unit_is_public(self):
        c = make_campaign(M=4, wu_size=2, ringer_rate=1.0)
        self.ledger.write_state({"wus": [{"status": "disputed", "how": None, "canon_wu": None, "accounts": []},
                                         {"status": "need", "how": None, "canon_wu": None, "accounts": []}],
                                 "struck": {}})
        part = make_part(c, 0)
        audit.record(c, self.ledger, SECRET, 0, part, "run-3")
        self.assertEqual(self.ledger.trusted(), {0: part.canon()})
        self.assertEqual(self.ledger.ringers(), {})

    def test_part_header_must_match(self):
        c = make_campaign(M=4, wu_size=2)
        with self.assertRaises(ValueError):
            audit.record(c, self.ledger, SECRET, 2, make_part(c, 0), "run")
        with self.assertRaises(ValueError):
            audit.record(c, self.ledger, "", 0, make_part(c, 0), "run")


if __name__ == "__main__":
    unittest.main()
