"""Tests of secrets_.py: the keyed helpers of spec section 2.5."""
import unittest

from tests.util import SECRET
from volunteer import secrets_ as s


class TestSecrets(unittest.TestCase):
    def test_hmac_hex_shape_and_determinism(self):
        h = s.hmac_hex(SECRET, "m")
        self.assertEqual(len(h), 64)
        self.assertEqual(h, s.hmac_hex(SECRET, "m"))
        self.assertNotEqual(h, s.hmac_hex(SECRET, "n"))

    def test_hmac_hex_rejects_bad_secret(self):
        for bad in ("", "zz", "abc"):
            with self.assertRaises(ValueError):
                s.hmac_hex(bad, "m")

    def test_hmac_id_and_canon_depend_on_campaign(self):
        self.assertNotEqual(s.hmac_id(SECRET, "A", 3), s.hmac_id(SECRET, "B", 3))
        self.assertNotEqual(s.hmac_canon(SECRET, "A", 3, "x"), s.hmac_canon(SECRET, "A", 3, "y"))

    def test_is_ringer_extremes(self):
        self.assertTrue(all(s.is_ringer(SECRET, "C", R, 1.0) for R in range(50)))
        self.assertFalse(any(s.is_ringer(SECRET, "C", R, 0.0) for R in range(50)))

    def test_audit_pick_extremes(self):
        self.assertTrue(s.audit_pick(SECRET, "C", 0, 1.0))
        self.assertFalse(s.audit_pick(SECRET, "C", 0, 0.0))

    def test_audit_parts_are_k_of_the_parts(self):
        parts = [4, 5, 6, 7]
        chosen = s.audit_parts(SECRET, "C", 1, parts, 2)
        self.assertEqual(len(chosen), 2)
        self.assertTrue(set(chosen) <= set(parts))
        self.assertEqual(chosen, s.audit_parts(SECRET, "C", 1, parts, 2))
        self.assertEqual(s.audit_parts(SECRET, "C", 1, parts, 10), parts)


if __name__ == "__main__":
    unittest.main()
