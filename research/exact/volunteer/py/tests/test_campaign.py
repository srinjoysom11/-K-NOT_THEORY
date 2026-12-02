"""Tests of campaign.py."""
import json
import unittest
from dataclasses import asdict

from tests.util import TEST_TARGETS, TempDirCase, make_campaign
from volunteer import campaign as camp


class TestCampaign(TempDirCase):
    def test_parts_for_n(self):
        table = {24: 1, 28: 1, 30: 4, 32: 16, 34: 64, 36: 256, 38: 1024, 40: 4096, 42: 16384}
        for N, M in table.items():
            self.assertEqual(camp.parts_for_n(N), M, N)

    def test_n_wus_and_wu_parts(self):
        c = make_campaign(M=5, wu_size=2)
        self.assertEqual(camp.n_wus(c), 3)
        self.assertEqual(camp.wu_parts(c, 0), [0, 1])
        self.assertEqual(camp.wu_parts(c, 2), [4])
        with self.assertRaises(ValueError):
            camp.wu_parts(c, 3)

    def test_expected_targets(self):
        c = make_campaign(N=24)
        self.assertEqual(camp.expected_targets(c), ["4_1", "5_1", "8_20"])

    def test_save_and_load_round_trip(self):
        c = make_campaign()
        path = self.tmp / "campaign.json"
        camp.save(c, path)
        self.assertEqual(asdict(camp.load(path)), asdict(c))
        self.assertEqual(sorted(json.loads(path.read_text())), sorted(asdict(c)))

    def test_load_rejects_bad_values(self):
        c = make_campaign()
        for bad in ({"quorum": 0}, {"audit_rate": 2.0}, {"P": 2}, {"wu_size": 0}):
            path = self.tmp / "bad.json"
            d = asdict(c)
            d.update(bad)
            path.write_text(json.dumps(d))
            with self.assertRaises(ValueError, msg=str(bad)):
                camp.load(path)

    def test_new_reads_engine_dist(self):
        dist = self.tmp / "dist"
        dist.mkdir()
        (dist / "SHA256SUMS").write_text(f"{'a' * 64}  check42.mjs\n{'b' * 64}  check42.wasm\n{'c' * 64}  targets.json\n")
        (dist / "targets.json").write_text(json.dumps({"targets": TEST_TARGETS}))
        c, priv = camp.new("TEST-X24", 24, 0, 1, dist, "owner/repo", quorum=3)
        self.assertEqual(c.M, 1)
        self.assertEqual(c.engine["sha256_wasm"], "b" * 64)
        self.assertEqual(c.engine["sha256_mjs"], "a" * 64)
        self.assertEqual(c.quorum, 3)
        self.assertEqual(c.targets, TEST_TARGETS)
        self.assertIn("d", priv)
        self.assertNotIn("d", c.public_key)

    def test_new_rejects_unknown_policy(self):
        dist = self.tmp / "dist"
        dist.mkdir()
        with self.assertRaises(ValueError):
            camp.new("X", 24, 0, 1, dist, "o/r", nonsense=1)


if __name__ == "__main__":
    unittest.main()
