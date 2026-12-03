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
        self.assertEqual(sorted(json.loads(path.read_text())), sorted(k for k, v in asdict(c).items() if v is not None))

    def test_load_rejects_bad_values(self):
        c = make_campaign()
        for bad in ({"quorum": 0}, {"audit_rate": 2.0}, {"P": 2}, {"wu_size": 0}):
            path = self.tmp / "bad.json"
            d = asdict(c)
            d.update(bad)
            path.write_text(json.dumps(d))
            with self.assertRaises(ValueError, msg=str(bad)):
                camp.load(path)

    def test_new_reads_targets_from_lean(self):
        lean = self.tmp / "Targets.lean"
        lean.write_text('def targets : List Target := [\n  ⟨"4_1", 30, x⟩, ⟨"3_1", 24, y⟩,\n  ⟨"5_1", 34, z⟩, ⟨"8_20", 44, w⟩ ]\ndef rcMain := 0\n')
        c = camp.new("TEST-X24", 24, 0, 1, lean, "owner/repo", quorum=3)
        self.assertEqual((c.M, c.quorum, c.targets, c.runner), (1, 3, TEST_TARGETS, None))

    def test_new_rejects_unknown_policy(self):
        lean = self.tmp / "Targets.lean"
        lean.write_text('def targets : List Target := [\n  ⟨"4_1", 30, x⟩, ⟨"3_1", 24, y⟩,\n  ⟨"5_1", 34, z⟩, ⟨"8_20", 44, w⟩ ]\ndef rcMain := 0\n')
        with self.assertRaises(ValueError):
            camp.new("X", 24, 0, 1, lean, "o/r", nonsense=1)

    def test_real_targets_file_reads(self):
        from volunteer.cli import TARGETS_LEAN
        from volunteer.targets import read_targets
        names = [t["name"] for t in read_targets(TARGETS_LEAN)]
        self.assertEqual(names[:4], ["3_1", "4_1", "5_1", "5_2"])

    def test_old_campaigns_with_engine_and_key_still_load(self):
        for p in sorted((camp.Path(__file__).resolve().parents[2] / "campaigns").glob("*/campaign.json")):
            camp.load(p)


if __name__ == "__main__":
    unittest.main()
