import json
import shutil
import unittest
from pathlib import Path
from uuid import uuid4

from actions_worker import GoldenConflict, record_golden, golden_plan
from volunteer import campaign as campaign_module
from volunteer.formats import PartResult
from volunteer.ledger import Ledger

CAMPAIGN_PATH = Path(__file__).resolve().parents[1] / "campaigns" / "TEST-N24" / "campaign.json"


def part(R, stdout=""):
    return PartResult(24, R, 0, 0, stdout, "CFG rcMain\nN=24 part=0/1 nodes=1 words=0 gwCalls=0 gwDead=0 gwStates=0\n")


class GoldenPlanTests(unittest.TestCase):
    def test_identical_retries_are_deduplicated(self):
        result = part(0)
        additions, conflicts = golden_plan([result], {0: result.canon()})
        self.assertEqual(additions, [])
        self.assertEqual(conflicts, [])


class GoldenRecordTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(__file__).resolve().parent / f".test-ledger-{uuid4().hex}"
        self.tmp.mkdir()
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.campaign = campaign_module.load(CAMPAIGN_PATH)
        self.ledger = Ledger(self.tmp, self.campaign.id)

    def record(self, part_result, run_id):
        return record_golden(
            self.campaign, self.ledger, [part_result], run_id=run_id,
            commit_sha="a" * 40, ledger_commit_sha="b" * 40,
            engine_hash=self.campaign.engine["sha256_wasm"],
            binary_hash="c" * 64, wu=0,
        )

    def test_retry_keeps_one_trusted_result_and_records_commit_provenance(self):
        result = part(0)
        self.assertEqual(self.record(result, "101"), "recorded")
        self.assertEqual(self.record(result, "102"), "duplicate")
        trusted = self.ledger._read_ndjson(self.ledger.dir / "trusted.ndjson")
        self.assertEqual(len(trusted), 1)
        self.assertEqual(trusted[0]["run_id"], "101")
        self.assertEqual(trusted[0]["commit_sha"], "a" * 40)
        self.assertEqual(trusted[0]["ledger_commit_sha"], "b" * 40)
        self.assertEqual(trusted[0]["binary_sha256"], "c" * 64)
        runs = self.ledger._read_ndjson(self.ledger.dir / "golden-runs.ndjson")
        self.assertEqual([entry["outcome"] for entry in runs], ["recorded", "duplicate"])

    def test_conflict_does_not_replace_a_trusted_part(self):
        original = part(0)
        self.record(original, "101")
        with self.assertRaises(GoldenConflict):
            self.record(part(0, "different\n"), "102")
        with self.assertRaises(GoldenConflict):
            self.record(part(0, "different\n"), "103")
        self.assertEqual(self.ledger.trusted(), {0: original.canon()})
        self.assertEqual(len(self.ledger.golden_conflicts()), 1)
        conflict = self.ledger.golden_conflicts()[0]
        self.assertEqual(conflict["run_id"], "102")
        self.assertEqual(conflict["commit_sha"], "a" * 40)
        runs = self.ledger._read_ndjson(self.ledger.dir / "golden-runs.ndjson")
        self.assertEqual([entry["outcome"] for entry in runs], ["recorded", "conflict", "conflict"])
        status = json.loads((self.ledger.dir / "status.json").read_text(encoding="utf-8"))
        self.assertEqual(status["disputed"], [0])

    def test_conflicting_golden_is_reported_without_replacing_existing(self):
        original = part(0)
        replacement = part(0, "different\n")
        additions, conflicts = golden_plan([replacement], {0: original.canon()})
        self.assertEqual(additions, [])
        self.assertEqual(conflicts, [{
            "R": 0, "existing_canon": original.canon(), "reported_canon": replacement.canon(),
        }])

    def test_new_golden_parts_are_added(self):
        result = part(0)
        additions, conflicts = golden_plan([result], {})
        self.assertEqual(additions, [result])
        self.assertEqual(conflicts, [])


if __name__ == "__main__":
    unittest.main()
