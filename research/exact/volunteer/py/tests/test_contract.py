"""The DONE contract files and the vectors in spec/vectors must agree with the Python code."""
import contextlib
import io
import json
import unittest

from tests.util import VECTORS, TempDirCase
from volunteer import campaign as camp
from volunteer import crypto
from volunteer.checks import check_part
from volunteer.cli import main
from volunteer.formats import PartResult, Submission, canon_wu


class TestContract(unittest.TestCase):
    def test_verify_vectors_passes(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = main(["verify-vectors"])
        self.assertEqual(code, 0, out.getvalue())
        self.assertIn("verify-vectors OK", out.getvalue())

    def test_canon_of_part_matches_vector(self):
        doc = json.loads((VECTORS / "part_n24.json").read_text(encoding="utf-8"))
        part = PartResult.from_json(doc["part"])
        self.assertEqual(part.canon(), doc["canon"])
        self.assertEqual(canon_wu([part]), doc["canon_wu"])

    def test_sealed_js_vector_opens_to_submission(self):
        priv = json.loads((VECTORS / "TEST_ONLY_key.priv.jwk").read_text(encoding="utf-8"))
        text = (VECTORS / "sealed_by_js.vres.txt").read_text(encoding="utf-8")
        campaign_id, sub = crypto.open_envelope(priv, text)
        self.assertEqual(campaign_id, "TEST-N24")
        self.assertEqual(sub, json.loads((VECTORS / "submission_n24.json").read_text(encoding="utf-8")))

    def test_vector_part_passes_check_part_for_TEST_N24(self):
        c = camp.load(VECTORS.parent.parent / "campaigns" / "TEST-N24" / "campaign.json")
        doc = json.loads((VECTORS / "part_n24.json").read_text(encoding="utf-8"))
        part = PartResult.from_json(doc["part"])
        self.assertEqual(check_part(part, c, 0), ([], []))
        sub = Submission.from_json(json.loads((VECTORS / "submission_n24.json").read_text(encoding="utf-8")))
        self.assertEqual(sub.parts[0].canon(), part.canon())


if __name__ == "__main__":
    unittest.main()
