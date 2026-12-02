import dataclasses
"""Tests of checks.py: words, parts (each stderr rule broken once) and submissions."""
import unittest
from dataclasses import replace

from tests.util import make_campaign, make_part, make_submission
from volunteer.checks import check_part, check_submission, check_word
from volunteer.campaign import wu_parts


def stderr_lines(p):
    return p.stderr[:-1].split("\n")


def with_stderr(p, lines):
    return replace(p, stderr="\n".join(lines) + "\n")


class TestCheckWord(unittest.TestCase):
    def test_valid_word(self):
        self.assertEqual(check_word("eeennnwwwsss", 12), [])

    def test_wrong_length(self):
        self.assertTrue(check_word("eeennnwwwsss", 10))

    def test_bad_letter(self):
        self.assertTrue(any("letters" in e for e in check_word("eeexnnwwwsss", 12)))

    def test_not_closed(self):
        self.assertIn("word is not closed", check_word("eeeennnwwwss", 12))

    def test_self_intersecting(self):
        errs = check_word("enws" * 6, 24)
        self.assertIn("word is self-intersecting", errs)


class TestCheckPart(unittest.TestCase):
    def setUp(self):
        self.c = make_campaign(M=4, wu_size=2)
        self.p = make_part(self.c, 0)

    def test_valid_part(self):
        self.assertEqual(check_part(self.p, self.c, 0), ([], []))

    def test_N_mismatch(self):
        errs, _ = check_part(replace(self.p, N=25), self.c, 0)
        self.assertTrue(errs)

    def test_P_mismatch(self):
        errs, _ = check_part(replace(self.p, P=1), self.c, 0)
        self.assertTrue(errs)

    def test_R_mismatch(self):
        errs, _ = check_part(self.p, self.c, 1)
        self.assertTrue(errs)

    def test_exit_nonzero(self):
        errs, _ = check_part(replace(self.p, exit=1), self.c, 0)
        self.assertTrue(errs)

    def test_stderr_without_final_newline(self):
        errs, _ = check_part(replace(self.p, stderr=self.p.stderr[:-1]), self.c, 0)
        self.assertTrue(errs)

    def test_wrong_cfg_line(self):
        lines = stderr_lines(self.p)
        lines[0] = "CFG rcPlane"
        errs, _ = check_part(with_stderr(self.p, lines), self.c, 0)
        self.assertTrue(any("CFG" in e for e in errs))

    def test_malformed_result_line(self):
        lines = stderr_lines(self.p)
        lines[1] = "RESULT junk"
        errs, _ = check_part(with_stderr(self.p, lines), self.c, 0)
        self.assertTrue(errs)

    def test_result_n_wrong(self):
        lines = stderr_lines(self.p)
        lines[1] = lines[1].replace("n=24", "n=25")
        errs, _ = check_part(with_stderr(self.p, lines), self.c, 0)
        self.assertTrue(errs)

    def test_result_r_wrong(self):
        lines = stderr_lines(self.p)
        lines[1] = lines[1].replace("r=0 ", "r=3 ")
        errs, _ = check_part(with_stderr(self.p, lines), self.c, 0)
        self.assertTrue(errs)

    def test_result_m_wrong(self):
        lines = stderr_lines(self.p)
        lines[1] = lines[1].replace("m=4", "m=5")
        errs, _ = check_part(with_stderr(self.p, lines), self.c, 0)
        self.assertTrue(errs)

    def test_targets_out_of_order(self):
        lines = stderr_lines(self.p)
        lines[1], lines[2] = lines[2], lines[1]
        errs, _ = check_part(with_stderr(self.p, lines), self.c, 0)
        self.assertTrue(any("targets" in e for e in errs))

    def test_count_line_missing(self):
        lines = stderr_lines(self.p)
        lines[-1] = "something else"
        errs, _ = check_part(with_stderr(self.p, lines), self.c, 0)
        self.assertTrue(any("count line" in e for e in errs))

    def test_count_line_part_wrong(self):
        lines = stderr_lines(self.p)
        lines[-1] = lines[-1].replace("part=0/4", "part=1/4")
        errs, _ = check_part(with_stderr(self.p, lines), self.c, 0)
        self.assertTrue(errs)

    def test_stdout_without_final_newline(self):
        errs, _ = check_part(replace(self.p, stdout=self.p.stdout[:-1]), self.c, 0)
        self.assertTrue(any("newline" in e for e in errs))

    def test_stdout_bad_word(self):
        errs, _ = check_part(replace(self.p, stdout="x" * 24 + "\n"), self.c, 0)
        self.assertTrue(errs)

    def test_words_count_mismatch(self):
        errs, _ = check_part(replace(self.p, stdout=self.p.stdout + self.p.stdout), self.c, 0)
        self.assertTrue(any("words=" in e for e in errs))

    def test_ok_false_is_collected_not_an_error(self):
        lines = stderr_lines(self.p)
        lines[1] = lines[1].replace("ok=true", "ok=false")
        errs, ok_false = check_part(with_stderr(self.p, lines), self.c, 0)
        self.assertEqual(errs, [])
        self.assertEqual(ok_false, [(0, "4_1")])


class TestCheckSubmission(unittest.TestCase):
    def setUp(self):
        self.c = make_campaign(M=4, wu_size=2)

    def test_valid(self):
        s = make_submission(self.c, 0)
        self.assertEqual(check_submission(s, self.c, "alice"), ([], []))

    def test_author_differs(self):
        errs, _ = check_submission(make_submission(self.c, 0), self.c, "bob")
        self.assertTrue(errs)

    def test_earlier_engine_hash(self):
        c = dataclasses.replace(self.c, engine={**self.c.engine, "earlier_sha256_wasm": ["3" * 64]})
        errs, _ = check_submission(make_submission(c, 0, engine_sha256="3" * 64), c, "alice")
        self.assertFalse(any("engine" in e for e in errs))

    def test_wrong_engine_hash(self):
        errs, _ = check_submission(make_submission(self.c, 0, engine_sha256="2" * 64), self.c, "alice")
        self.assertTrue(any("engine" in e for e in errs))

    def test_wrong_client(self):
        errs, _ = check_submission(make_submission(self.c, 0, client="native-1"), self.c, "alice")
        self.assertTrue(errs)

    def test_wu_out_of_range(self):
        errs, _ = check_submission(make_submission(self.c, 5, parts=[]), self.c, "alice")
        self.assertTrue(errs)

    def test_missing_part(self):
        s = make_submission(self.c, 0, parts=[make_part(self.c, 0)])
        errs, _ = check_submission(s, self.c, "alice")
        self.assertTrue(any("do not match" in e for e in errs))

    def test_ok_false_gathered(self):
        p = make_part(self.c, 1)
        lines = stderr_lines(p)
        lines[1] = lines[1].replace("ok=true", "ok=false")
        p = with_stderr(p, lines)
        s = make_submission(self.c, 0, parts=[make_part(self.c, 0), p])
        errs, ok_false = check_submission(s, self.c, "alice")
        self.assertEqual(errs, [])
        self.assertEqual(ok_false, [(1, "4_1")])


if __name__ == "__main__":
    unittest.main()
