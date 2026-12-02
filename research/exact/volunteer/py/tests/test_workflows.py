"""Tests of the shell parts of the workflows: the input checks (a newline must not slip through),
the hash check of vol-run, and push_ledger.sh (the push of vol-collect).  Real bash and real git."""
import os
import subprocess
import unittest
from pathlib import Path

import yaml

from tests.util import TempDirCase

PY = Path(__file__).resolve().parents[1]
WORKFLOWS = Path(__file__).resolve().parents[4].parent / ".github" / "workflows"
PUSH = PY / "push_ledger.sh"
GIT_ENV = {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.org",
           "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.org"}


def step_script(workflow: str, name: str) -> str:
    doc = yaml.safe_load((WORKFLOWS / workflow).read_text(encoding="utf-8"))
    for job in doc["jobs"].values():
        for step in job["steps"]:
            if step.get("name") == name:
                return step["run"]
    raise KeyError(name)


def bash(script: str, env: dict, cwd: Path | None = None) -> subprocess.CompletedProcess:
    full = {"PATH": os.environ["PATH"], "HOME": os.environ.get("HOME", "/tmp"), **env}
    return subprocess.run(["bash", "-c", script], env=full, cwd=cwd, capture_output=True, text=True)


class TestInputChecks(TempDirCase):
    GOOD_COLLECT = {"IN_FORK": "alice/-K-NOT_THEORY", "IN_RUN": "123", "IN_ASSIGNMENT": "ab" * 16, "IN_WUS": "0,1,2"}
    GOOD_RUN = {"IN_ASSIGNMENT": "ab" * 16, "IN_CAMPAIGN": "N36-pilot", "IN_WUS": "0,1,2",
                "IN_CONTROLLER": "https://c.example.workers.dev"}

    def run_check(self, workflow, env):
        out = self.tmp / "out"
        out.write_text("")
        r = bash(step_script(workflow, "check the inputs"), {**env, "GITHUB_OUTPUT": str(out)})
        return r.returncode, out.read_text()

    def test_good_inputs_pass(self):
        code, out = self.run_check("vol-collect.yml", self.GOOD_COLLECT)
        self.assertEqual(code, 0)
        self.assertIn("wus=0,1,2", out)
        self.assertEqual(self.run_check("vol-run.yml", self.GOOD_RUN)[0], 0)

    def test_a_good_line_followed_by_a_bad_one_is_refused(self):
        # grep -Eq '^...$' on "good\nbad" passes because one line matches
        for workflow, good in (("vol-collect.yml", self.GOOD_COLLECT), ("vol-run.yml", self.GOOD_RUN)):
            for key in good:
                bad = dict(good)
                bad[key] = good[key] + "\nevil; rm -rf /"
                code, out = self.run_check(workflow, bad)
                self.assertNotEqual(code, 0, (workflow, key))
                self.assertEqual(out, "", (workflow, key))
                bad[key] = "evil\n" + good[key]
                self.assertNotEqual(self.run_check(workflow, bad)[0], 0, (workflow, key))

    def test_other_bad_values_are_refused(self):
        for key, value in (("IN_FORK", "../x/y"), ("IN_RUN", "12a"), ("IN_ASSIGNMENT", "AB" * 16), ("IN_WUS", "1,,2")):
            self.assertNotEqual(self.run_check("vol-collect.yml", {**self.GOOD_COLLECT, key: value})[0], 0, key)


class TestRunHashCheck(TempDirCase):
    def test_wrong_binary_hash_fails_the_step(self):
        (self.tmp / "bin").mkdir()
        (self.tmp / "bin" / "check42").write_text("#!/bin/sh\necho hi\n")
        (self.tmp / "bin" / "check42.sha256").write_text("0" * 64 + "\n")
        r = bash(step_script("vol-run.yml", "verify and run the part"),
                 {"ASSIGNMENT": "ab" * 16, "CONTROLLER": "https://c.example", "N": "24", "P": "0", "R": "0"}, cwd=self.tmp)
        self.assertEqual(r.returncode, 1, r.stderr)
        self.assertIn("does not match its hash", r.stderr)
        self.assertFalse((self.tmp / "part" / "part.json").exists())


def git(cwd, *args, check=True):
    return subprocess.run(["git", *args], cwd=cwd, env={**os.environ, **GIT_ENV}, capture_output=True, text=True, check=check)


class TestPushLedger(TempDirCase):
    BRANCH = "vol/ledger"

    def setUp(self):
        super().setUp()
        self.remote = self.tmp / "remote.git"
        git(self.tmp, "init", "-q", "--bare", "-b", self.BRANCH, str(self.remote))
        seed = self.tmp / "seed"
        git(self.tmp, "clone", "-q", str(self.remote), str(seed))
        (seed / "ledger" / "C").mkdir(parents=True)
        (seed / "ledger" / "C" / "results.ndjson").write_text('{"n": 0}\n')
        (seed / "ledger" / "C" / "status.json").write_text("1\n")
        git(seed, "add", "-A")
        git(seed, "commit", "-q", "-m", "seed")
        git(seed, "push", "-q", "origin", f"HEAD:{self.BRANCH}")

    def clone(self, name, shallow=True):
        d = self.tmp / name
        extra = ["--depth", "1"] if shallow else []
        git(self.tmp, "clone", "-q", *extra, f"file://{self.remote}", str(d), "-b", self.BRANCH)
        return d

    def append(self, d, n):
        with open(d / "ledger" / "C" / "results.ndjson", "a") as f:
            f.write(f'{{"n": {n}}}\n')
        (d / "ledger" / "C" / "status.json").write_text(f"stale-{n}\n")

    def push(self, d, extra_env=None, regen=True):
        # the regeneration writes the number of result lines into status.json, like the transition does
        cmd = ["sh", "-c", "wc -l < ledger/C/results.ndjson | tr -d ' ' > ledger/C/status.json"]
        argv = ["bash", str(PUSH), str(d), self.BRANCH, "vol: test", "ledger/C"] + (["--"] + cmd if regen else [])
        env = {**os.environ, **GIT_ENV, "PUSH_PAUSE": "0", **(extra_env or {})}
        return subprocess.run(argv, env=env, capture_output=True, text=True)

    def remote_lines(self):
        d = self.tmp / "check"
        if d.exists():
            git(d, "pull", "-q")
        else:
            git(self.tmp, "clone", "-q", f"file://{self.remote}", str(d), "-b", self.BRANCH)
        rows = (d / "ledger" / "C" / "results.ndjson").read_text().splitlines()
        return rows, (d / "ledger" / "C" / "status.json").read_text().strip()

    def test_plain_push(self):
        a = self.clone("a")
        self.append(a, 1)
        r = self.push(a)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(self.remote_lines()[0], ['{"n": 0}', '{"n": 1}'])

    def test_nothing_to_commit_is_success(self):
        a = self.clone("a")
        r = self.push(a)
        self.assertEqual(r.returncode, 0)
        self.assertIn("nothing to commit", r.stdout)

    def test_two_pushes_at_the_same_time_both_land(self):
        # both clones start from the same tip; the second push is refused, then rebased by union
        a, b, c = self.clone("a"), self.clone("b"), self.clone("c", shallow=False)
        self.append(a, 1)
        self.append(b, 2)
        self.append(c, 3)
        for d in (a, b, c):
            r = self.push(d)
            self.assertEqual(r.returncode, 0, r.stderr)
        rows, status = self.remote_lines()
        self.assertEqual(sorted(rows), sorted(['{"n": 0}', '{"n": 1}', '{"n": 2}', '{"n": 3}']))
        self.assertEqual(status, "4")      # regenerated from the merged ledger, not "stale-N"

    def test_job_fails_when_the_push_never_succeeds(self):
        hook = self.remote / "hooks" / "pre-receive"
        hook.write_text("#!/bin/sh\necho refused >&2\nexit 1\n")
        hook.chmod(0o755)
        a = self.clone("a")
        self.append(a, 1)
        r = self.push(a, {"PUSH_TRIES": "3"})
        self.assertEqual(r.returncode, 1)
        self.assertIn("did not succeed after 3 attempts", r.stderr)
        self.assertEqual(self.remote_lines()[0], ['{"n": 0}'])


if __name__ == "__main__":
    unittest.main()
