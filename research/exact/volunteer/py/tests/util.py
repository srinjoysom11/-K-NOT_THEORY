"""Fixtures shared by the tests: a small campaign, synthetic parts that follow the stderr contract
exactly, sealed submissions and result records."""
from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from dataclasses import replace
from datetime import datetime, timedelta, timezone
from pathlib import Path

from volunteer import crypto
from volunteer.campaign import Campaign, expected_targets, parts_for_n, wu_parts
from volunteer.formats import PartResult, Submission, canon_wu

VOL = Path(__file__).resolve().parents[2]          # research/exact/volunteer
VECTORS = VOL / "spec" / "vectors"

TEST_PRIV = json.loads((VECTORS / "TEST_ONLY_key.priv.jwk").read_text(encoding="utf-8"))
TEST_PUB = json.loads((VECTORS / "TEST_ONLY_key.pub.jwk").read_text(encoding="utf-8"))

ENGINE_HASH = "1" * 64          # the engine hash the campaign expects
WRONG_ENGINE_HASH = "2" * 64
SECRET = "11" * 32             # a 32-byte secret in hex, for ringer and audit tests

NOW = datetime(2026, 12, 2, 12, 0, tzinfo=timezone.utc)
OLD = NOW - timedelta(days=400)  # an account old enough to pass the age rule
YOUNG = NOW - timedelta(days=1)

# Targets with L: for N = 24 the expected targets are 4_1, 5_1 and 8_20 (3_1 has L = 24, so
# 24 < 24 is false and it is not expected).
TEST_TARGETS = [{"name": "4_1", "L": 30}, {"name": "3_1", "L": 24},
                {"name": "5_1", "L": 34}, {"name": "8_20", "L": 44}]


def make_campaign(M: int = 4, wu_size: int = 2, N: int = 24, quorum: int = 2, cid: str = "TEST-N24",
                  **over) -> Campaign:
    c = Campaign(
        id=cid, N=N, P=0, M=M, wu_size=wu_size,
        engine={"sha256_wasm": ENGINE_HASH, "sha256_mjs": "0" * 64, "base_url": "engine/"},
        targets=TEST_TARGETS, quorum=quorum, audit_rate=0.02, audit_parts=2, ringer_rate=0.01,
        min_account_age_days=30, public_key=TEST_PUB, repo="owner/repo", ledger_branch="vol/ledger",
        open=True)
    return replace(c, **over) if over else c


def words_for(R: int, N: int) -> list[str]:
    """Valid words for part R: k = 1 + R % 3 distinct rectangles e^a n^b w^a s^b with 2a + 2b = N.
    Each is closed and self-avoiding."""
    k = 1 + R % 3
    half = N // 2
    return ["e" * a + "n" * (half - a) + "w" * a + "s" * (half - a) for a in range(1, k + 1)]


def make_part(c: Campaign, R: int, nodes: int | None = None) -> PartResult:
    """A part whose stdout and stderr follow the contract of spec section 2.2 exactly.
    nodes changes the count line, and so the canon, without touching the words."""
    words = words_for(R, c.N)
    stdout = "".join(w + "\n" for w in words)
    lines = ["CFG rcMain" if c.P == 0 else "CFG rcPlane"]
    for t in expected_targets(c):
        lines.append(f"RESULT n={c.N} r={R} m={c.M} target={t} ok=true")
    n = 1000 + R if nodes is None else nodes
    lines.append(f"N={c.N} part={R}/{c.M} nodes={n} words={len(words)} gwCalls=0 gwDead=0 gwStates=0")
    return PartResult(c.N, R, c.P, 0, stdout, "\n".join(lines) + "\n")


def make_submission(c: Campaign, wu: int, account: str = "alice", parts: list[PartResult] | None = None,
                    **over) -> Submission:
    if parts is None:
        parts = [make_part(c, R) for R in wu_parts(c, wu)]
    s = Submission(v=1, campaign=c.id, wu=wu, account=account, client="wasm-1",
                   engine_sha256=c.engine["sha256_wasm"], started="2026-12-02T10:00:00Z",
                   finished="2026-12-02T10:05:00Z", parts=parts)
    return replace(s, **over) if over else s


def seal_text(c: Campaign, sub: Submission, campaign_for_seal: str | None = None) -> str:
    """The envelope text, sealed to the campaign public key."""
    env = crypto.seal(c.public_key, campaign_for_seal or c.id, sub.to_json())
    return json.dumps(env)


def make_result(c: Campaign, account: str, wu: int, parts: list[PartResult] | None = None,
                ct: str | None = None) -> dict:
    """A result record in the shape of section 2.3, built without going through intake."""
    if parts is None:
        parts = [make_part(c, R) for R in wu_parts(c, wu)]
    parts = sorted(parts, key=lambda p: p.R)
    return {"wu": wu, "account": account, "client": "wasm-1", "issue": 1,
            "ct_sha256": ct or f"ct-{account}-{wu}-{id(parts)}", "canon_wu": canon_wu(parts),
            "canon_parts": [p.canon() for p in parts], "engine_sha256": c.engine["sha256_wasm"],
            "ok_false": [], "received": "2026-12-02T12:00:00Z"}


class TempDirCase(unittest.TestCase):
    """A test case with a fresh temporary directory at self.tmp, removed afterwards."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="vol-test-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
