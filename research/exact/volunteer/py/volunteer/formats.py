"""Data formats shared by every part of the volunteer system (contract code: do not change the
definitions without changing web/js/formats.js and spec/vectors/ in the same commit).

A *part* is one run `check42 N R [P]`.  Its result is the exact text the program prints:
stdout = the returned words, one per line; stderr = the CFG line, the RESULT lines and the
final count line.  Both texts are stored with every line terminated by "\n".
"""
from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field

LETTERS = "ewnsud"
STEP = {"e": (1, 0, 0), "w": (-1, 0, 0), "n": (0, 1, 0), "s": (0, -1, 0), "u": (0, 0, 1), "d": (0, 0, -1)}

RE_CFG = re.compile(r"^CFG (rcMain|rcPlane)$")
RE_RESULT = re.compile(r"^RESULT n=(\d+) r=(\d+) m=(\d+) target=(\S+) ok=(true|false)$")
RE_COUNT = re.compile(
    r"^N=(\d+) part=(\d+)/(\d+) nodes=(\d+) words=(\d+) gwCalls=(\d+) gwDead=(\d+) gwStates=(\d+)$")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def lines_text(lines: list[str]) -> str:
    """The canonical text of a list of output lines: every line followed by a newline."""
    return "".join(s + "\n" for s in lines)


@dataclass
class PartResult:
    N: int
    R: int
    P: int          # 0 = rcMain, 1 = rcPlane
    exit: int
    stdout: str     # canonical text (see lines_text)
    stderr: str

    def canon(self) -> str:
        """Canonical hash of a part.  Two results agree iff their canonical hashes are equal."""
        head = f"{self.N} {self.R} {self.P} {self.exit}\n".encode()
        body = sha256_hex(self.stdout.encode()).encode() + b"\n" + self.stderr.encode()
        return sha256_hex(head + body)

    def to_json(self) -> dict:
        return {"N": self.N, "R": self.R, "P": self.P, "exit": self.exit,
                "stdout": self.stdout, "stderr": self.stderr}

    @staticmethod
    def from_json(d: dict) -> "PartResult":
        return PartResult(int(d["N"]), int(d["R"]), int(d["P"]), int(d["exit"]),
                          str(d["stdout"]), str(d["stderr"]))


def canon_wu(parts: list[PartResult]) -> str:
    """Canonical hash of a work unit: the part hashes in increasing R, one per line."""
    return sha256_hex("".join(p.canon() + "\n" for p in sorted(parts, key=lambda p: p.R)).encode())


@dataclass
class Submission:
    v: int
    campaign: str
    wu: int
    account: str
    client: str            # e.g. "wasm-1" or "native-1"
    engine_sha256: str
    started: str           # ISO 8601 UTC
    finished: str
    parts: list[PartResult] = field(default_factory=list)

    def to_json(self) -> dict:
        return {"v": self.v, "campaign": self.campaign, "wu": self.wu, "account": self.account,
                "client": self.client, "engine_sha256": self.engine_sha256,
                "started": self.started, "finished": self.finished,
                "parts": [p.to_json() for p in self.parts]}

    @staticmethod
    def from_json(d: dict) -> "Submission":
        return Submission(int(d["v"]), str(d["campaign"]), int(d["wu"]), str(d["account"]),
                          str(d["client"]), str(d["engine_sha256"]), str(d["started"]),
                          str(d["finished"]), [PartResult.from_json(p) for p in d["parts"]])
