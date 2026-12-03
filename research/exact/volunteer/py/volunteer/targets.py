"""The targets of the search (knot name and bound L), read from L42/Targets.lean.

check42 prints one RESULT line for every target t with N < t.L, in the order of the Lean list
`targets`.  A campaign stores the same list, so that the collector can check those lines.
"""
from __future__ import annotations

import re
from pathlib import Path

TARGET_RE = re.compile(r'⟨"([^"]+)",\s*(\d+),')


def read_targets(path) -> list[dict]:
    """[{"name": str, "L": int}, ...] in the order of `def targets` in Targets.lean."""
    src = Path(path).read_text(encoding="utf-8")
    start = src.index("def targets")
    end = src.index("def rcMain", start)
    targets = [{"name": n, "L": int(l)} for n, l in TARGET_RE.findall(src[start:end])]
    if not targets:
        raise ValueError(f"no targets found in {path}")
    return targets
