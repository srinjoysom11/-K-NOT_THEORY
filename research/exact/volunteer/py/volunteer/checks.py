"""Pure checks of words, parts and submissions.  Each check returns a list of error strings
(empty when the input is fine).  Nothing here reads files or the network.

A word is one line of stdout: a closed lattice walk of length N that never revisits a vertex.
Letters: e, w (x+1, x-1), n, s (y+1, y-1), u, d (z+1, z-1).
"""
from __future__ import annotations

from volunteer.campaign import Campaign, expected_targets, n_wus, wu_parts
from volunteer.formats import LETTERS, RE_CFG, RE_COUNT, RE_RESULT, STEP, PartResult, Submission

MAX_ERRORS = 50
MAX_STDOUT_BYTES = 32 * 1024 * 1024


def check_word(word: str, N: int) -> list[str]:
    """Check one word of length N.

    1. The length must be N.  2. Every letter must be one of "ewnsud".
    3. The walk must be closed: the sum of the steps is (0, 0, 0).
    4. The walk must be self-avoiding: the N vertices before the walk returns to the start
       (positions p_0 .. p_{N-1}, with p_0 the origin) must be pairwise distinct.
       For example "enws" * 6 is closed, but p_4 = p_0 revisits the origin.
    """
    if len(word) != N:
        return [f"word has length {len(word)}, expected {N}"]
    bad = sorted({ch for ch in word if ch not in LETTERS})
    if bad:
        return [f"word has letters {bad} outside {LETTERS!r}"]
    errors: list[str] = []
    x = y = z = 0
    visited = [(0, 0, 0)]
    for ch in word:
        dx, dy, dz = STEP[ch]
        x, y, z = x + dx, y + dy, z + dz
        visited.append((x, y, z))
    if (x, y, z) != (0, 0, 0):
        errors.append("word is not closed")
    if len(set(visited[:N])) != N:
        errors.append("word is self-intersecting")
    return errors


def check_part(p: PartResult, c: Campaign, R_expected: int) -> tuple[list[str], list[tuple[int, str]]]:
    """Check one part against the campaign.  Returns (errors, ok_false).

    Rules, in this order (collection stops after MAX_ERRORS errors):
      * p.N == c.N, p.P == c.P, p.R == R_expected, p.exit == 0;
      * stderr ends with a newline, and its lines are: the CFG line, then the RESULT lines, then the
        count line;
      * the CFG line is "CFG rcMain" when P == 0, and "CFG rcPlane" when P == 1;
      * every RESULT line has n = N, r = R, m = M; its targets, in order, equal expected_targets(c);
      * a RESULT line with ok=false is not an error: it is returned in ok_false as (R, target);
      * the count line has N = N, part = R / M, and words = the number of stdout lines;
      * stdout is empty or ends with a newline, and every line passes check_word.
    """
    errors: list[str] = []
    ok_false: list[tuple[int, str]] = []

    def err(msg: str) -> None:
        if len(errors) < MAX_ERRORS:
            errors.append(msg)

    if p.N != c.N:
        err(f"part N={p.N}, campaign N={c.N}")
    if p.P != c.P:
        err(f"part P={p.P}, campaign P={c.P}")
    if p.R != R_expected:
        err(f"part R={p.R}, expected {R_expected}")
    if p.exit != 0:
        err(f"exit status {p.exit}")
    if not p.stderr.endswith("\n"):
        err("stderr does not end with a newline")
        return errors, ok_false
    lines = p.stderr[:-1].split("\n")
    if len(lines) < 2:
        err("stderr has fewer than two lines")
        return errors, ok_false

    want_cfg = "rcMain" if c.P == 0 else "rcPlane"
    m = RE_CFG.match(lines[0])
    if not m or m.group(1) != want_cfg:
        err(f"first stderr line must be 'CFG {want_cfg}', got {lines[0]!r}")

    targets: list[str] = []
    for i, line in enumerate(lines[1:-1], start=2):
        r = RE_RESULT.match(line)
        if not r:
            err(f"stderr line {i} is not a RESULT line: {line!r}")
            continue
        n_s, r_s, m_s, target, ok = r.groups()
        if int(n_s) != c.N:
            err(f"RESULT line {i}: n={n_s}, expected {c.N}")
        if int(r_s) != R_expected:
            err(f"RESULT line {i}: r={r_s}, expected {R_expected}")
        if int(m_s) != c.M:
            err(f"RESULT line {i}: m={m_s}, expected {c.M}")
        targets.append(target)
        if ok == "false":
            ok_false.append((R_expected, target))
    want = expected_targets(c)
    if targets != want:
        err(f"targets {targets} differ from expected {want}")

    stdout_lines: list[str] = []
    if p.stdout:
        if not p.stdout.endswith("\n"):
            err("stdout does not end with a newline")
        stdout_lines = p.stdout[:-1].split("\n") if p.stdout.endswith("\n") else p.stdout.split("\n")
    for k, word in enumerate(stdout_lines, start=1):
        for e in check_word(word, c.N):
            err(f"stdout word {k}: {e}")

    cm = RE_COUNT.match(lines[-1])
    if not cm:
        err(f"last stderr line is not the count line: {lines[-1]!r}")
    else:
        n_s, part_s, total_s, _nodes, words_s, _gc, _gd, _gs = cm.groups()
        if int(n_s) != c.N:
            err(f"count line: N={n_s}, expected {c.N}")
        if int(part_s) != R_expected or int(total_s) != c.M:
            err(f"count line: part={part_s}/{total_s}, expected {R_expected}/{c.M}")
        if int(words_s) != len(stdout_lines):
            err(f"count line says words={words_s}, stdout has {len(stdout_lines)} lines")
    return errors, ok_false


def check_submission(s: Submission, c: Campaign, author: str) -> tuple[list[str], list[tuple[int, str]]]:
    """Check a whole submission.  Returns (errors, ok_false over all parts).

    * s.v == 1; s.campaign == c.id; s.account equals author (case-insensitive);
    * s.client == "wasm-1" and s.engine_sha256 is c.engine["sha256_wasm"] or one of
      c.engine["earlier_sha256_wasm"] (engines replaced during the campaign; each one was checked to
      print the same bytes as native check42, so their results are equally valid);
    * 0 <= s.wu < n_wus(c), and the part numbers of s, in order, equal wu_parts(c, s.wu);
    * every part passes check_part, with R_expected taken from wu_parts;
    * the total stdout size is at most MAX_STDOUT_BYTES (32 MiB).
    """
    errors: list[str] = []
    ok_false: list[tuple[int, str]] = []

    def err(msg: str) -> None:
        if len(errors) < MAX_ERRORS:
            errors.append(msg)

    if s.v != 1:
        err(f"submission version {s.v}, expected 1")
    if s.campaign != c.id:
        err(f"submission campaign {s.campaign!r}, expected {c.id!r}")
    if s.account.lower() != author.lower():
        err(f"submission account {s.account!r} is not the author {author!r}")
    if s.client != "wasm-1":
        err(f"client {s.client!r}, expected 'wasm-1'")
    if s.engine_sha256 not in [c.engine.get("sha256_wasm"), *c.engine.get("earlier_sha256_wasm", [])]:
        err("engine hash does not match the campaign")
    if not (0 <= s.wu < n_wus(c)):
        err(f"work unit {s.wu} out of range")
        return errors, ok_false
    expected = wu_parts(c, s.wu)
    got = [p.R for p in s.parts]
    if got != expected:
        err(f"parts {got} do not match work unit {s.wu} parts {expected}")
        return errors, ok_false
    total = sum(len(p.stdout.encode("utf-8")) for p in s.parts)
    if total > MAX_STDOUT_BYTES:
        err(f"stdout is {total} bytes, the limit is {MAX_STDOUT_BYTES}")
    for p, R in zip(s.parts, expected):
        e, okf = check_part(p, c, R)
        for msg in e:
            err(f"part {R}: {msg}")
        ok_false.extend(okf)
    return errors, ok_false
