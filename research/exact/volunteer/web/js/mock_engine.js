// Deterministic stand-in for check42 (spec 4.5).  Its output passes checks.py (check_part).

/**
 * Build a mock part for check42 N R P.  targets = [{name, L}] from the campaign, M = parts per N.
 * stdout: k = R % 3 distinct rectangle words of length N (a + b = N/2, a = 1 + j for word j).
 * stderr: CFG line, one RESULT line per target with N < L, then the count line.
 */
export function mockRun(N, R, P, targets, M) {
  const k = R % 3;
  const words = [];
  for (let j = 0; j < k; j++) {
    const a = 1 + j;
    const b = N / 2 - a;
    words.push('e'.repeat(a) + 'n'.repeat(b) + 'w'.repeat(a) + 's'.repeat(b));
  }
  const stdout = words.map(w => w + '\n').join('');
  const err = [`CFG ${P ? 'rcPlane' : 'rcMain'}`];
  for (const t of targets) {
    if (N < t.L) err.push(`RESULT n=${N} r=${R} m=${M} target=${t.name} ok=true`);
  }
  err.push(`N=${N} part=${R}/${M} nodes=${1000 + R} words=${words.length} gwCalls=0 gwDead=0 gwStates=0`);
  const stderr = err.map(s => s + '\n').join('');
  return { N, R, P, exit: 0, stdout, stderr };
}

/**
 * The mock of `check42 enum N R P D` and `check42 sub N R P D K...` (see split.js).  Part R has
 * 5 + R % 4 subtrees with keys "1", "2", ...; word j of mockRun lies in subtree j + 1, every subtree
 * has one node, and the enum has the rest, so mergePart gives exactly mockRun(N, R, P, targets, M).
 */
export function mockRunArgs(args, targets, M) {
  const [mode, ...rest] = args;
  const [N, R, P, D] = rest.slice(0, 4).map(Number);
  const whole = mockRun(N, R, P, targets, M);
  const words = whole.stdout.split('\n').filter(Boolean);
  const names = targets.filter(t => N < t.L).map(t => t.name);
  const cfg = `CFG ${P ? 'rcPlane' : 'rcMain'}`;
  const K = 5 + (R % 4);
  const text = a => a.map(x => x + '\n').join('');
  if (mode === 'enum') {
    const keys = Array.from({ length: K }, (_, i) => String(i + 1));
    return { exit: 0, stdout: text(keys), stderr: text([cfg,
      `ENUM n=${N} part=${R}/${M} d=${D} nodes=${1000 + R - K} gwCalls=0 gwDead=0 gwStates=0 subs=${K} targets=${names.join(',')}`]) };
  }
  if (mode === 'sub') {
    const out = [];
    const err = [cfg];
    for (const k of rest.slice(4)) {
      const i = Number(k);
      if (!(i >= 1 && i <= K)) return { exit: 1, stdout: text(out), stderr: text([...err, `sub: part ${R} has no subtree with key ${k} at depth ${D}`]) };
      const ws = i <= words.length ? [words[i - 1]] : [];
      out.push(`= ${k}`, ...ws);
      err.push(`SUB key=${k} nodes=1 words=${ws.length} gwCalls=0 gwDead=0 gwStates=0 ok=${names.map(n => n + ':true').join(',')}`);
    }
    return { exit: 0, stdout: text(out), stderr: text(err) };
  }
  const r = mockRun(Number(args[0]), Number(args[1]), args[2] ? 1 : 0, targets, M);
  return { exit: r.exit, stdout: r.stdout, stderr: r.stderr };
}
