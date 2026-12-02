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
