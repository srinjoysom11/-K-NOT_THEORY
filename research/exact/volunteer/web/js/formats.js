// Data formats shared by every part of the volunteer system (contract code: keep identical in
// meaning to py/volunteer/formats.py; spec/vectors/ checks both).
// Works in browsers, Web Workers and Node 22 (globalThis.crypto.subtle).

const enc = new TextEncoder();

export async function sha256Hex(bytesOrString) {
  const data = typeof bytesOrString === 'string' ? enc.encode(bytesOrString) : bytesOrString;
  const h = new Uint8Array(await crypto.subtle.digest('SHA-256', data));
  return Array.from(h, b => b.toString(16).padStart(2, '0')).join('');
}

/** Canonical text of output lines: every line followed by "\n". */
export function linesText(lines) {
  return lines.map(s => s + '\n').join('');
}

/** Canonical hash of a part {N,R,P,exit,stdout,stderr}. */
export async function canonPart(p) {
  const head = `${p.N} ${p.R} ${p.P} ${p.exit}\n`;
  const body = (await sha256Hex(p.stdout)) + '\n' + p.stderr;
  return sha256Hex(head + body);
}

/** Canonical hash of a work unit: part hashes in increasing R, one per line. */
export async function canonWu(parts) {
  const sorted = [...parts].sort((a, b) => a.R - b.R);
  const hs = [];
  for (const p of sorted) hs.push(await canonPart(p));
  return sha256Hex(hs.map(h => h + '\n').join(''));
}

/** Build the submission object (field order as in formats.py). */
export function buildSubmission({ campaign, wu, account, client, engineSha256, started, finished, parts }) {
  return {
    v: 1, campaign, wu, account, client, engine_sha256: engineSha256, started, finished,
    parts: [...parts].sort((a, b) => a.R - b.R)
      .map(p => ({ N: p.N, R: p.R, P: p.P, exit: p.exit, stdout: p.stdout, stderr: p.stderr })),
  };
}
