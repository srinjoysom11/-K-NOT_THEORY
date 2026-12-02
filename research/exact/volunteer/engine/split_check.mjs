// Check that a part run in pieces (web/js/split.js: enum, chunks, merge) gives exactly the output of
// one run of the whole part, with native check42.
//   node engine/split_check.mjs N R0 R1 [JOBS] [CHUNKS]     parts R0 .. R1-1 of length N
// Prints one line per part and finally "SPLIT IDENTICAL k/k"; exit status 0 only if all are identical.
// The chunks are run in a shuffled order, to check that the merge does not depend on it.
import { execFile } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
import { cutDepth, parseEnum, dealChunks, mergePart } from '../web/js/split.js';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const NATIVE = path.join(HERE, '../../lean44/ci/.lake/build/bin/check42');
const [N, R0, R1] = process.argv.slice(2, 5).map(Number);
const JOBS = Number(process.argv[5] || 4);
const CHUNKS = Number(process.argv[6] || 7);
const D = cutDepth(N);

const run = args => new Promise(res => execFile(NATIVE, args.map(String), { maxBuffer: 1 << 28 },
  (e, stdout, stderr) => res({ exit: e ? (e.code ?? 1) : 0, stdout, stderr })));

// a small fixed-seed generator, so that a failure can be repeated
let seed = 12345;
const rnd = () => ((seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648);

async function checkPart(R) {
  const whole = await run([N, R]);
  const e = await run(['enum', N, R, 0, D]);
  if (e.exit !== 0) return `R=${R} enum failed: ${e.stderr}`;
  const en = parseEnum(e.stdout, e.stderr);
  const chunks = dealChunks(en.keys, CHUNKS).sort(() => rnd() - 0.5);
  const subs = [];
  for (const ch of chunks) subs.push(await run(['sub', N, R, 0, D, ...ch]));
  const m = mergePart(N, R, undefined, en, subs);
  const same = m.stdout === whole.stdout && m.stderr === whole.stderr && whole.exit === 0;
  return `R=${R} ${same ? 'same' : 'DIFF'} subtrees=${en.keys.length} chunks=${chunks.length} enumNodes=${en.counters.nodes}`;
}

const parts = [];
for (let r = R0; r < R1; r++) parts.push(r);
let ok = 0;
const lines = [];
await Promise.all(Array.from({ length: JOBS }, async () => {
  while (parts.length) {
    const R = parts.shift();
    let line;
    try { line = await checkPart(R); } catch (err) { line = `R=${R} ERROR ${err.message}`; }
    if (/ same /.test(line)) ok++;
    lines.push(line);
    console.log(`N=${N} ${line}`);
  }
}));
console.log(`SPLIT IDENTICAL ${ok}/${R1 - R0}`);
process.exit(ok === R1 - R0 ? 0 : 1);
