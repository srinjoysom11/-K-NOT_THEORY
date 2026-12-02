// Several threads on one part (see research/exact/lean44/L42/Split.lean).  No DOM code.
//
// A part is run in three steps instead of one call `check42 N R`:
//   1. `check42 enum N R P D` lists the subtrees of the part at depth D (a small walk of the top of
//      the search tree, about 1 to 2 percent of the part's work).
//   2. The subtrees are dealt into chunks, and each chunk is one call `check42 sub N R P D K1 K2 ...`.
//      Chunks of one part run on different threads at the same time.
//   3. mergePart joins the outputs into exactly what `check42 N R` prints (same bytes), so the rest
//      of the page, the result files and the audits do not change.
//
// Why the chunks are dealt round-robin (subtree 0 to chunk 0, 1 to chunk 1, ...): neighbouring
// subtrees often have similar sizes, because they share most of their path.  Dealing them in turn
// spreads the large ones over all chunks; cutting the list into consecutive pieces would put a run
// of large subtrees into one chunk, and the part would wait for it.

/** The depth of the cut for length N: deep enough to give a few thousand subtrees for N = 36, one
 *  more for each 2 letters beyond.  It must be at least the split depth of the search (at most 12)
 *  and at most N - 2.  Lengths below 20 are not split (null): a whole part takes milliseconds. */
export function cutDepth(N) {
  return N < 20 ? null : Math.min(N - 2, Math.max(13, N / 2 - 5));
}

const PAIR = /(\w+)=(\S+)/g;
function fields(line) {
  const f = {};
  for (const m of line.matchAll(PAIR)) f[m[1]] = m[2];
  return f;
}
const toInt = (s, what) => {
  if (!/^\d+$/.test(s || '')) throw new Error(`split: bad ${what} "${s}"`);
  return BigInt(s);
};

/** Parse the output of `check42 enum`.  Returns {cfg, keys, M, counters, targets}. */
export function parseEnum(stdout, stderr) {
  const err = stderr.split('\n');
  const cfg = (err.find(l => l.startsWith('CFG ')) || '').slice(4);
  const line = err.find(l => l.startsWith('ENUM '));
  if (!cfg || !line) throw new Error('split: enum output is incomplete');
  const f = fields(line);
  const keys = stdout.split('\n').filter(Boolean);
  for (const k of keys) toInt(k, 'key');
  if (String(keys.length) !== f.subs) throw new Error('split: enum key count does not match');
  const M = Number((f.part || '').split('/')[1]);
  return {
    cfg, keys, M,
    counters: { nodes: toInt(f.nodes, 'nodes'), gwCalls: toInt(f.gwCalls, 'gwCalls'),
      gwDead: toInt(f.gwDead, 'gwDead'), gwStates: toInt(f.gwStates, 'gwStates') },
    targets: f.targets ? f.targets.split(',') : [],
  };
}

/** Deal the keys into n chunks round-robin (empty chunks are dropped).  Each chunk is a list of keys. */
export function dealChunks(keys, n) {
  const chunks = Array.from({ length: Math.max(1, Math.min(n, keys.length)) }, () => []);
  keys.forEach((k, i) => chunks[i % chunks.length].push(k));
  return keys.length ? chunks : [];
}

/** Parse the output of one `check42 sub` call: a Map key -> {words, counters, ok: Map target -> bool}. */
export function parseSub(stdout, stderr) {
  const res = new Map();
  let cur = null;
  for (const l of stdout.split('\n')) {
    if (!l) continue;
    if (l.startsWith('= ')) {
      const k = l.slice(2);
      if (res.has(k)) throw new Error(`split: subtree ${k} printed twice`);
      cur = { words: [], counters: null, ok: null };
      res.set(k, cur);
    } else {
      if (!cur || !/^[ewnsud]+$/.test(l)) throw new Error('split: bad word line in sub output');
      cur.words.push(l);
    }
  }
  for (const l of stderr.split('\n')) {
    if (!l.startsWith('SUB ')) continue;
    const f = fields(l);
    const r = res.get(f.key);
    if (!r || r.counters) throw new Error(`split: unexpected SUB line for ${f.key}`);
    if (String(r.words.length) !== f.words) throw new Error(`split: word count of ${f.key} does not match`);
    r.counters = { nodes: toInt(f.nodes, 'nodes'), gwCalls: toInt(f.gwCalls, 'gwCalls'),
      gwDead: toInt(f.gwDead, 'gwDead'), gwStates: toInt(f.gwStates, 'gwStates') };
    r.ok = new Map((f.ok ? f.ok.split(',') : []).map(s => {
      const i = s.lastIndexOf(':');
      return [s.slice(0, i), s.slice(i + 1) === 'true'];
    }));
  }
  for (const [k, r] of res) if (!r.counters) throw new Error(`split: no SUB line for ${k}`);
  return res;
}

/**
 * Rebuild the part {N,R,P,exit,stdout,stderr} that `check42 N R [P]` prints, from the enum output
 * and the outputs of the sub calls (in any order).  Throws if a subtree is missing, repeated, or a
 * call failed.
 */
export function mergePart(N, R, P, en, subs) {
  const all = new Map();
  for (const s of subs) {
    if (s.exit !== 0) throw new Error(`split: a chunk of part ${R} failed (exit ${s.exit})`);
    for (const [k, v] of parseSub(s.stdout, s.stderr)) {
      if (all.has(k)) throw new Error(`split: subtree ${k} ran twice`);
      all.set(k, v);
    }
  }
  if (all.size !== en.keys.length) throw new Error(`split: part ${R} has ${en.keys.length} subtrees, got ${all.size}`);
  const c = { ...en.counters };
  const ok = new Map(en.targets.map(t => [t, true]));
  const words = [];
  for (const k of en.keys) {
    const s = all.get(k);
    if (!s) throw new Error(`split: subtree ${k} of part ${R} is missing`);
    for (const x of ['nodes', 'gwCalls', 'gwDead', 'gwStates']) c[x] += s.counters[x];
    for (const t of en.targets) {
      if (!s.ok.has(t)) throw new Error(`split: subtree ${k} has no result for ${t}`);
      if (!s.ok.get(t)) ok.set(t, false);
    }
    words.push(...s.words);
  }
  const err = [`CFG ${en.cfg}`];
  for (const t of en.targets) err.push(`RESULT n=${N} r=${R} m=${en.M} target=${t} ok=${ok.get(t)}`);
  err.push(`N=${N} part=${R}/${en.M} nodes=${c.nodes} words=${words.length} gwCalls=${c.gwCalls} gwDead=${c.gwDead} gwStates=${c.gwStates}`);
  const text = a => a.map(s => s + '\n').join('');
  return { N, R, P, exit: 0, stdout: text(words), stderr: text(err) };
}
