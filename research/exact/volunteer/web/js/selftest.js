// The device check that runs before a volunteer starts.  No DOM code: progress goes to onStep.
//
// Steps (each reported as onStep(id, state, text), state = 'run' | 'ok' | 'warn' | 'fail'):
//   campaign  the campaign file was read from GitHub
//   storage   this browser can save checkpoints (IndexedDB write and read back)
//   seal      this browser can encrypt a result (Web Crypto, CompressionStream)
//   engine    the engine downloads and its SHA-256 equals the campaign's
//   answer    the engine computes a known part and gets the reference answer
//   speed     the same part on 1, 2, ... workers at once: how much faster do more threads make it?
//
// Why the speed step: a "thread" is one copy of the engine.  Each copy keeps one CPU core busy.
// navigator.hardwareConcurrency says how many logical cores the browser reports, but logical cores
// (hyper-threads) and power limits often give less than that.  So we measure: k copies at once
// should finish k times as much work in the same time.  Where adding copies stops helping, more
// threads only make the device hotter.  The recommendation is the smallest k that gets 90% of the
// best measured throughput, limited by memory where the browser reports it.

import { canonPart } from './formats.js';
import { Pool } from './pool.js';
import { seal } from './seal.js';

/** Thread counts to try: 1 (done by the answer step), then 2, half, all-but-one, all (distinct). */
export function candidates(cores) {
  const c = Math.max(1, cores | 0);
  const out = new Set([2, Math.ceil(c / 2), c - 1, c].filter(k => k >= 2 && k <= c));
  return [...out].sort((a, b) => a - b);
}

/**
 * rates: {k: parts per second with k threads}.  Returns the smallest k whose rate is at least 90% of
 * the best rate, then at most memCap.
 */
export function recommend(rates, memCap = Infinity) {
  const ks = Object.keys(rates).map(Number).sort((a, b) => a - b);
  if (!ks.length) return 1;
  const best = Math.max(...ks.map(k => rates[k]));
  const k = ks.find(k => rates[k] >= 0.9 * best) ?? 1;
  return Math.max(1, Math.min(k, memCap));
}

/**
 * Threads that fit in memory: half of navigator.deviceMemory (GB; reported by Chromium browsers only,
 * and never above 8) divided by the memory one part needs.  Infinity when unknown.
 */
export function memoryCap(deviceMemoryGb, partMb) {
  if (!deviceMemoryGb || !partMb) return Infinity;
  return Math.max(1, Math.floor((deviceMemoryGb * 1024 * 0.5) / partMb));
}

/** Run k copies of the test part at once; returns {secs, ok} (ok: every answer was right). */
async function runBatch(initMsg, ref, k) {
  const starts = [];
  const pool = new Pool(k, initMsg, (type, d) => { if (type === 'start') starts.push(d.t); });
  try {
    await pool.ready();
    const parts = await Promise.all(Array.from({ length: k }, () => pool.runPart(ref.N, ref.R, ref.P)));
    const end = Date.now();
    const t0 = starts.length ? Math.min(...starts) : end;
    const hashes = await Promise.all(parts.map(p => canonPart(p)));
    return { secs: Math.max(0.001, (end - t0) / 1000), ok: hashes.every(h => h === ref.canon) };
  } finally {
    pool.stop();
  }
}

/**
 * Run the check.  ctx = {campaign, engineBase, mock, store, cores, deviceMemory, partMb, onStep}.
 * ref (the known part and its canonical hash) is read from engineBase + 'selftest.json'.
 * Returns {ok, rates, rec, memCap, cores, secs1} and never throws.
 */
export async function runSelfTest(ctx) {
  const { campaign: c, engineBase, mock, store, cores, deviceMemory, partMb } = ctx;
  const step = (id, state, text) => ctx.onStep(id, state, text);
  const fail = (id, text) => { step(id, 'fail', text); return { ok: false }; };

  if (!c) return fail('campaign', 'The campaign file could not be read from GitHub. Check your connection.');
  step('campaign', 'ok', `Campaign ${c.id} read from GitHub (search length N = ${c.N}).`);

  step('storage', 'run', 'Saving a test checkpoint...');
  try {
    const v = `t${Date.now()}`;
    await store.setMeta('selftest-probe', v);
    if ((await store.getMeta('selftest-probe')) !== v) throw new Error('read back a different value');
    step('storage', 'ok', 'This browser can save checkpoints, so finished parts survive a closed tab.');
  } catch (e) {
    return fail('storage', `This browser cannot save checkpoints (${e.message}). A private window often blocks it.`);
  }

  step('seal', 'run', 'Encrypting a test result...');
  try {
    const env = await seal(c.public_key, c.id, { test: true });
    if (!env.ct || !env.epk) throw new Error('empty envelope');
    step('seal', 'ok', 'This browser can encrypt results for the campaign.');
  } catch (e) {
    return fail('seal', `This browser cannot encrypt results (${e.message}). Please update the browser.`);
  }

  let ref = mock ? { N: 24, R: 0, P: 0, canon: '' } : null;   // the mock engine has no reference answer
  if (!ref) try {
    const r = await fetch(engineBase + 'selftest.json', { cache: 'no-cache' });
    if (!r.ok) throw new Error(`HTTP ${r.status}`);
    ref = await r.json();
  } catch (e) {
    return fail('engine', `The test description could not be read (${e.message}).`);
  }
  const initMsg = { base: engineBase, sha256Wasm: c.engine.sha256_wasm, mock, targets: c.targets, M: c.M };

  step('engine', 'run', 'Downloading the engine (2 MB) and checking its fingerprint...');
  step('answer', 'run', `Running a small known search (length ${ref.N}, part ${ref.R})...`);
  let one;
  try {
    one = await runBatch(initMsg, ref, 1);
  } catch (e) {
    const m = String(e.message || e);
    if (/hash/.test(m)) return fail('engine', 'The downloaded engine is not the published one. Reload the page.');
    step('engine', 'fail', `The engine could not start: ${m}`);
    return fail('answer', 'Not run.');
  }
  step('engine', 'ok', 'Engine downloaded; its SHA-256 fingerprint matches the campaign.');
  if (!one.ok && !mock) {
    return fail('answer', 'Your device computed a different answer from the reference machine. Please do not run '
      + 'this campaign on this device, and tell us your browser and device in a GitHub issue.');
  }
  step('answer', 'ok', `Correct answer in ${one.secs.toFixed(1)} s: your device computes exactly what the reference machine computes.`);

  const rates = { 1: 1 / one.secs };
  const ks = candidates(cores);
  for (const k of ks) {
    step('speed', 'run', `Speed test: ${k} threads at once...`);
    try {
      const b = await runBatch(initMsg, ref, k);
      if (!b.ok && !mock) return fail('speed', `With ${k} threads at once an answer was wrong. Please report this.`);
      rates[k] = k / b.secs;
    } catch (e) {
      step('speed', 'warn', `${k} threads at once failed (${e.message}); larger numbers were not tried.`);
      break;
    }
  }
  const memCap = memoryCap(deviceMemory, partMb);
  const rec = recommend(rates, memCap);
  const gain = rates[rec] / rates[1];
  step('speed', 'ok', `Recommended: ${rec} thread${rec > 1 ? 's' : ''} (${gain.toFixed(1)}x the speed of one thread).`);
  return { ok: true, rates, rec, memCap, cores, secs1: one.secs };
}
