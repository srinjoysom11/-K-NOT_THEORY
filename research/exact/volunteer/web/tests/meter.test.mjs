import { test } from 'node:test';
import assert from 'node:assert/strict';
import { Meter } from '../js/meter.js';
import { candidates, recommend, memoryCap } from '../js/selftest.js';

test('candidates: 1 is measured separately; the rest are distinct and within the cores', () => {
  assert.deepEqual(candidates(1), []);
  assert.deepEqual(candidates(2), [2]);
  assert.deepEqual(candidates(4), [2, 3, 4]);
  assert.deepEqual(candidates(8), [2, 4, 7, 8]);
});

test('recommend: smallest k within 90% of the best rate, capped by memory', () => {
  // 4 cores with 2 hyper-threads each: 4 threads give almost everything.
  const rates = { 1: 1, 2: 1.95, 4: 3.7, 7: 3.9, 8: 4.0 };
  assert.equal(recommend(rates), 4);
  assert.equal(recommend(rates, 2), 2);
  assert.equal(recommend({ 1: 1 }), 1);
  assert.equal(recommend({}), 1);
  // more threads slower than fewer (throttled device): pick the fast one
  assert.equal(recommend({ 1: 1, 2: 1.9, 4: 1.5 }), 2);
});

test('memoryCap: half the reported memory over the part size', () => {
  assert.equal(memoryCap(undefined, 100), Infinity);
  assert.equal(memoryCap(8, null), Infinity);
  assert.equal(memoryCap(8, 512), 8);
  assert.equal(memoryCap(1, 4096), 1);
});

test('meter: thread time, parts, speed against the baseline', () => {
  const m = new Meter();
  m.resetBaseline(0);
  m.start(0, 5, 1000);
  m.start(1, 6, 1000);
  assert.equal(m.threadSeconds(3000), 4);
  for (let t = 2000; t <= 32000; t += 2000) m.probe(3, t);   // baseline 3 ms after 30 s
  assert.equal(m.baseline, 3);
  for (let i = 0; i < 5; i++) m.probe(6, 40000 + i);         // twice as slow
  assert.equal(m.speed, 0.5);
  m.tick(41000);
  assert.deepEqual(m.series.at(-1), { t: 41000, busy: 2, eff: 1 });
  m.done(0, 5, 0, 61000);
  m.gone(1, 61000);
  assert.equal(m.parts, 1);
  assert.equal(m.threadSeconds(99999), 120);
  assert.equal(m.busy.size, 0);
  assert.equal(m.tick(91000), 50);    // a 50 s gap: the computer slept
});
