// chooseWu (spec 4.3): probabilities with a seeded rand, own-WU exclusion, empty lists, bounds.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { chooseWu } from '../js/chooser.js';

// Small deterministic generator in [0, 1).
function seeded(seed) {
  let s = seed >>> 0;
  return () => {
    s = (Math.imul(s, 1664525) + 1013904223) >>> 0;
    return s / 4294967296;
  };
}

test('rand 0.5 takes the need1 branch (0.5 < 0.7) and picks by index floor(0.5 * 2)', () => {
  const status = { need0: [3], need1: [[1, 'alice'], [2, 'bob']] };
  assert.equal(chooseWu(status, 'carol', 5, () => 0.5), 2);
});

test('rand 0.8 skips the need1 branch and picks from need0', () => {
  const status = { need0: [3], need1: [[1, 'alice'], [2, 'bob']] };
  assert.equal(chooseWu(status, 'carol', 5, () => 0.8), 3);
});

test('about 70% of picks come from need1 when both lists are non-empty', () => {
  const status = { need0: [3, 4], need1: [[1, 'alice']] };
  const rand = seeded(42);
  let fromNeed1 = 0;
  const n = 20000;
  for (let i = 0; i < n; i++) if (chooseWu(status, 'carol', 5, rand) === 1) fromNeed1++;
  const frac = fromNeed1 / n;
  assert.ok(Math.abs(frac - 0.7) < 0.02, `fraction from need1 was ${frac}`);
});

test('never returns a WU that need1 names for the same account (case-insensitive)', () => {
  const status = { need0: [], need1: [[1, 'Alice'], [2, 'bob']] };
  const rand = seeded(7);
  for (let i = 0; i < 2000; i++) {
    assert.equal(chooseWu(status, 'alice', 5, rand), 2);
  }
});

test('falls back to other accounts in need1 when need0 is empty', () => {
  const status = { need0: [], need1: [[4, 'bob']] };
  assert.equal(chooseWu(status, 'carol', 5, () => 0.9), 4);
});

test('empty lists give null, and so does a need1 list that holds only my own entries', () => {
  assert.equal(chooseWu({ need0: [], need1: [] }, 'carol', 5, Math.random), null);
  assert.equal(chooseWu({ need0: [], need1: [[1, 'carol']] }, 'carol', 5, Math.random), null);
});

test('never returns a WU outside [0, nWus)', () => {
  const status = { need0: [7, -1, 2], need1: [[9, 'bob'], [4, 'bob']] };
  const rand = seeded(3);
  const seen = new Set();
  for (let i = 0; i < 2000; i++) seen.add(chooseWu(status, 'carol', 5, rand));
  assert.deepEqual([...seen].sort(), [2, 4].sort());
  assert.equal(chooseWu({ need0: [5, 9], need1: [] }, 'carol', 5, Math.random), null);
});

test('range bounds: 0 is allowed, nWus is not', () => {
  assert.equal(chooseWu({ need0: [0] }, 'carol', 1, () => 0), 0);
  assert.equal(chooseWu({ need0: [1] }, 'carol', 1, () => 0), null);
});
