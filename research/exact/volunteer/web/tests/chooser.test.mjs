// chooseWu: phase gate, own-WU exclusion, empty lists and bounds.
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

test('need0 is chosen before any second replica regardless of random input', () => {
  const status = { need0: [3], need1: [[1, 'alice'], [2, 'bob']] };
  assert.equal(chooseWu(status, 'carol', 5, () => 0), 3);
  assert.equal(chooseWu(status, 'carol', 5, () => 0.8), 3);
});

test('invalid need0 entries do not open the second-replica phase', () => {
  const status = { need0: [9], need1: [[1, 'bob']] };
  assert.equal(chooseWu(status, 'carol', 5, () => 0), null);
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
  assert.deepEqual([...seen].sort(), [2]);
  assert.equal(chooseWu({ need0: [5, 9], need1: [] }, 'carol', 5, Math.random), null);
});

test('range bounds: 0 is allowed, nWus is not', () => {
  assert.equal(chooseWu({ need0: [0] }, 'carol', 1, () => 0), 0);
  assert.equal(chooseWu({ need0: [1] }, 'carol', 1, () => 0), null);
});
