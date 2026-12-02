// formats.js: buildSubmission field order and sorting, and the basic helpers.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { buildSubmission, linesText, sha256Hex, canonWu } from '../js/formats.js';

const part = (R, stdout = '') => ({ N: 24, R, P: 0, exit: 0, stdout, stderr: `CFG rcMain\nN=24 part=${R}/3\n`, extra: 'x' });

test('buildSubmission sorts parts by R and keeps exactly the fields of spec 2.2', () => {
  const sub = buildSubmission({
    campaign: 'TEST-N24', wu: 1, account: 'test-user', client: 'wasm-1', engineSha256: 'ab'.repeat(32),
    started: '2026-12-02T00:00:00Z', finished: '2026-12-02T00:01:00Z',
    parts: [part(2), part(0), part(1)],
  });
  assert.deepEqual(Object.keys(sub), ['v', 'campaign', 'wu', 'account', 'client', 'engine_sha256',
    'started', 'finished', 'parts']);
  assert.equal(sub.v, 1);
  assert.deepEqual(sub.parts.map(p => p.R), [0, 1, 2]);
  for (const p of sub.parts) {
    assert.deepEqual(Object.keys(p), ['N', 'R', 'P', 'exit', 'stdout', 'stderr']);
  }
});

test('buildSubmission does not change the input array', () => {
  const parts = [part(1), part(0)];
  buildSubmission({ campaign: 'c', wu: 0, account: 'a', client: 'wasm-1', engineSha256: 'x',
    started: 's', finished: 'f', parts });
  assert.deepEqual(parts.map(p => p.R), [1, 0]);
});

test('linesText puts a newline after every line, and nothing for no lines', () => {
  assert.equal(linesText(['a', 'b']), 'a\nb\n');
  assert.equal(linesText([]), '');
});

test('sha256Hex of the empty string is the known digest', async () => {
  assert.equal(await sha256Hex(''), 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855');
});

test('canonWu does not depend on the order of the parts', async () => {
  const a = await canonWu([part(0, 'x\n'), part(1, 'y\n')]);
  const b = await canonWu([part(1, 'y\n'), part(0, 'x\n')]);
  assert.equal(a, b);
});
