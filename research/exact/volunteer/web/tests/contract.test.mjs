// The JS side against the contract vectors: canonical hashes, and sealing read by Python.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { canonPart, canonWu } from '../js/formats.js';
import { seal } from '../js/seal.js';
import { VOL, PY_DIR, TEST_PRIV_FILE } from './fixtures/campaign.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const VEC = path.join(VOL, 'spec', 'vectors');
const readJson = f => JSON.parse(fs.readFileSync(path.join(VEC, f), 'utf8'));

test('canonPart and canonWu match spec/vectors/part_n24.json', async () => {
  const v = readJson('part_n24.json');
  assert.equal(await canonPart(v.part), v.canon);
  assert.equal(await canonWu([v.part]), v.canon_wu);
});

test('a sealed submission is opened by the Python side and decrypts to the input', async () => {
  const sub = readJson('submission_n24.json');
  const pub = readJson('TEST_ONLY_key.pub.jwk');
  const env = await seal(pub, sub.campaign, sub);
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'kv-contract-'));
  const file = path.join(dir, 'env.vres.txt');
  fs.writeFileSync(file, JSON.stringify(env));
  try {
    const out = JSON.parse(execFileSync('python3', ['-I', path.join(HERE, 'fixtures', 'open_envelope.py'),
      PY_DIR, TEST_PRIV_FILE, file], { encoding: 'utf8' }));
    assert.equal(out.campaign, sub.campaign);
    assert.deepEqual(out.submission, sub);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
