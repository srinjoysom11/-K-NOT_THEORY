// mockRun output must pass agent P's check_part.  Skipped until checks.py exists.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { mockRun } from '../js/mock_engine.js';
import { PY_DIR, makeCampaign } from './fixtures/campaign.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ready = ['checks.py', 'campaign.py'].every(f => fs.existsSync(path.join(PY_DIR, 'volunteer', f)));

test('mockRun output passes check_part for N = 24 and R = 0..5', { skip: ready ? false : 'checks.py / campaign.py do not exist yet' }, () => {
  const campaign = makeCampaign({ N: 24, M: 6, wu_size: 2 });
  for (let R = 0; R <= 5; R++) {
    const part = mockRun(24, R, 0, campaign.targets, campaign.M);
    const res = execFileSync('python3', ['-I', path.join(HERE, 'fixtures', 'check_part.py'), PY_DIR],
      { input: JSON.stringify({ campaign, part, R }), encoding: 'utf8' });
    const out = JSON.parse(res);
    assert.deepEqual(out.errors, [], `R = ${R}`);
  }
});

test('mockRun is deterministic and has the words and RESULT lines of spec 4.5', () => {
  const targets = [{ name: 'a', L: 30 }, { name: 'b', L: 24 }];
  const p1 = mockRun(24, 2, 0, targets, 4);
  const p2 = mockRun(24, 2, 0, targets, 4);
  assert.deepEqual(p1, p2);
  assert.equal(p1.stdout.split('\n').length - 1, 2);
  assert.equal(p1.stderr,
    'CFG rcMain\nRESULT n=24 r=2 m=4 target=a ok=true\n' +
    'N=24 part=2/4 nodes=1002 words=2 gwCalls=0 gwDead=0 gwStates=0\n');
});
