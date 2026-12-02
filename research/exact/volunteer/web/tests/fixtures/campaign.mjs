// Builds the test campaigns used by the unit tests and the end-to-end run (not a test itself).
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
export const VOL = path.resolve(HERE, '..', '..', '..');            // research/exact/volunteer
export const PY_DIR = path.join(VOL, 'py');
export const ENGINE_DIST = path.join(VOL, 'engine', 'dist');
export const TEST_PUB = JSON.parse(fs.readFileSync(path.join(VOL, 'spec', 'vectors', 'TEST_ONLY_key.pub.jwk'), 'utf8'));
export const TEST_PRIV_FILE = path.join(VOL, 'spec', 'vectors', 'TEST_ONLY_key.priv.jwk');

const ZERO = '0'.repeat(64);

/** The engine hashes from engine/dist/SHA256SUMS, or zeros when the engine is not built. */
export function engineHashes() {
  const file = path.join(ENGINE_DIST, 'SHA256SUMS');
  const out = { wasm: ZERO, mjs: ZERO };
  if (!fs.existsSync(file)) return out;
  for (const line of fs.readFileSync(file, 'utf8').split('\n')) {
    const [hash, name] = line.trim().split(/\s+/);
    if (name === 'check42.wasm') out.wasm = hash;
    if (name === 'check42.mjs') out.mjs = hash;
  }
  return out;
}

/** Targets [{name, L}] from engine/dist/targets.json, or from L42/Targets.lean with targets.py. */
export function targets() {
  const dist = path.join(ENGINE_DIST, 'targets.json');
  if (fs.existsSync(dist)) return JSON.parse(fs.readFileSync(dist, 'utf8')).targets;
  const lean = path.join(VOL, '..', 'lean44', 'L42', 'Targets.lean');
  const out = execFileSync('python3', ['-I', path.join(VOL, 'engine', 'targets.py'), lean], { encoding: 'utf8' });
  return JSON.parse(out).targets;
}

/** The TEST-N24 campaign with M parts and wu_size per work unit. */
export function makeCampaign({ id = 'TEST-N24', N = 24, M = 1, wu_size = 1 } = {}) {
  const h = engineHashes();
  return {
    id, N, P: 0, M, wu_size,
    engine: { sha256_wasm: h.wasm, sha256_mjs: h.mjs, base_url: 'engine/' },
    targets: targets(),
    quorum: 2, audit_rate: 0.02, audit_parts: 2, ringer_rate: 0.01, min_account_age_days: 30,
    public_key: TEST_PUB,
    repo: 'srinjoysom11/-K-NOT_THEORY', ledger_branch: 'vol/ledger', open: true,
  };
}
