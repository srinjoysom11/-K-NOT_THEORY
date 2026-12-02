import { test } from 'node:test';
import assert from 'node:assert/strict';
import { Forwarder, AuthLost, FORWARD_MARK } from '../js/forward.js';
import { readFileSync } from 'node:fs';

const pub = JSON.parse(readFileSync(new URL('../../spec/vectors/TEST_ONLY_key.pub.jwk', import.meta.url)));
const C = { id: 'TEST-N24', engine: { sha256_wasm: 'ab' }, public_key: pub };
const part = R => ({ N: 24, R, P: 0, exit: 0, stdout: '', stderr: `N=24 part=${R}\n` });

function memStore() {
  const m = new Map();
  return { async getMeta(k) { return m.get(k); }, async setMeta(k, v) { m.set(k, v); } };
}

function fakeGitHub({ failFirst = 0, status401 = false } = {}) {
  const calls = [];
  let fails = failFirst;
  globalThis.fetch = async (url, init) => {
    calls.push({ url, method: init.method, body: init.body ? JSON.parse(init.body) : null, auth: init.headers.Authorization });
    if (status401) return new Response('{}', { status: 401 });
    if (fails > 0) { fails--; return new Response('{"message":"busy"}', { status: 502 }); }
    if (url.endsWith('/issues')) return new Response(JSON.stringify({ number: 12, html_url: 'https://github.com/o/r/issues/12' }), { status: 201 });
    return new Response('{"id":1}', { status: 201 });
  };
  return calls;
}

test('one issue per batch, one comment per part, each part once', async () => {
  const calls = fakeGitHub();
  const f = new Forwarder({ store: memStore(), repo: 'o/r', getToken: async () => 'ghu_t' });
  const sent = [];
  f.addEventListener('sent', e => sent.push(e.detail.R));
  await f.send(C, 3, 'alice', '2026-12-02T10:00:00Z', part(6));
  await f.send(C, 3, 'alice', '2026-12-02T10:00:00Z', part(6));      // already sent: nothing happens
  const r = await f.flush(C, 3, 'alice', '2026-12-02T10:00:00Z', [part(6), part(7)]);
  assert.deepEqual(sent, [6, 7]);
  assert.deepEqual(r, { issue: 12, url: 'https://github.com/o/r/issues/12' });
  assert.equal(calls.length, 3);
  assert.equal(calls[0].url, 'https://api.github.com/repos/o/r/issues');
  assert.equal(calls[0].body.title, 'vol-result TEST-N24 WU 3');
  assert.ok(calls[0].body.body.includes(FORWARD_MARK));
  assert.equal(calls[1].url, 'https://api.github.com/repos/o/r/issues/12/comments');
  assert.equal(calls[1].auth, 'Bearer ghu_t');
  const m = /```vres\n(\{.*\})\n```/s.exec(calls[1].body.body);
  const env = JSON.parse(m[1]);
  assert.equal(env.campaign, 'TEST-N24');
  assert.equal(env.alg, 'ECDH-P256+HKDF-SHA256+A256GCM');
});

test('a failed request is retried', async (t) => {
  t.mock.timers.enable({ apis: ['setTimeout'] });
  const calls = fakeGitHub({ failFirst: 1 });
  const f = new Forwarder({ store: memStore(), repo: 'o/r', getToken: async () => 'ghu_t' });
  const errors = [];
  f.addEventListener('send-error', e => errors.push(e.detail.retryInSec));
  const p = f.send(C, 0, 'alice', 's', part(0));
  for (let i = 0; i < 20 && !errors.length; i++) await new Promise(r => setImmediate(r));
  assert.deepEqual(errors, [5]);
  t.mock.timers.tick(5000);
  await p;
  assert.equal(calls.length, 3);   // failed issue, issue, comment
});

test('an expired sign-in rejects with AuthLost and emits auth-lost', async () => {
  fakeGitHub({ status401: true });
  const f = new Forwarder({ store: memStore(), repo: 'o/r', getToken: async () => 'ghu_old' });
  let lost = false;
  f.addEventListener('auth-lost', () => { lost = true; });
  await assert.rejects(f.send(C, 0, 'alice', 's', part(0)), AuthLost);
  assert.ok(lost);
  const g = new Forwarder({ store: memStore(), repo: 'o/r', getToken: async () => null });
  await assert.rejects(g.flush(C, 0, 'alice', 's', [part(0)]), AuthLost);
});
