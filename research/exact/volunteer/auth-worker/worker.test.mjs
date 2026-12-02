// node --test research/exact/volunteer/auth-worker/worker.test.mjs   (GitHub is replaced by a fake fetch)
import { test } from 'node:test';
import assert from 'node:assert/strict';
import worker from './worker.js';

const ENV = { GITHUB_CLIENT_ID: 'Iv1.abc', GITHUB_CLIENT_SECRET: 's3cret', ALLOWED_ORIGINS: 'https://ok.example, https://b.example' };
const ORIGIN = 'https://ok.example';

function req(path, body, { origin = ORIGIN, method = 'POST' } = {}) {
  return new Request('https://w.example' + path, {
    method, headers: { Origin: origin, 'Content-Type': 'application/json' },
    body: method === 'POST' ? JSON.stringify(body) : undefined,
  });
}

function fakeGitHub(answer, status = 200) {
  const calls = [];
  globalThis.fetch = async (url, init) => {
    calls.push({ url, body: JSON.parse(init.body) });
    return new Response(JSON.stringify(answer), { status, headers: { 'Content-Type': 'application/json' } });
  };
  return calls;
}

test('code is exchanged with the secret; only token fields come back', async () => {
  const calls = fakeGitHub({ access_token: 'ghu_x', expires_in: 28800, refresh_token: 'ghr_y', refresh_token_expires_in: 15897600, scope: '' });
  const r = await worker.fetch(req('/token', { code: 'abc123' }), ENV);
  assert.equal(r.status, 200);
  assert.equal(r.headers.get('Access-Control-Allow-Origin'), ORIGIN);
  assert.deepEqual(await r.json(), { access_token: 'ghu_x', expires_in: 28800, refresh_token: 'ghr_y', refresh_token_expires_in: 15897600 });
  assert.deepEqual(calls[0].body, { client_id: 'Iv1.abc', client_secret: 's3cret', code: 'abc123' });
});

test('refresh uses grant_type refresh_token', async () => {
  const calls = fakeGitHub({ access_token: 'ghu_2', expires_in: 28800, refresh_token: 'ghr_3' });
  const r = await worker.fetch(req('/refresh', { refresh_token: 'ghr_y' }), ENV);
  assert.equal(r.status, 200);
  assert.equal(calls[0].body.grant_type, 'refresh_token');
  assert.equal(calls[0].body.refresh_token, 'ghr_y');
});

test('other origins are refused before anything else', async () => {
  const calls = fakeGitHub({});
  const r = await worker.fetch(req('/token', { code: 'abc' }, { origin: 'https://evil.example' }), ENV);
  assert.equal(r.status, 403);
  assert.equal(calls.length, 0);
});

test('preflight is answered', async () => {
  const r = await worker.fetch(req('/token', null, { method: 'OPTIONS' }), ENV);
  assert.equal(r.status, 204);
  assert.match(r.headers.get('Access-Control-Allow-Methods'), /POST/);
});

test('bad input and GitHub errors', async () => {
  fakeGitHub({ error: 'bad_verification_code', error_description: 'The code passed is incorrect or expired.' });
  assert.equal((await worker.fetch(req('/token', { code: 'a b' }), ENV)).status, 400);
  assert.equal((await worker.fetch(req('/nope', { code: 'abc' }), ENV)).status, 400);
  const r = await worker.fetch(req('/token', { code: 'abc' }), ENV);
  assert.equal(r.status, 400);
  assert.equal((await r.json()).error, 'bad_verification_code');
});
