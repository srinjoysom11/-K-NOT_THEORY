// node --test research/exact/volunteer/controller/worker.test.mjs
// GitHub is a fake fetch, D1 is a real SQLite database (node:sqlite) behind the D1 interface,
// and the OIDC tokens are signed with a key generated here and published in a fake JWKS.
import { test, beforeEach } from 'node:test';
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import { DatabaseSync } from 'node:sqlite';
// BUNDLE=1 runs the same tests against the one-file bundle that is pasted into Cloudflare.
const mod = await import(process.env.BUNDLE ? './dist/pandmonium-worker.mjs' : './worker.mjs');
const { default: worker, resetCaches, schedule, pkcs1ToPkcs8, campaignUrls, alert } = mod;
const { resetAdminCaches } = process.env.BUNDLE ? mod : await import('./admin.mjs');

const SCHEMA = fs.readFileSync(new URL('./schema.sql', import.meta.url), 'utf8');
const T0 = Date.parse('2026-12-02T12:00:00Z');
const REPO = 'srinjoysom11/-K-NOT_THEORY';
const CONTROLLER = 'https://pandmonium-controller.example.workers.dev';

// --- fake D1 -------------------------------------------------------------------------------------

class Stmt {
  constructor(db, sql, args = []) { this.db = db; this.sql = sql; this.args = args; }
  bind(...args) { return new Stmt(this.db, this.sql, args); }
  async first() { const r = this.db.prepare(this.sql).get(...this.args); return r ? { ...r } : null; }
  async all() { return { results: this.db.prepare(this.sql).all(...this.args).map(r => ({ ...r })) }; }
  async run() { const r = this.db.prepare(this.sql).run(...this.args); return { success: true, meta: { changes: r.changes } }; }
}
function fakeD1() {
  const db = new DatabaseSync(':memory:');
  db.exec(SCHEMA);
  return {
    raw: db,
    prepare: sql => new Stmt(db, sql),
    async batch(stmts) {   // one transaction: all or nothing, as in D1
      db.exec('BEGIN');
      try { const out = stmts.map(s => s.db.prepare(s.sql).run(...s.args)); db.exec('COMMIT'); return out; }
      catch (e) { db.exec('ROLLBACK'); throw e; }
    },
  };
}

// --- keys ----------------------------------------------------------------------------------------

const subtle = globalThis.crypto.subtle;
const RSA = { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256', modulusLength: 2048, publicExponent: new Uint8Array([1, 0, 1]) };
const genKey = () => subtle.generateKey(RSA, true, ['sign', 'verify']);
const appKey = await genKey();       // the App's key: the controller signs its App JWT with it
const oidcKey = await genKey();      // the key GitHub's OIDC service would sign with; its public half is the fake JWKS
const otherKey = await genKey();     // a key that is not in the JWKS
const KID = 'test-kid-1';
const jwks = { keys: [{ ...(await subtle.exportKey('jwk', oidcKey.publicKey)), kid: KID, use: 'sig', alg: 'RS256' }] };
const b64u = b => Buffer.from(b).toString('base64url');
const pkcs8Pem = async key => {
  const b64 = Buffer.from(await subtle.exportKey('pkcs8', key)).toString('base64').match(/.{1,64}/g).join('\n');
  return `-----BEGIN PRIVATE KEY-----\n${b64}\n-----END PRIVATE KEY-----\n`;
};
const APP_PEM = await pkcs8Pem(appKey.privateKey);

async function oidc(over = {}, key = oidcKey.privateKey) {
  const t = Math.floor(T0 / 1000);
  const claims = {
    iss: 'https://token.actions.githubusercontent.com', aud: 'knot-controller', iat: t - 10, exp: t + 600,
    repository: 'alice/-K-NOT_THEORY', workflow_ref: 'alice/-K-NOT_THEORY/.github/workflows/vol-run.yml@refs/heads/main',
    runner_environment: 'github-hosted', ...over,
  };
  const head = b64u(JSON.stringify({ alg: 'RS256', typ: 'JWT', kid: KID }));
  const body = b64u(JSON.stringify(claims));
  const sig = await subtle.sign('RSASSA-PKCS1-v1_5', key, Buffer.from(`${head}.${body}`));
  return `${head}.${body}.${b64u(new Uint8Array(sig))}`;
}

// --- fake GitHub -----------------------------------------------------------------------------------

const CAMPAIGN = { id: 'C', M: 256, wu_size: 8, runner: { source_commit: 'a'.repeat(40), max_jobs: 20, assignment_wus: 3, deadline_hours: 6 } };
const STATUS = { campaign: 'C', n_wus: 32, accepted: 0, need0: Array.from({ length: 32 }, (_, i) => i), need1: [], disputed: [], credit: {} };

function repoInfo(name, over = {}) {
  return { full_name: name, owner: { login: name.split('/')[0] }, fork: true, private: false, parent: { full_name: REPO }, default_branch: 'main', ...over };
}

let env, gh;
function makeGitHub() {
  const g = {
    calls: [], repos: {}, dispatchStatus: 204, status: structuredClone(STATUS), campaign: structuredClone(CAMPAIGN), jwksCalls: 0,
  };
  globalThis.fetch = async (url, init = {}) => {
    const u = String(url);
    const method = init.method || 'GET';
    const body = init.body ? JSON.parse(init.body) : undefined;
    g.calls.push({ method, url: u, body, auth: init.headers?.Authorization });
    const reply = (obj, status = 200) => new Response(obj === null ? null : JSON.stringify(obj), { status });
    if (u === env.CAMPAIGN_URL) return reply(g.campaign);
    if (u === env.STATUS_URL) return reply(g.status);
    if (u === 'https://token.actions.githubusercontent.com/.well-known/jwks') { g.jwksCalls++; return reply(jwks); }
    let m;
    if ((m = /\/app\/installations\/(\d+)\/access_tokens$/.exec(u))) return reply({ token: `ghs_token_${m[1]}`, expires_at: new Date(T0 + 3600e3).toISOString() }, 201);
    if (u === `https://api.github.com/repos/${REPO}/installation`) return reply({ id: 1 });
    if (/\/dispatches$/.test(u) && /vol-collect/.test(u)) return reply(null, 204);
    if (/\/dispatches$/.test(u)) return g.dispatchStatus === 204 ? reply(null, 204) : reply({ message: 'Actions are disabled' }, g.dispatchStatus);
    if (/\/cancel$/.test(u)) return reply({}, 202);
    if ((m = /^https:\/\/api\.github\.com\/repos\/([^/]+\/[^/]+)$/.exec(u))) {
      const r = g.repos[m[1]];
      return r ? reply(r) : reply({ message: 'Not Found' }, 404);
    }
    return reply({ message: 'unexpected ' + u }, 500);
  };
  return g;
}

beforeEach(() => {
  resetCaches();
  env = {
    DB: fakeD1(), REPO, CAMPAIGN_URL: 'https://raw.example/campaign.json', STATUS_URL: 'https://raw.example/status.json',
    CONTROLLER_URL: CONTROLLER, APP_ID: '12345', WEBHOOK_SECRET: 'whsec', COLLECTOR_TOKEN: 'collector-secret',
    APP_PRIVATE_KEY: APP_PEM, CLOCK: () => T0,
  };
  gh = makeGitHub();
});

// --- helpers -----------------------------------------------------------------------------------------

const sign = body => 'sha256=' + crypto.createHmac('sha256', env.WEBHOOK_SECRET).update(body).digest('hex');
function hook(event, payload, { signature, raw } = {}) {
  const body = raw ?? JSON.stringify(payload);
  const headers = { 'X-GitHub-Event': event, 'Content-Type': 'application/json' };
  if (signature !== null) headers['X-Hub-Signature-256'] = signature ?? sign(body);
  return worker.fetch(new Request('https://c.example/webhook', { method: 'POST', headers, body }), env, undefined);
}
const installed = (id, names, action = 'created') => ({ action, installation: { id }, repositories: names.map(full_name => ({ full_name })) });
const all = sql => env.DB.raw.prepare(sql).all().map(r => ({ ...r }));
const forks = () => all('SELECT installation_id, repo, state, suspended_reason FROM forks ORDER BY installation_id');
async function addFork(id, name) {
  gh.repos[name] = repoInfo(name);
  const r = await hook('installation', installed(id, [name]));
  assert.equal(r.status, 200);
}
const events = () => all('SELECT kind, detail FROM events ORDER BY rowid');

// --- webhook signature ---------------------------------------------------------------------------------

test('webhook: a good signature is accepted', async () => {
  assert.equal((await hook('ping', { zen: 'x' })).status, 200);
});

test('webhook: a bad signature is refused and nothing is parsed or stored', async () => {
  gh.repos['alice/-K-NOT_THEORY'] = repoInfo('alice/-K-NOT_THEORY');
  const bad = 'sha256=' + '0'.repeat(64);
  assert.equal((await hook('installation', installed(7, ['alice/-K-NOT_THEORY']), { signature: bad })).status, 401);
  assert.equal(forks().length, 0);
  assert.equal(gh.calls.length, 0);
});

test('webhook: a missing or malformed signature is refused, also with a body that is not JSON', async () => {
  assert.equal((await hook('ping', {}, { signature: null })).status, 401);
  assert.equal((await hook('ping', {}, { signature: 'sha256=zz' })).status, 401);
  assert.equal((await hook('ping', {}, { signature: 'abc' })).status, 401);
  assert.equal((await hook('ping', null, { raw: '{not json', signature: 'sha256=' + '1'.repeat(64) })).status, 401);
  assert.equal((await hook('ping', null, { raw: '{not json' })).status, 400);   // signed, so it is parsed
});

// --- fork acceptance -----------------------------------------------------------------------------------

test('a public fork of our repository is accepted', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.deepEqual(forks(), [{ installation_id: 7, repo: 'alice/-K-NOT_THEORY', state: 'active', suspended_reason: null }]);
  assert.equal(all('SELECT owner FROM forks')[0].owner, 'alice');
});

test('a repository that is not a fork is ignored', async () => {
  gh.repos['bob/stuff'] = repoInfo('bob/stuff', { fork: false, parent: undefined });
  await hook('installation', installed(8, ['bob/stuff']));
  assert.equal(forks().length, 0);
  assert.match(events().at(-1).detail, /not a fork/);
});

test('a fork of another repository is ignored', async () => {
  gh.repos['bob/other'] = repoInfo('bob/other', { parent: { full_name: 'someone/else' } });
  await hook('installation', installed(8, ['bob/other']));
  assert.equal(forks().length, 0);
});

test('a private fork is ignored', async () => {
  gh.repos['bob/-K-NOT_THEORY'] = repoInfo('bob/-K-NOT_THEORY', { private: true });
  await hook('installation', installed(8, ['bob/-K-NOT_THEORY']));
  assert.equal(forks().length, 0);
  assert.match(events().at(-1).detail, /not public/);
});

test('an installation with several repositories uses the first fork and lists the others as ignored', async () => {
  gh.repos['bob/notes'] = repoInfo('bob/notes', { fork: false });
  gh.repos['bob/-K-NOT_THEORY'] = repoInfo('bob/-K-NOT_THEORY');
  gh.repos['bob/second'] = repoInfo('bob/second');
  await hook('installation', installed(9, ['bob/notes', 'bob/-K-NOT_THEORY', 'bob/second']));
  assert.deepEqual(forks().map(f => f.repo), ['bob/-K-NOT_THEORY']);
  assert.ok(events().some(e => e.kind === 'ignored' && /bob\/second/.test(e.detail)));
  assert.ok(events().some(e => e.kind === 'ignored' && /bob\/notes/.test(e.detail)));
});

test('removing the installation marks the fork removed and its live assignment fails', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  assert.equal(all(`SELECT * FROM assignments WHERE state = 'dispatched'`).length, 1);
  await hook('installation', installed(7, [], 'deleted'));
  assert.equal(forks()[0].state, 'removed');
  assert.equal(all(`SELECT * FROM assignments WHERE state = 'failed'`).length, 1);
  assert.equal(all('SELECT * FROM live_wus').length, 0);
});

test('a reinstall does not lift a suspension', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  env.DB.raw.exec(`UPDATE forks SET state = 'suspended'`);
  await hook('installation', installed(7, [], 'deleted'));
  await addFork(8, 'alice/-K-NOT_THEORY');
  assert.equal(forks().find(f => f.installation_id === 8).state, 'suspended');
});

// --- scheduling -------------------------------------------------------------------------------------------

test('dispatch: the workflow is started on the fork with the right inputs', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  const r = await schedule(env);
  assert.equal(r.assigned, 1);
  const d = gh.calls.find(c => /alice\/-K-NOT_THEORY\/actions\/workflows\/vol-run.yml\/dispatches/.test(c.url));
  assert.equal(d.body.ref, 'main');
  assert.deepEqual(d.body.inputs.wus, '0,1,2');
  assert.equal(d.body.inputs.campaign, 'C');
  assert.equal(d.body.inputs.controller, CONTROLLER);
  assert.match(d.body.inputs.assignment, /^[0-9a-f]{32}$/);
  assert.equal(d.auth, 'Bearer ghs_token_7');
  assert.equal(all('SELECT * FROM progress').length, 24);   // 3 work units x 8 parts
});

test('a PKCS#1 key (as GitHub gives it) is accepted: it is wrapped as PKCS#8', async () => {
  const { privateKey } = crypto.generateKeyPairSync('rsa', { modulusLength: 2048 });
  const pkcs1 = privateKey.export({ type: 'pkcs1', format: 'der' });
  const pkcs8 = privateKey.export({ type: 'pkcs8', format: 'der' });
  assert.deepEqual(Buffer.from(pkcs1ToPkcs8(pkcs1)), Buffer.from(pkcs8));   // byte for byte what openssl pkcs8 -topk8 gives
  env.APP_PRIVATE_KEY = privateKey.export({ type: 'pkcs1', format: 'pem' });
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal(forks().length, 1);
});

test('the App JWT is RS256, verifies with the public key, has iss = APP_ID and a 10 minute window', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  const call = gh.calls.find(c => /access_tokens$/.test(c.url));
  const [h, b, s] = call.auth.replace('Bearer ', '').split('.');
  assert.equal(JSON.parse(Buffer.from(h, 'base64url')).alg, 'RS256');
  assert.ok(await subtle.verify('RSASSA-PKCS1-v1_5', appKey.publicKey, Buffer.from(s, 'base64url'), Buffer.from(`${h}.${b}`)));
  assert.ok(!(await subtle.verify('RSASSA-PKCS1-v1_5', otherKey.publicKey, Buffer.from(s, 'base64url'), Buffer.from(`${h}.${b}`))));
  const claims = JSON.parse(Buffer.from(b, 'base64url'));
  assert.equal(claims.iss, '12345');
  assert.equal(claims.iat, T0 / 1000 - 60);
  assert.equal(claims.exp, T0 / 1000 + 540);
});

test('two cron runs at the same time give disjoint work units', async () => {
  for (let i = 1; i <= 6; i++) await addFork(i, `u${i}/-K-NOT_THEORY`);
  await Promise.all([schedule(env), schedule(env)]);
  const as = all(`SELECT repo, wus FROM assignments`);
  const wus = as.flatMap(a => JSON.parse(a.wus));
  assert.equal(new Set(wus).size, wus.length, 'a work unit is in two assignments');
  assert.equal(new Set(as.map(a => a.repo)).size, as.length, 'a fork has two assignments');
  assert.equal(as.length, 6);
  assert.equal(all('SELECT * FROM live_wus').length, wus.length);
});

// A fake D1 whose reads give way to other tasks, so that two passes read the same state before either writes.
function interleave() {
  const slow = () => new Promise(r => setImmediate(r));
  const orig = env.DB.prepare;
  env.DB.prepare = sql => {
    const s = orig(sql);
    const all_ = s.all.bind(s);
    s.bind = (...args) => { const b = Stmt.prototype.bind.call(s, ...args); b.all = async () => { await slow(); return Stmt.prototype.all.call(b); }; return b; };
    return s;
  };
}

test('interleaved passes: both read the same free work units, the second batch fails as a whole and is skipped or retried', async () => {
  gh.status.need0 = [0, 1, 2, 3, 4, 5];
  gh.campaign.runner.assignment_wus = 3;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  interleave();
  await Promise.all([schedule(env), schedule(env)]);
  const as = all('SELECT repo, wus FROM assignments');
  const wus = as.flatMap(a => JSON.parse(a.wus)).sort();
  assert.deepEqual(wus, [0, 1, 2, 3, 4, 5]);               // no work unit twice, none lost
  assert.equal(new Set(as.map(a => a.repo)).size, as.length);
  assert.equal(all('SELECT * FROM live_wus').length, 6);
  // a batch with one duplicate work unit inserts nothing at all
  const before = all('SELECT * FROM assignments').length;
  await assert.rejects(env.DB.batch([
    env.DB.prepare(`INSERT INTO assignments (id, campaign, repo, wus, state) VALUES ('z', 'C', 'carol/x', '[]', 'dispatched')`),
    env.DB.prepare(`INSERT INTO live_wus (campaign, wu, assignment) VALUES ('C', 99, 'z')`),
    env.DB.prepare(`INSERT INTO live_wus (campaign, wu, assignment) VALUES ('C', 0, 'z')`),
  ]));
  assert.equal(all('SELECT * FROM assignments').length, before);
  assert.equal(all('SELECT * FROM live_wus WHERE wu = 99').length, 0);
});

test('a webhook-triggered pass and the cron pass at the same time do not share work units', async () => {
  gh.status.need0 = [0, 1, 2, 3, 4, 5, 6, 7, 8];
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  await addFork(9, 'carol/-K-NOT_THEORY');
  await schedule(env);                                           // alice, bob and carol hold work units 0-8
  const id = all(`SELECT id FROM assignments WHERE repo = 'alice/-K-NOT_THEORY'`)[0].id;
  gh.status.need0 = [0, 1, 2, 9, 10, 11, 12, 13, 14];          // alice's units are free again once her run ends
  interleave();
  const waiting = [];
  const body = JSON.stringify(runEvent('completed', id, { conclusion: 'cancelled' }));
  const webhookPass = worker.fetch(new Request('https://c.example/webhook', {
    method: 'POST', body, headers: { 'X-Hub-Signature-256': sign(body), 'X-GitHub-Event': 'workflow_run' } }), env, { waitUntil: p => waiting.push(p) });
  await Promise.all([webhookPass, schedule(env)]);
  await Promise.all(waiting);
  const wus = all(`SELECT wus FROM assignments WHERE state IN ('dispatched','running','collecting')`).flatMap(a => JSON.parse(a.wus));
  assert.equal(new Set(wus).size, wus.length, 'a work unit is in two live assignments');
  assert.equal(all('SELECT * FROM live_wus').length, wus.length);
});

test('the database itself refuses a work unit in two live assignments and a second live assignment of a fork', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  assert.throws(() => env.DB.raw.exec(`INSERT INTO live_wus (campaign, wu, assignment) VALUES ('C', 0, 'x')`));
  assert.throws(() => env.DB.raw.exec(`INSERT INTO assignments (id, campaign, repo, wus, state) VALUES ('y', 'C', 'alice/-K-NOT_THEORY', '[]', 'running')`));
});

test('work units are taken lowest first and settled ones are never given out', async () => {
  gh.status.need0 = [5, 9, 3, 12, 20];
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  assert.deepEqual(JSON.parse(all('SELECT wus FROM assignments')[0].wus), [3, 5, 9]);
});

test('need1 and disputed work units are not assigned', async () => {
  gh.status.need0 = [];
  gh.status.need1 = [[4, 'bob']];
  gh.status.disputed = [6];
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env)).assigned, 0);
  assert.equal(all('SELECT * FROM assignments').length, 0);
});

test('a fork with a live assignment gets no second one, and the daily budget is respected', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  assert.equal((await schedule(env)).assigned, 0);
  env.DB.raw.exec(`UPDATE assignments SET state = 'done'`);
  env.DB.raw.exec(`UPDATE forks SET budget_runs_per_day = 1`);
  assert.equal((await schedule(env)).assigned, 0);
  env.DB.raw.exec(`UPDATE forks SET budget_runs_per_day = 2`);
  assert.equal((await schedule(env)).assigned, 1);
});

test('the fork served least recently comes first', async () => {
  gh.status.need0 = [0, 1, 2];
  gh.campaign.runner.assignment_wus = 3;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  env.DB.raw.exec(`INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline) VALUES ('old', 'C', 'alice/-K-NOT_THEORY', '[]', 'done', '2026-12-02T08:00:00Z', 'x')`);
  await schedule(env);
  assert.deepEqual(all(`SELECT repo FROM assignments WHERE id != 'old'`).map(a => a.repo), ['bob/-K-NOT_THEORY']);
});

test('deadline expiry: the assignment expires, its run is cancelled and its work units return', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  env.DB.raw.exec(`UPDATE assignments SET run_id = 555, state = 'running'`);
  env.CLOCK = () => T0 + 7 * 3600e3;   // deadline_hours is 6
  gh.calls.length = 0;
  await schedule(env);
  const as = all('SELECT state, wus FROM assignments ORDER BY created');
  assert.equal(as[0].state, 'expired');
  assert.ok(gh.calls.some(c => c.method === 'POST' && /alice\/-K-NOT_THEORY\/actions\/runs\/555\/cancel$/.test(c.url)));
  assert.equal(as.length, 2);                    // the fork got a new assignment in the same run of the scheduler
  assert.deepEqual(JSON.parse(as[1].wus), [0, 1, 2]);   // the same work units again
});

test('a dispatch error pauses the fork and the work units return to the pool', async () => {
  gh.dispatchStatus = 422;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  const f = forks()[0];
  assert.equal(f.state, 'paused');
  assert.match(f.suspended_reason, /422/);
  assert.equal(all('SELECT * FROM live_wus').length, 0);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
  await addFork(8, 'bob/-K-NOT_THEORY');
  gh.dispatchStatus = 204;
  await schedule(env);
  assert.deepEqual(JSON.parse(all(`SELECT wus FROM assignments WHERE repo = 'bob/-K-NOT_THEORY'`)[0].wus), [0, 1, 2]);
});

test('a paused fork is tried again after six hours', async () => {
  gh.dispatchStatus = 422;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  gh.dispatchStatus = 204;
  env.CLOCK = () => T0 + 7 * 3600e3;
  await schedule(env);
  assert.equal(forks()[0].state, 'active');
  assert.equal(all(`SELECT * FROM assignments WHERE state = 'dispatched'`).length, 1);
});

test('the scheduler stops with a log line when the campaign has no runner block', async () => {
  delete gh.campaign.runner;
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env)).assigned, 0);
  assert.match(events().at(-1).detail, /no runner block/);
});

// --- workflow_run, progress, collected -------------------------------------------------------------------------

function runEvent(action, id, over = {}) {
  return {
    action, repository: { full_name: 'alice/-K-NOT_THEORY' },
    workflow_run: { id: 4242, path: '.github/workflows/vol-run.yml', display_title: `knot ${id}`, conclusion: action === 'completed' ? 'success' : null, ...over },
  };
}

async function oneAssignment() {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  return all('SELECT id FROM assignments')[0].id;
}

test('workflow_run: requested, in_progress and completed move the assignment and start vol-collect', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('requested', id));
  assert.equal(all('SELECT run_id, state FROM assignments')[0].run_id, 4242);
  await hook('workflow_run', runEvent('in_progress', id));
  assert.equal(all('SELECT state FROM assignments')[0].state, 'running');
  gh.calls.length = 0;
  await hook('workflow_run', runEvent('completed', id));
  assert.equal(all('SELECT state FROM assignments')[0].state, 'collecting');
  const d = gh.calls.find(c => /vol-collect.yml\/dispatches$/.test(c.url));
  assert.ok(d.url.includes(`/repos/${REPO}/`));
  assert.deepEqual(d.body, { ref: 'main', inputs: { fork: 'alice/-K-NOT_THEORY', run_id: '4242', assignment: id } });
});

test('workflow_run: a run of another workflow, another repository or a bad name is ignored', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('completed', id, { path: '.github/workflows/other.yml' }));
  await hook('workflow_run', { ...runEvent('completed', id), repository: { full_name: 'mallory/-K-NOT_THEORY' } });
  await hook('workflow_run', runEvent('completed', id, { display_title: 'knot ' + 'f'.repeat(32) }));
  assert.equal(all('SELECT state FROM assignments')[0].state, 'dispatched');
  assert.equal(gh.calls.filter(c => /vol-collect/.test(c.url)).length, 0);
});

test('workflow_run: a cancelled run fails the assignment without collecting', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('completed', id, { conclusion: 'cancelled' }));
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
  assert.equal(gh.calls.filter(c => /vol-collect/.test(c.url)).length, 0);
});

test('workflow_job updates the job counters', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('requested', id));
  const job = (job_id, status) => ({ repository: { full_name: 'alice/-K-NOT_THEORY' }, workflow_job: { id: job_id, run_id: 4242, status } });
  await hook('workflow_job', job(1, 'queued'));
  await hook('workflow_job', job(2, 'queued'));
  await hook('workflow_job', job(1, 'in_progress'));
  const s = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.deepEqual(s.assignments[0].jobs, { queued: 1, in_progress: 1, completed: 0 });
});

function progressReq(token, body) {
  return worker.fetch(new Request('https://c.example/progress', {
    method: 'POST', headers: { Authorization: `Bearer ${token}`, 'Content-Type': 'application/json' }, body: JSON.stringify(body),
  }), env);
}

test('progress: a good token updates the part', async () => {
  const id = await oneAssignment();
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'started', R: 1 })).status, 200);
  assert.equal(all('SELECT state FROM progress WHERE R = 1')[0].state, 'running');
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'done', R: 1, seconds: 12.5, nodes: 99 })).status, 200);
  assert.deepEqual(all('SELECT state, seconds, nodes FROM progress WHERE R = 1')[0], { state: 'done', seconds: 12.5, nodes: 99 });
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'built' })).status, 200);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'running');
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'done', R: 9999, seconds: 1 })).status, 200);   // unknown part: no row is created
  assert.equal(all('SELECT * FROM progress').length, 24);
});

test('progress: the JWKS is cached for an hour and refetched for an unknown key', async () => {
  const id = await oneAssignment();
  await progressReq(await oidc(), { assignment: id, event: 'built' });
  await progressReq(await oidc(), { assignment: id, event: 'built' });
  assert.equal(gh.jwksCalls, 1);
});

test('progress: wrong audience, wrong repository, wrong workflow, self-hosted runner, expired token, wrong signature, wrong issuer', async () => {
  const id = await oneAssignment();
  const t = Math.floor(T0 / 1000);
  const cases = {
    'wrong aud': await oidc({ aud: 'something-else' }),
    'wrong repo': await oidc({ repository: 'mallory/-K-NOT_THEORY', workflow_ref: 'mallory/-K-NOT_THEORY/.github/workflows/vol-run.yml@refs/heads/main' }),
    'wrong workflow': await oidc({ workflow_ref: 'alice/-K-NOT_THEORY/.github/workflows/other.yml@refs/heads/main' }),
    'workflow of another repo': await oidc({ workflow_ref: 'mallory/x/.github/workflows/vol-run.yml@refs/heads/main' }),
    'self-hosted': await oidc({ runner_environment: 'self-hosted' }),
    'expired': await oidc({ exp: t - 1 }),
    'wrong issuer': await oidc({ iss: 'https://evil.example' }),
    'wrong key': await await oidc({}, otherKey.privateKey),
  };
  for (const [name, token] of Object.entries(cases)) {
    const r = await progressReq(token, { assignment: id, event: 'started', R: 0 });
    assert.ok([401, 403].includes(r.status), `${name}: status ${r.status}`);
  }
  assert.equal(all(`SELECT * FROM progress WHERE state != 'pending'`).length, 0);
  assert.equal((await worker.fetch(new Request('https://c.example/progress', { method: 'POST', body: '{}' }), env)).status, 401);
  assert.equal((await progressReq('a.b.c', {})).status, 401);
});

test('progress: 600 requests per assignment, then 429', async () => {
  const id = await oneAssignment();
  env.DB.raw.exec(`UPDATE assignments SET requests = 599`);
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'started', R: 0 })).status, 200);
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'started', R: 0 })).status, 429);
});

function collectedReq(body, token = 'collector-secret') {
  return worker.fetch(new Request('https://c.example/collected', {
    method: 'POST', headers: { Authorization: `Bearer ${token}` }, body: JSON.stringify(body),
  }), env);
}

test('collected: needs the shared secret', async () => {
  const id = await oneAssignment();
  assert.equal((await collectedReq({ assignment: id, status: 'accepted' }, 'wrong')).status, 401);
  assert.equal((await worker.fetch(new Request('https://c.example/collected', { method: 'POST', body: '{}' }), env)).status, 401);
});

test('collected: accepted finishes the assignment; its work units are not given out again for ten minutes', async () => {
  const id = await oneAssignment();
  assert.equal((await collectedReq({ assignment: id, status: 'accepted', wus_accepted: [0, 1], wus_unfinished: [2] })).status, 200);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'done');
  assert.equal(all('SELECT * FROM live_wus').length, 0);      // freed at once ...
  await schedule(env);
  // ... but the published status may lag behind the ledger, so work units 0-2 wait: the next ones are used
  assert.deepEqual(JSON.parse(all(`SELECT wus FROM assignments WHERE state != 'done'`)[0].wus), [3, 4, 5]);
});

test('collected: refused suspends the fork and its work units return', async () => {
  const id = await oneAssignment();
  await collectedReq({ assignment: id, status: 'refused', reason: 'part 3 is not in the work units' });
  assert.equal(forks()[0].state, 'suspended');
  assert.match(forks()[0].suspended_reason, /part 3/);
  assert.equal(all('SELECT * FROM live_wus').length, 0);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
  await schedule(env);
  assert.equal(all('SELECT * FROM assignments').length, 1);   // a suspended fork gets nothing more
});

test('collected: our own error does not suspend the fork', async () => {
  const id = await oneAssignment();
  await collectedReq({ assignment: id, status: 'error', reason: 'the compare call to GitHub failed' });
  assert.equal(forks()[0].state, 'active');
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
});

// --- status ---------------------------------------------------------------------------------------------------

test('/status is public, cached, and holds no secrets or installation ids', async () => {
  const id = await oneAssignment();
  await progressReq(await oidc(), { assignment: id, event: 'started', R: 2 });
  const r = await worker.fetch(new Request('https://c.example/status'), env);
  assert.equal(r.status, 200);
  assert.equal(r.headers.get('Access-Control-Allow-Origin'), '*');
  assert.match(r.headers.get('Cache-Control'), /max-age=10/);
  const text = await r.text();
  const s = JSON.parse(text);
  assert.equal(s.campaign, 'C');
  assert.deepEqual(s.forks, [{ owner: 'alice', repo: 'alice/-K-NOT_THEORY', state: 'active', need: null }]);
  assert.equal(s.assignments[0].owner, 'alice');
  assert.deepEqual(s.assignments[0].wus, [0, 1, 2]);
  assert.equal(s.assignments[0].parts['2'].state, 'running');
  for (const secret of ['whsec', 'collector-secret', 'ghs_token', 'BEGIN PRIVATE KEY', 'installation', '12345']) {
    assert.ok(!text.includes(secret), `status contains ${secret}`);
  }
  assert.equal((await worker.fetch(new Request('https://c.example/status', { method: 'OPTIONS' }), env)).status, 204);
});

test('events never hold a token', async () => {
  await oneAssignment();
  assert.ok(!JSON.stringify(events()).includes('ghs_'));
});

test('unknown paths and methods are refused', async () => {
  assert.equal((await worker.fetch(new Request('https://c.example/nope', { method: 'POST' }), env)).status, 404);
  assert.equal((await worker.fetch(new Request('https://c.example/webhook'), env)).status, 404);
});

// --- the /admin control panel ----------------------------------------------------------------------------

const accessKey = await genKey();
const ACCESS_KID = 'access-kid-1';
const accessJwks = { keys: [{ ...(await subtle.exportKey('jwk', accessKey.publicKey)), kid: ACCESS_KID, alg: 'RS256' }] };
async function accessToken(over = {}, key = accessKey.privateKey) {
  const t = Math.floor(T0 / 1000);
  const claims = { iss: 'https://team.cloudflareaccess.com', aud: ['aud-tag'], email: 'op@example.org', iat: t - 10, exp: t + 600, ...over };
  const head = b64u(JSON.stringify({ alg: 'RS256', kid: ACCESS_KID }));
  const body = b64u(JSON.stringify(claims));
  const sig = await subtle.sign('RSASSA-PKCS1-v1_5', key, Buffer.from(`${head}.${body}`));
  return `${head}.${body}.${b64u(new Uint8Array(sig))}`;
}
function withAdmin() {
  resetAdminCaches();
  Object.assign(env, { ACCESS_TEAM: 'team', ACCESS_AUD: 'aud-tag', ADMIN_EMAILS: 'op@example.org' });
  const inner = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    const u = String(url);
    const reply = (obj, status = 200) => new Response(JSON.stringify(obj), { status });
    if (u === 'https://team.cloudflareaccess.com/cdn-cgi/access/certs') return reply(accessJwks);
    if (u === 'https://api.github.com/app') return reply({ name: 'PanDMONium', slug: 'pandmonium', permissions: { actions: 'write', metadata: 'read' }, events: ['workflow_run', 'workflow_job'] });
    if (u === 'https://api.github.com/app/hook/config') return reply({ url: `${CONTROLLER}/webhook`, content_type: 'json', secret: '********' });
    if (u.startsWith('https://api.github.com/app/hook/deliveries')) return reply([{ delivered_at: '2026-12-02T11:59:00Z', event: 'ping', status_code: 200, status: 'OK' }]);
    if (u.endsWith('/actions/workflows/vol-collect.yml') || u.endsWith('/actions/workflows/vol-run.yml')) return reply({ state: 'active' });
    if (u.endsWith('/actions/variables/VOL_APP_ID')) return reply({ value: '12345' });
    if (u.endsWith('/actions/variables/VOL_CONTROLLER_URL')) return reply({ value: CONTROLLER });
    return inner(url, init);
  };
}
async function adminReq(path, { token, method = 'GET', body, xadmin = true } = {}) {
  const headers = {};
  if (token !== null) headers['Cf-Access-Jwt-Assertion'] = token ?? await accessToken();
  if (xadmin) headers['X-Admin'] = '1';
  if (body) headers['Content-Type'] = 'application/json';
  return worker.fetch(new Request(CONTROLLER + path, { method, headers, body: body ? JSON.stringify(body) : undefined }), env, undefined);
}

test('admin: off without the Access settings', async () => {
  const r = await adminReq('/admin');
  assert.equal(r.status, 503);
});

test('admin: refused without a token, with a forged token, a wrong audience, an expired token, or an e-mail not on the list', async () => {
  withAdmin();
  assert.equal((await adminReq('/admin', { token: null })).status, 403);
  assert.equal((await adminReq('/admin', { token: await accessToken({}, otherKey.privateKey) })).status, 403);
  assert.equal((await adminReq('/admin', { token: await accessToken({ aud: ['other'] }) })).status, 403);
  assert.equal((await adminReq('/admin', { token: await accessToken({ exp: Math.floor(T0 / 1000) - 1 }) })).status, 403);
  assert.equal((await adminReq('/admin', { token: await accessToken({ email: 'eve@example.org' }) })).status, 403);
  assert.equal((await adminReq('/admin', { token: await accessToken({ iss: 'https://evil.cloudflareaccess.com' }) })).status, 403);
  const ok = await adminReq('/admin');
  assert.equal(ok.status, 200);
  assert.match(await ok.text(), /PanDMONium control/);
});

test('admin: the API needs the X-Admin header (no cross-site requests)', async () => {
  withAdmin();
  assert.equal((await adminReq('/admin/api/state', { xadmin: false })).status, 400);
  assert.equal((await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'schedule' }, xadmin: false })).status, 400);
});

test('admin: the self-check passes on a complete setup and names what is missing otherwise', async () => {
  withAdmin();
  gh.campaign.runner.min_commit = 'b'.repeat(40);
  await schedule(env, {});
  let { checks } = await (await adminReq('/admin/api/check')).json();
  const failed = checks.filter(c => c.ok === false).map(c => c.name);
  assert.deepEqual(failed, []);
  delete env.WEBHOOK_SECRET;
  env.DB.raw.exec('DROP TABLE jobs');
  ({ checks } = await (await adminReq('/admin/api/check')).json());
  assert.deepEqual(checks.filter(c => c.ok === false).map(c => c.name), ['Worker secrets', 'Database tables']);
  assert.match(checks.find(c => c.name === 'Database tables').detail, /jobs/);
});

test('admin: settings pause the cron, set its interval, and override the assignment size', async () => {
  withAdmin();
  await addFork(7, 'alice/-K-NOT_THEORY');
  let r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'settings', settings: { paused: true } } })).json();
  assert.equal(r.ok, true);
  assert.equal((await schedule(env, { cron: true })).skipped, 'paused');
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'settings', settings: { paused: false, interval_min: 60, assignment_wus: 2 } } });
  assert.equal((await schedule(env, { cron: true })).assigned, 1);
  assert.deepEqual(JSON.parse(all('SELECT wus FROM assignments')[0].wus), [0, 1]);
  assert.equal((await schedule(env, { cron: true })).skipped, 'interval');   // less than 60 minutes later
  r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'settings', settings: { interval_min: 2 } } })).json();
  assert.match(r.error, /interval/);
  assert.ok(events().some(e => e.kind === 'operator' && /op@example.org/.test(e.detail)));
});

test('admin: a manual dispatch serves one fork with the named open work units, past its budget', async () => {
  withAdmin();
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  env.DB.raw.exec("UPDATE forks SET budget_runs_per_day = 0 WHERE repo = 'bob/-K-NOT_THEORY'");
  const r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'dispatch', repo: 'bob/-K-NOT_THEORY', wus: '9,10' } })).json();
  assert.equal(r.assigned, 1);
  assert.deepEqual(all('SELECT repo, wus FROM assignments'), [{ repo: 'bob/-K-NOT_THEORY', wus: '[9,10]' }]);
  const again = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'dispatch', repo: 'bob/-K-NOT_THEORY' } })).json();
  assert.match(again.error, /nothing sent/);   // bob already has a live assignment
});

test('admin: cancel frees the work units; fork pause, resume and budget', async () => {
  withAdmin();
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const id = all('SELECT id FROM assignments')[0].id;
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'assignment', id, action: 'cancel' } });
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
  assert.equal(all('SELECT * FROM live_wus').length, 0);
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'fork', repo: 'alice/-K-NOT_THEORY', action: 'pause' } });
  assert.equal(forks()[0].state, 'paused');
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'fork', repo: 'alice/-K-NOT_THEORY', action: 'resume' } });
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'fork', repo: 'alice/-K-NOT_THEORY', action: 'budget', budget: 3 } });
  assert.deepEqual(all('SELECT state, budget_runs_per_day FROM forks'), [{ state: 'active', budget_runs_per_day: 3 }]);
});

test('the campaign setting swaps the campaign id in both URLs', () => {
  const e = { CAMPAIGN_URL: 'https://raw.x/b/campaigns/N36-pilot/campaign.json', STATUS_URL: 'https://raw.x/b/ledger/N36-pilot/status.json' };
  assert.deepEqual(campaignUrls(e, { campaign: 'N38' }), { campaignUrl: 'https://raw.x/b/campaigns/N38/campaign.json', statusUrl: 'https://raw.x/b/ledger/N38/status.json' });
  assert.deepEqual(campaignUrls(e, { campaign: '../x' }), { campaignUrl: e.CAMPAIGN_URL, statusUrl: e.STATUS_URL });
});

// --- volunteer and operator comforts ------------------------------------------------------------------------

function extraRoutes(routes) {
  const inner = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    for (const [re, f] of routes) { const m = re.exec(String(url)); if (m) return f(m, init); }
    return inner(url, init);
  };
}
const reply = (obj, status = 200) => new Response(JSON.stringify(obj), { status });

test('a fork older than min_commit gets no work and is marked needs_sync; after a sync it is active again', async () => {
  gh.campaign.runner.min_commit = 'c'.repeat(40);
  let cmp = 'behind';
  extraRoutes([[/\/compare\//, () => reply({ status: cmp })]]);
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env, {})).assigned, 0);
  assert.equal(forks()[0].state, 'needs_sync');
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.equal(st.forks[0].need, 'sync');
  assert.equal(events().filter(e => e.kind === 'needs_sync').length, 1);
  await schedule(env, {});
  assert.equal(events().filter(e => e.kind === 'needs_sync').length, 1);   // said once, not at every pass
  cmp = 'ahead';
  assert.equal((await schedule(env, {})).assigned, 1);
  assert.equal(forks()[0].state, 'active');
});

test('a dispatch refused because Actions are off is shown to the owner as need = actions', async () => {
  gh.dispatchStatus = 403;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  assert.match(forks()[0].suspended_reason, /Actions are off/);
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.equal(st.forks[0].need, 'actions');
});

test('alerts: posted to ALERT_WEBHOOK, at most one per kind in 15 minutes, the next one counts the held ones', async () => {
  const sent = [];
  env.ALERT_WEBHOOK = 'https://discord.example/hook';
  extraRoutes([[/^https:\/\/discord\.example\//, (m, init) => { sent.push(JSON.parse(init.body)); return new Response(null, { status: 204 }); }]]);
  let t = T0;
  env.CLOCK = () => t;
  gh.dispatchStatus = 500;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  await schedule(env, {});                          // two forks paused: one alert, one held
  assert.equal(sent.length, 1);
  assert.match(sent[0].content, /^PanDMONium paused: /);
  assert.equal(sent[0].text, sent[0].content);
  t += 16 * 60 * 1000;
  await alert(env, 'paused', 'carol/-K-NOT_THEORY: test');
  assert.equal(sent.length, 2);
  assert.match(sent[1].content, /and 1 more paused/);
  delete env.ALERT_WEBHOOK;
  assert.equal(await alert(env, 'error', 'x'), false);
});

test('pace: work units accepted in the last day and the hours left', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  env.DB.raw.exec(`UPDATE assignments SET state = 'done', finished = '${new Date(T0 - 3600e3).toISOString()}'`);
  gh.status.accepted = 8;
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.equal(st.totals.wus_per_day, 3);
  assert.equal(st.totals.eta_hours, Math.round(((32 - 8) / 3) * 24 * 10) / 10);
});

test('admin: fork health, pace, test alert, webhook deliveries and redelivery', async () => {
  withAdmin();
  const sent = [];
  env.ALERT_WEBHOOK = 'https://discord.example/hook';
  extraRoutes([
    [/^https:\/\/discord\.example\//, (m, init) => { sent.push(JSON.parse(init.body)); return new Response(null, { status: 204 }); }],
    [/\/app\/hook\/deliveries\?per_page=50$/, () => reply([{ id: 11, delivered_at: 'x', event: 'workflow_run', action: 'completed', status_code: 401, redelivery: false }])],
    [/\/app\/hook\/deliveries\/11\/attempts$/, () => reply({}, 202)],
  ]);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  env.DB.raw.exec(`UPDATE assignments SET state = 'done', finished = '${new Date(T0).toISOString()}', created = '${new Date(T0 - 1800e3).toISOString()}'`);
  const s = await (await adminReq('/admin/api/state')).json();
  assert.equal(s.forks[0].done7, 1);
  assert.equal(Math.round(s.forks[0].minutes7), 30);
  assert.equal(s.pace.wus_per_day, 3);
  const t = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'test-alert' } })).json();
  assert.equal(t.ok, true);
  assert.match(sent[0].content, /test alert from op@example.org/);
  const d = await (await adminReq('/admin/api/deliveries')).json();
  assert.equal(d.deliveries[0].code, 401);
  const r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'redeliver', id: 11 } })).json();
  assert.equal(r.ok, true);
  assert.match((await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'redeliver', id: '1/../x' } })).json()).error, /bad delivery/);
});
