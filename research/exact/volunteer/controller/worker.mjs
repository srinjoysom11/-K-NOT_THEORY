// The PanDMONium controller (FORKS.md, section 6): a Cloudflare Worker with a schedule and a D1 database.
//
// What it does. Volunteers fork the repository and install the GitHub App "PanDMONium" on their fork.
// The controller gives each fork a set of work units (an assignment), starts the fork's copy of
// vol-run.yml with that set as input, shows the live progress on the page, and starts vol-collect.yml
// in our repository when the run has ended.
//
// What it does not do. It never decides what is true. The results are verified and recorded by
// vol-collect.yml, from GitHub's artifact attestation. The state here is a schedule. If this worker
// were compromised, the worst case is wasted runs, not wrong results.
//
//   POST /webhook    GitHub App events (HMAC checked before anything is parsed)
//   POST /progress   live progress from a run (GitHub OIDC token checked)
//   POST /collected  the outcome from vol-collect.yml (bearer COLLECTOR_TOKEN)
//   GET  /status     public state for the page
//   cron             the scheduler (section 6.4)
//
// Settings: see wrangler.toml (plain values) and SETUP.md (secrets).

import { admin } from './admin.mjs';

const WORKFLOW_PATH = '.github/workflows/vol-run.yml';
const OIDC_ISSUER = 'https://token.actions.githubusercontent.com';
const JWKS_URL = `${OIDC_ISSUER}/.well-known/jwks`;
const AUDIENCE = 'knot-controller';
const API = 'https://api.github.com';
const LIVE = ['dispatched', 'running', 'collecting'];
const MAX_REQUESTS_PER_ASSIGNMENT = 600;
const MAX_BODY = 1024 * 1024;
const DONE_GRACE_MS = 10 * 60 * 1000;      // a work unit of an assignment done this recently is not given out again (see schedule())
const PAUSE_RETRY_MS = 6 * 3600 * 1000;    // a paused fork is tried again after this long
const JWKS_TTL_MS = 3600 * 1000;
const TOKEN_MARGIN_MS = 5 * 60 * 1000;
const ID_RE = /^[0-9a-f]{32}$/;
const REPO_RE = /^[A-Za-z0-9-]{1,39}\/[A-Za-z0-9._-]{1,100}$/;

// --- small helpers ---------------------------------------------------------------------------------

const now = env => (env.CLOCK ? env.CLOCK() : Date.now());
const iso = ms => new Date(ms).toISOString().replace(/\.\d+Z$/, 'Z');
const enc = new TextEncoder();
const dec = new TextDecoder();

function json(obj, status = 200, extra = {}) {
  return new Response(JSON.stringify(obj), { status, headers: { 'Content-Type': 'application/json', ...extra } });
}

function b64urlToBytes(s) {
  const b = atob(s.replace(/-/g, '+').replace(/_/g, '/').padEnd(Math.ceil(s.length / 4) * 4, '='));
  return Uint8Array.from(b, c => c.charCodeAt(0));
}
function bytesToB64url(bytes) {
  let s = '';
  for (const b of bytes) s += String.fromCharCode(b);
  return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}
const hex = bytes => [...bytes].map(b => b.toString(16).padStart(2, '0')).join('');
function hexToBytes(h) {
  if (!/^([0-9a-f]{2})+$/i.test(h)) return null;
  return Uint8Array.from(h.match(/../g), x => parseInt(x, 16));
}
function randomId() {
  return hex(crypto.getRandomValues(new Uint8Array(16)));
}

/** Constant-time equality of two strings: compare SHA-256 digests byte by byte without early exit. */
async function sameSecret(a, b) {
  const [x, y] = await Promise.all([a, b].map(async s => new Uint8Array(await crypto.subtle.digest('SHA-256', enc.encode(s)))));
  let d = 0;
  for (let i = 0; i < x.length; i++) d |= x[i] ^ y[i];
  return d === 0;
}

// --- the database ------------------------------------------------------------------------------------

const q = (env, sql, ...args) => env.DB.prepare(sql).bind(...args);
const one = (env, sql, ...args) => q(env, sql, ...args).first();
const rows = async (env, sql, ...args) => (await q(env, sql, ...args).all()).results || [];
const exec = (env, sql, ...args) => q(env, sql, ...args).run();

/** Add a line to the log shown on the page, and keep the last 1000. Never put a secret in detail. */
async function log(env, kind, detail) {
  await env.DB.batch([
    q(env, 'INSERT INTO events (t, kind, detail) VALUES (?, ?, ?)', iso(now(env)), kind, String(detail).slice(0, 300)),
    q(env, 'DELETE FROM events WHERE rowid <= (SELECT MAX(rowid) FROM events) - 1000'),
  ]);
  if (ALERT_KINDS.has(kind)) { try { await alert(env, kind, detail); } catch { /* an alert never stops the controller */ } }
}

// Alerts: the events the operator should hear about at once are posted to ALERT_WEBHOOK (a Discord
// or Slack incoming-webhook URL, kept as a secret). At most one alert per kind every 15 minutes; the
// next one says how many were held back, so a burst of expiries is one message, not fifty.
const ALERT_KINDS = new Set(['error', 'expired', 'paused', 'refused', 'needs_sync', 'campaign_done', 'test']);
const ALERT_GAP_MS = 15 * 60 * 1000;
export async function alert(env, kind, detail, force = false) {
  if (!env.ALERT_WEBHOOK || !/^https:\/\//.test(env.ALERT_WEBHOOK)) return false;
  const set = await getSettings(env);
  const last = Date.parse(set[`alert_at:${kind}`] || '');
  const held = Number(set[`alert_held:${kind}`] || 0);
  if (!force && Number.isFinite(last) && now(env) - last < ALERT_GAP_MS) { await setSetting(env, `alert_held:${kind}`, held + 1); return false; }
  const text = `PanDMONium ${kind}: ${String(detail).slice(0, 300)}` + (held ? ` (and ${held} more ${kind} since the last alert)` : '');
  // Discord reads "content", Slack reads "text"; each ignores the other field.
  const r = await fetch(env.ALERT_WEBHOOK, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ content: text, text }) });
  await setSetting(env, `alert_at:${kind}`, iso(now(env)));
  await setSetting(env, `alert_held:${kind}`, '');
  return r.ok;
}

// --- operator settings (set on the /admin page, kept in the settings table) ----------------------------

/** All settings as an object of strings. A missing table (old database) reads as no settings. */
export async function getSettings(env) {
  try { return Object.fromEntries((await rows(env, 'SELECT k, v FROM settings')).map(r => [r.k, r.v])); }
  catch { return {}; }
}
export async function setSetting(env, k, v) {
  if (v === null || v === undefined || v === '') await exec(env, 'DELETE FROM settings WHERE k = ?', k);
  else await exec(env, 'INSERT INTO settings (k, v) VALUES (?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v', k, String(v));
}
const CAMPAIGN_ID_RE = /^[A-Za-z0-9-]{1,40}$/;
/** The campaign and status URLs. The `campaign` setting replaces the campaign id in CAMPAIGN_URL and STATUS_URL. */
export function campaignUrls(env, settings) {
  const id = settings && CAMPAIGN_ID_RE.test(settings.campaign || '') ? settings.campaign : null;
  if (!id) return { campaignUrl: env.CAMPAIGN_URL, statusUrl: env.STATUS_URL };
  return {
    campaignUrl: String(env.CAMPAIGN_URL).replace(/\/campaigns\/[^/]+\/campaign\.json$/, `/campaigns/${id}/campaign.json`),
    statusUrl: String(env.STATUS_URL).replace(/\/ledger\/[^/]+\/status\.json$/, `/ledger/${id}/status.json`),
  };
}

// --- GitHub App authentication (section 6.5) -----------------------------------------------------------

let keyCache = { pem: '', key: null };
let tokenCache = new Map();         // installation id -> {token, exp}
let ownInstallation = null;
let jwksCache = { t: 0, keys: null };

/** Forget everything cached. For tests. */
export function resetCaches() {
  keyCache = { pem: '', key: null };
  tokenCache = new Map();
  ownInstallation = null;
  jwksCache = { t: 0, keys: null };
}

/** DER length field. */
function derLen(n) {
  if (n < 128) return [n];
  const bytes = [];
  for (let x = n; x > 0; x = Math.floor(x / 256)) bytes.unshift(x % 256);
  return [0x80 | bytes.length, ...bytes];
}

/** Wrap a PKCS#1 RSA private key (what GitHub gives, "BEGIN RSA PRIVATE KEY") as PKCS#8 (what WebCrypto imports). */
export function pkcs1ToPkcs8(pkcs1) {
  const version = [0x02, 0x01, 0x00];
  const rsaAlgorithm = [0x30, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01, 0x05, 0x00];
  const octets = [0x04, ...derLen(pkcs1.length), ...pkcs1];
  const inner = [...version, ...rsaAlgorithm, ...octets];
  return Uint8Array.from([0x30, ...derLen(inner.length), ...inner]);
}

async function privateKey(env) {
  const pem = String(env.APP_PRIVATE_KEY || '');
  if (keyCache.pem === pem && keyCache.key) return keyCache.key;
  const pkcs1 = pem.includes('BEGIN RSA PRIVATE KEY');
  if (!pkcs1 && !pem.includes('BEGIN PRIVATE KEY')) {
    throw new Error('APP_PRIVATE_KEY must be a PEM private key ("BEGIN PRIVATE KEY" or "BEGIN RSA PRIVATE KEY")');
  }
  let der = Uint8Array.from(atob(pem.replace(/-----[A-Z ]+-----/g, '').replace(/\s+/g, '')), c => c.charCodeAt(0));
  if (pkcs1) der = pkcs1ToPkcs8(der);
  const key = await crypto.subtle.importKey('pkcs8', der, { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256' }, false, ['sign']);
  keyCache = { pem, key };
  return key;
}

/** The App's own JWT: RS256 over {iat: now-60, exp: now+540, iss: APP_ID}. */
export async function appJwt(env) {
  const t = Math.floor(now(env) / 1000);
  const head = bytesToB64url(enc.encode(JSON.stringify({ alg: 'RS256', typ: 'JWT' })));
  const body = bytesToB64url(enc.encode(JSON.stringify({ iat: t - 60, exp: t + 540, iss: String(env.APP_ID) })));
  const sig = await crypto.subtle.sign('RSASSA-PKCS1-v1_5', await privateKey(env), enc.encode(`${head}.${body}`));
  return `${head}.${body}.${bytesToB64url(new Uint8Array(sig))}`;
}

/** One call to the GitHub API. Returns {status, data}. data is null for an empty or non-JSON answer. */
async function gh(method, path, token, body) {
  const r = await fetch(API + path, {
    method,
    headers: {
      Accept: 'application/vnd.github+json', Authorization: `Bearer ${token}`,
      'User-Agent': 'pandmonium-controller', 'X-GitHub-Api-Version': '2022-11-28',
      ...(body ? { 'Content-Type': 'application/json' } : {}),
    },
    body: body ? JSON.stringify(body) : undefined,
  });
  let data = null;
  try { data = await r.json(); } catch { /* empty body */ }
  return { status: r.status, data };
}

/** An installation token, cached until 5 minutes before it expires. */
async function installationToken(env, id) {
  const hit = tokenCache.get(id);
  if (hit && hit.exp - TOKEN_MARGIN_MS > now(env)) return hit.token;
  const r = await gh('POST', `/app/installations/${id}/access_tokens`, await appJwt(env));
  if (r.status !== 201 || !r.data?.token) throw new Error(`installation token for ${id}: status ${r.status}`);
  tokenCache.set(id, { token: r.data.token, exp: Date.parse(r.data.expires_at) });
  return r.data.token;
}

/** The installation of our own repository, looked up once. */
async function ownToken(env) {
  if (ownInstallation === null) {
    const r = await gh('GET', `/repos/${env.REPO}/installation`, await appJwt(env));
    if (r.status !== 200 || !r.data?.id) throw new Error(`the App is not installed on ${env.REPO}: status ${r.status}`);
    ownInstallation = r.data.id;
  }
  return installationToken(env, ownInstallation);
}

// --- webhook (section 6.3) -----------------------------------------------------------------------------

/** True when X-Hub-Signature-256 is the HMAC-SHA256 of the raw body under WEBHOOK_SECRET. */
async function signatureOk(env, header, raw) {
  const m = /^sha256=([0-9a-f]{64})$/i.exec(header || '');
  if (!m || !env.WEBHOOK_SECRET) return false;
  const key = await crypto.subtle.importKey('raw', enc.encode(env.WEBHOOK_SECRET), { name: 'HMAC', hash: 'SHA-256' }, false, ['verify']);
  return crypto.subtle.verify('HMAC', key, hexToBytes(m[1]), raw);   // constant time
}

/** Decide whether a repository may become a fork of ours. Returns {ok, why, info}. */
async function checkFork(env, installationId, fullName) {
  if (!REPO_RE.test(fullName || '')) return { ok: false, why: 'bad repository name' };
  const r = await gh('GET', `/repos/${fullName}`, await installationToken(env, installationId));
  if (r.status !== 200 || !r.data) return { ok: false, why: `cannot read it (status ${r.status})` };
  const d = r.data;
  if (d.fork !== true) return { ok: false, why: 'not a fork' };
  if (!d.parent || String(d.parent.full_name).toLowerCase() !== String(env.REPO).toLowerCase()) return { ok: false, why: 'not a fork of ' + env.REPO };
  if (d.private !== false) return { ok: false, why: 'not public' };
  return { ok: true, info: { repo: d.full_name, owner: d.owner?.login || d.full_name.split('/')[0], branch: d.default_branch || 'main' } };
}

/** Register the first acceptable fork among the repositories of one installation. */
async function registerInstallation(env, installationId, fullNames) {
  const t = iso(now(env));
  let chosen = (await one(env, 'SELECT repo FROM forks WHERE installation_id = ? AND state != ?', installationId, 'removed'))?.repo || null;
  for (const name of fullNames) {
    if (chosen) { await log(env, 'ignored', `${name}: the installation already serves ${chosen}`); continue; }
    const c = await checkFork(env, installationId, name);
    if (!c.ok) { await log(env, 'ignored', `${name}: ${c.why}`); continue; }
    const old = await one(env, 'SELECT installation_id, state FROM forks WHERE repo = ?', c.info.repo);
    const state = old && old.state === 'suspended' ? 'suspended' : 'active';   // a reinstall does not lift a suspension
    await env.DB.batch([
      q(env, 'DELETE FROM forks WHERE repo = ? AND installation_id != ?', c.info.repo, installationId),
      q(env, `INSERT INTO forks (installation_id, repo, owner, state, created, default_branch, updated) VALUES (?, ?, ?, ?, ?, ?, ?)
              ON CONFLICT(installation_id) DO UPDATE SET repo = excluded.repo, owner = excluded.owner, state = excluded.state,
              default_branch = excluded.default_branch, updated = excluded.updated`,
        installationId, c.info.repo, c.info.owner, state, t, c.info.branch, t),
    ]);
    await log(env, 'fork', `${c.info.repo} ${state === 'active' ? 'joined' : 'is suspended'}`);
    chosen = c.info.repo;
  }
}

/** The assignments of a fork that is leaving go back to the pool. */
async function releaseFork(env, repo, why) {
  for (const a of await rows(env, `SELECT id FROM assignments WHERE repo = ? AND state IN ('dispatched','running','collecting')`, repo)) {
    await finish(env, a.id, 'failed', { reason: why });
  }
}

/** Close an assignment and free its work units. */
async function finish(env, id, state, outcome) {
  await env.DB.batch([
    q(env, 'UPDATE assignments SET state = ?, outcome = ?, finished = ? WHERE id = ?', state, JSON.stringify(outcome || {}), iso(now(env)), id),
    q(env, 'DELETE FROM live_wus WHERE assignment = ?', id),
  ]);
}

async function onInstallation(env, p) {
  const id = p.installation?.id;
  if (!Number.isInteger(id)) return;
  if (p.action === 'deleted' || p.action === 'suspend') {
    const f = await one(env, 'SELECT repo FROM forks WHERE installation_id = ?', id);
    if (f) {
      await exec(env, `UPDATE forks SET state = 'removed', updated = ? WHERE installation_id = ? AND state != 'suspended'`, iso(now(env)), id);
      await releaseFork(env, f.repo, 'the App was removed');
      await log(env, 'fork', `${f.repo} left`);
    }
  } else if (p.action === 'created' || p.action === 'unsuspend') {
    await registerInstallation(env, id, (p.repositories || []).map(r => r.full_name));
  }
}

async function onInstallationRepositories(env, p) {
  const id = p.installation?.id;
  if (!Number.isInteger(id)) return;
  for (const r of p.repositories_removed || []) {
    const f = await one(env, 'SELECT repo FROM forks WHERE installation_id = ? AND repo = ?', id, r.full_name);
    if (f) {
      await exec(env, `UPDATE forks SET state = 'removed', updated = ? WHERE installation_id = ? AND state != 'suspended'`, iso(now(env)), id);
      await releaseFork(env, f.repo, 'the repository was removed from the App');
      await log(env, 'fork', `${f.repo} left`);
    }
  }
  if ((p.repositories_added || []).length) await registerInstallation(env, id, p.repositories_added.map(r => r.full_name));
}

/** Find the live assignment that a workflow run belongs to, by its run name "knot <id>" and its repository. */
async function assignmentOfRun(env, run, repoFull) {
  const m = /^knot ([0-9a-f]{32})$/.exec(String(run.display_title || run.run_name || ''));
  if (!m) return null;
  const a = await one(env, 'SELECT * FROM assignments WHERE id = ?', m[1]);
  if (!a || String(a.repo).toLowerCase() !== String(repoFull).toLowerCase()) return null;
  return a;
}

async function onWorkflowRun(env, p, ctx) {
  const run = p.workflow_run;
  const repoFull = p.repository?.full_name || run?.repository?.full_name;
  if (!run || String(run.path || '').split('@')[0] !== WORKFLOW_PATH) return;
  const a = await assignmentOfRun(env, run, repoFull);
  if (!a || !LIVE.includes(a.state) || !Number.isInteger(run.id)) return;
  if (a.state === 'collecting') return;
  await exec(env, 'UPDATE assignments SET run_id = ? WHERE id = ?', run.id, a.id);
  if (p.action === 'in_progress') {
    await exec(env, `UPDATE assignments SET state = 'running' WHERE id = ? AND state = 'dispatched'`, a.id);
  } else if (p.action === 'completed') {
    if (run.conclusion === 'cancelled' || run.conclusion === 'skipped') {
      await finish(env, a.id, 'failed', { reason: `run ${run.conclusion}` });
      await log(env, 'run', `${a.repo}: run ${run.conclusion}`);
    } else {
      await exec(env, `UPDATE assignments SET state = 'collecting' WHERE id = ?`, a.id);
      const r = await gh('POST', `/repos/${env.REPO}/actions/workflows/vol-collect.yml/dispatches`, await ownToken(env),
        { ref: 'main', inputs: { fork: a.repo, run_id: String(run.id), assignment: a.id } });
      if (r.status !== 204) {
        await finish(env, a.id, 'failed', { reason: `collect dispatch status ${r.status}` });
        await log(env, 'error', `could not start vol-collect for ${a.repo} (status ${r.status})`);
      } else {
        await log(env, 'run', `${a.repo}: run ${run.id} ended (${run.conclusion}), collecting`);
      }
    }
    if (ctx?.waitUntil) ctx.waitUntil(schedule(env));
  }
}

async function onWorkflowJob(env, p) {
  const job = p.workflow_job;
  const repoFull = p.repository?.full_name;
  if (!job || !Number.isInteger(job.id) || !Number.isInteger(job.run_id) || !repoFull) return;
  const a = await one(env, `SELECT id FROM assignments WHERE lower(repo) = lower(?) AND run_id = ?`, repoFull, job.run_id)
    || await one(env, `SELECT id FROM assignments WHERE lower(repo) = lower(?) AND run_id IS NULL AND state IN ('dispatched','running') ORDER BY created DESC`, repoFull);
  if (!a) return;
  const status = ['queued', 'in_progress', 'completed'].includes(job.status) ? job.status : 'queued';
  await exec(env, `INSERT INTO jobs (assignment, job_id, status) VALUES (?, ?, ?)
                   ON CONFLICT(assignment, job_id) DO UPDATE SET status = excluded.status`, a.id, job.id, status);
}

async function webhook(request, env, ctx) {
  const raw = new Uint8Array(await request.arrayBuffer());
  if (raw.length > MAX_BODY) return json({ error: 'too large' }, 413);
  if (!(await signatureOk(env, request.headers.get('X-Hub-Signature-256'), raw))) return json({ error: 'bad signature' }, 401);
  let p;
  try { p = JSON.parse(dec.decode(raw)); } catch { return json({ error: 'bad json' }, 400); }
  const event = request.headers.get('X-GitHub-Event');
  try { await setSetting(env, 'last_webhook', `${iso(now(env))} ${String(event).slice(0, 40)}`); } catch { /* old database */ }
  if (event === 'installation') await onInstallation(env, p);
  else if (event === 'installation_repositories') await onInstallationRepositories(env, p);
  else if (event === 'workflow_run') await onWorkflowRun(env, p, ctx);
  else if (event === 'workflow_job') await onWorkflowJob(env, p);
  return json({ ok: true });
}

// --- progress (section 4.5, 6.3) -------------------------------------------------------------------------

async function jwks(env, force) {
  if (!force && jwksCache.keys && now(env) - jwksCache.t < JWKS_TTL_MS) return jwksCache.keys;
  const r = await fetch(JWKS_URL, { headers: { 'User-Agent': 'pandmonium-controller' } });
  if (!r.ok) throw new Error(`jwks status ${r.status}`);
  jwksCache = { t: now(env), keys: (await r.json()).keys || [] };
  return jwksCache.keys;
}

/** Verify a GitHub Actions OIDC token. Returns the claims, or null if anything is wrong. */
export async function verifyOidc(env, token) {
  const parts = String(token || '').split('.');
  if (parts.length !== 3) return null;
  let head, claims;
  try {
    head = JSON.parse(dec.decode(b64urlToBytes(parts[0])));
    claims = JSON.parse(dec.decode(b64urlToBytes(parts[1])));
  } catch { return null; }
  if (head.alg !== 'RS256' || typeof head.kid !== 'string') return null;
  let jwk = (await jwks(env, false)).find(k => k.kid === head.kid);
  if (!jwk) jwk = (await jwks(env, true)).find(k => k.kid === head.kid);   // GitHub rotates keys
  if (!jwk) return null;
  const key = await crypto.subtle.importKey('jwk', { kty: jwk.kty, n: jwk.n, e: jwk.e, alg: 'RS256', ext: true },
    { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256' }, false, ['verify']);
  const ok = await crypto.subtle.verify('RSASSA-PKCS1-v1_5', key, b64urlToBytes(parts[2]), enc.encode(`${parts[0]}.${parts[1]}`));
  if (!ok) return null;
  const t = Math.floor(now(env) / 1000);
  const aud = Array.isArray(claims.aud) ? claims.aud : [claims.aud];
  if (claims.iss !== OIDC_ISSUER || !aud.includes(AUDIENCE)) return null;
  if (!Number.isFinite(claims.exp) || claims.exp <= t) return null;
  if (Number.isFinite(claims.nbf) && claims.nbf > t + 60) return null;
  return claims;
}

async function progress(request, env) {
  const m = /^Bearer (\S+)$/.exec(request.headers.get('Authorization') || '');
  if (!m) return json({ error: 'no token' }, 401);
  let claims = null;
  try { claims = await verifyOidc(env, m[1]); } catch { claims = null; }
  if (!claims) return json({ error: 'bad token' }, 401);
  const text = await request.text();
  if (text.length > 4096) return json({ error: 'too large' }, 413);
  let b;
  try { b = JSON.parse(text); } catch { return json({ error: 'bad json' }, 400); }
  if (!b || !ID_RE.test(String(b.assignment))) return json({ error: 'bad assignment' }, 400);
  const a = await one(env, 'SELECT * FROM assignments WHERE id = ?', b.assignment);
  if (!a) return json({ error: 'unknown assignment' }, 404);
  const repo = String(claims.repository || '').toLowerCase();
  const ref = String(claims.workflow_ref || '').toLowerCase();
  if (repo !== String(a.repo).toLowerCase()) return json({ error: 'wrong repository' }, 403);
  if (!ref.startsWith(`${repo}/${WORKFLOW_PATH}@`)) return json({ error: 'wrong workflow' }, 403);
  if (claims.runner_environment !== 'github-hosted') return json({ error: 'runner is not github-hosted' }, 403);
  if (!LIVE.includes(a.state)) return json({ error: 'assignment is not live' }, 409);
  const used = await exec(env, 'UPDATE assignments SET requests = requests + 1 WHERE id = ? AND requests < ?', a.id, MAX_REQUESTS_PER_ASSIGNMENT);
  if (!used.meta?.changes) return json({ error: 'rate limit' }, 429);

  const t = iso(now(env));
  const R = b.R;
  const num = x => (typeof x === 'number' && Number.isFinite(x) && x >= 0 ? x : null);
  if (b.event === 'built') {
    await exec(env, `UPDATE assignments SET state = 'running' WHERE id = ? AND state = 'dispatched'`, a.id);
  } else if (['started', 'done', 'failed'].includes(b.event) && Number.isInteger(R)) {
    const state = b.event === 'started' ? 'running' : b.event;
    await exec(env, 'UPDATE progress SET state = ?, seconds = COALESCE(?, seconds), nodes = COALESCE(?, nodes), updated = ? WHERE assignment = ? AND R = ?',
      state, num(b.seconds), num(b.nodes), t, a.id, R);
  } else if (b.event !== 'finished') {
    return json({ error: 'bad event' }, 400);
  }
  return json({ ok: true });
}

// --- collected (section 6.3) -----------------------------------------------------------------------------

async function collected(request, env, ctx) {
  const m = /^Bearer (\S+)$/.exec(request.headers.get('Authorization') || '');
  if (!m || !env.COLLECTOR_TOKEN || !(await sameSecret(m[1], env.COLLECTOR_TOKEN))) return json({ error: 'unauthorized' }, 401);
  let b;
  try { b = JSON.parse(await request.text()); } catch { return json({ error: 'bad json' }, 400); }
  if (!b || !ID_RE.test(String(b.assignment))) return json({ error: 'bad assignment' }, 400);
  const a = await one(env, 'SELECT * FROM assignments WHERE id = ?', b.assignment);
  if (!a) return json({ error: 'unknown assignment' }, 404);
  if (!LIVE.includes(a.state)) return json({ ok: true, ignored: `assignment is ${a.state}` });
  const list = x => (Array.isArray(x) ? x.filter(Number.isInteger) : []);
  const outcome = { status: b.status, reason: String(b.reason || '').slice(0, 300),
    wus_accepted: list(b.wus_accepted), wus_unfinished: list(b.wus_unfinished), wus_disputed: list(b.wus_disputed) };
  if (b.status === 'accepted') {
    await finish(env, a.id, 'done', outcome);
    await log(env, 'collected', `${a.repo}: ${outcome.wus_accepted.length} work unit(s) recorded, ${outcome.wus_unfinished.length} unfinished`);
  } else if (b.status === 'refused') {
    // A refused result is the fork's fault: no more work for it, and its work units return to the pool.
    await finish(env, a.id, 'failed', outcome);
    await exec(env, `UPDATE forks SET state = 'suspended', suspended_reason = ?, updated = ? WHERE lower(repo) = lower(?)`,
      outcome.reason || 'result refused', iso(now(env)), a.repo);
    await log(env, 'refused', `${a.repo}: ${outcome.reason}`);
  } else {
    // Our own failure (or no result at all). The fork is not blamed; its work units return to the pool.
    await finish(env, a.id, 'failed', outcome);
    await log(env, 'error', `${a.repo}: collection failed (${outcome.reason})`);
  }
  if (ctx?.waitUntil) ctx.waitUntil(schedule(env));
  return json({ ok: true });
}

// --- status (section 6.3) ----------------------------------------------------------------------------------

async function status(env) {
  const forks = await rows(env, `SELECT owner, repo, state, suspended_reason FROM forks WHERE state != 'removed' ORDER BY owner`);
  const cut = iso(now(env) - 24 * 3600 * 1000);
  const as = await rows(env, `SELECT id, repo, wus, state, created, deadline FROM assignments
                              WHERE state IN ('dispatched','running','collecting') OR created > ? ORDER BY created DESC LIMIT 40`, cut);
  const out = [];
  for (const a of as) {
    const parts = {};
    for (const p of await rows(env, 'SELECT R, state, seconds, nodes FROM progress WHERE assignment = ? ORDER BY R', a.id)) {
      parts[p.R] = { state: p.state, seconds: p.seconds, nodes: p.nodes };
    }
    const jobs = { queued: 0, in_progress: 0, completed: 0 };
    for (const j of await rows(env, 'SELECT status, COUNT(*) AS n FROM jobs WHERE assignment = ? GROUP BY status', a.id)) jobs[j.status] = j.n;
    out.push({ id: a.id, owner: a.repo.split('/')[0], wus: JSON.parse(a.wus), state: a.state, created: a.created, deadline: a.deadline, parts, jobs });
  }
  const events = (await rows(env, 'SELECT t, kind, detail FROM events ORDER BY rowid DESC LIMIT 40'));
  let campaign = null, progressTotals = null;
  const set = await getSettings(env);
  try {
    const s = await (await fetch(campaignUrls(env, set).statusUrl)).json();
    campaign = s.campaign || null;
    progressTotals = { n_wus: s.n_wus, accepted: s.accepted };
  } catch { /* the page shows the campaign progress from its own copy of status.json */ }
  const live = out.filter(a => LIVE.includes(a.state));
  const count = st => out.reduce((n, a) => n + Object.values(a.parts).filter(p => p.state === st).length, 0);
  return {
    campaign,
    forks: forks.map(f => ({ owner: f.owner, repo: f.repo, state: f.state, need: needOf(f) })),
    assignments: out,
    events,
    totals: {
      forks: forks.length, active_forks: forks.filter(f => f.state === 'active').length,
      live_assignments: live.length,
      parts_running: live.reduce((n, a) => n + Object.values(a.parts).filter(p => p.state === 'running').length, 0),
      parts_done: count('done'), campaign: progressTotals,
      ...(await pace(env, progressTotals)),
      every_min: Math.max(5, Number(set.interval_min) || 30), paused: set.paused === '1',
    },
  };
}

/** What a fork's owner must do before it gets work: 'sync' (the fork is older than min_commit),
 *  'actions' (Actions are off in the fork), or null.  Shown to the owner on the page. */
function needOf(f) {
  if (f.state === 'needs_sync') return 'sync';
  if (f.state === 'paused' && /actions/i.test(f.suspended_reason || '')) return 'actions';
  return null;
}

/** Work units accepted in the last 24 hours, and the hours left at that pace (null if none). */
async function pace(env, totals) {
  const r = await one(env, `SELECT COALESCE(SUM(json_array_length(wus)), 0) AS n FROM assignments WHERE state = 'done' AND finished > ?`,
    iso(now(env) - 24 * 3600 * 1000));
  const perDay = r?.n || 0;
  const left = totals && Number.isFinite(totals.n_wus) ? Math.max(0, totals.n_wus - (totals.accepted || 0)) : null;
  return { wus_per_day: perDay, eta_hours: perDay && left !== null ? Math.round((left / perDay) * 24 * 10) / 10 : null };
}

/** Is the fork's default branch at or after min_commit?  true, false, or null (could not tell). */
async function forkCurrent(env, f, minCommit) {
  if (!/^[0-9a-f]{40}$/.test(minCommit || '')) return true;
  try {
    const r = await gh('GET', `/repos/${f.repo}/compare/${minCommit}...${encodeURIComponent(f.default_branch || 'main')}`, await installationToken(env, f.installation_id));
    if (r.status !== 200) return null;
    return r.data?.status === 'ahead' || r.data?.status === 'identical';
  } catch { return null; }
}

// --- scheduling (section 6.4) -------------------------------------------------------------------------------

async function getJson(url) {
  const r = await fetch(url, { headers: { 'User-Agent': 'pandmonium-controller' } });
  if (!r.ok) throw new Error(`${url}: status ${r.status}`);
  return r.json();
}

function partsOf(c, wus) {
  const out = [];
  for (const w of wus) for (let R = w * c.wu_size; R < Math.min(c.M, (w + 1) * c.wu_size); R++) out.push(R);
  return out;
}

/**
 * Give work to the forks that have none.  Safe to run twice at the same time: a work unit can only be
 * live twice (primary key of live_wus, inserted in the same batch as the assignment) and a fork can
 * only hold one live assignment (unique index). A failed batch means "someone else was faster": skip.
 * A work unit of an assignment that finished less than 10 minutes ago is not given out again, because
 * the published status.json can lag behind the ledger by a few minutes and would still list it as open.
 */
export async function schedule(env, opts = {}) {
  const set = await getSettings(env);
  const t = now(env);
  // From the cron: nothing while the operator has paused the scheduler, or before the interval has passed.
  if (opts.cron) {
    if (set.paused === '1') return { assigned: 0, skipped: 'paused' };
    const every = Math.max(5, Number(set.interval_min) || 30);
    const last = Date.parse(String(set.last_pass || '').split(' ')[0]);
    if (Number.isFinite(last) && t - last < every * 60 * 1000 - 30 * 1000) return { assigned: 0, skipped: 'interval' };
  }
  try { await setSetting(env, 'last_pass', `${iso(t)} ${opts.cron ? 'cron' : 'manual'}`); } catch { /* old database */ }
  const { campaignUrl, statusUrl } = campaignUrls(env, set);
  let c, st;
  try { [c, st] = await Promise.all([getJson(campaignUrl), getJson(statusUrl)]); }
  catch (e) { await log(env, 'error', `scheduler: ${e.message}`); return { assigned: 0, error: e.message }; }
  if (Array.isArray(st.need0) && !st.need0.length && !(st.need1 || []).length && !set[`done_alerted:${c.id}`]) {
    await setSetting(env, `done_alerted:${c.id}`, iso(t));
    await log(env, 'campaign_done', `campaign ${c.id} has every work unit settled (${st.accepted} accepted)`);
  }
  if (!c.runner || !Array.isArray(st.need0)) { await log(env, 'error', 'scheduler: the campaign has no runner block'); return { assigned: 0, error: 'no runner block' }; }
  // The operator may override the size of an assignment and its deadline (the campaign gives the defaults).
  const r = { ...c.runner };
  if (Number(set.assignment_wus) >= 1) r.assignment_wus = Math.floor(Number(set.assignment_wus));
  if (Number(set.deadline_hours) > 0) r.deadline_hours = Number(set.deadline_hours);

  // 3. Expire assignments past their deadline; cancel the run if there is one.
  for (const a of await rows(env, `SELECT id, repo, run_id FROM assignments WHERE state IN ('dispatched','running','collecting') AND deadline < ?`, iso(t))) {
    await finish(env, a.id, 'expired', { reason: 'deadline passed' });
    await log(env, 'expired', `${a.repo}: assignment ${a.id.slice(0, 8)} passed its deadline`);
    if (a.run_id) {
      try {
        const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
        if (f) await gh('POST', `/repos/${a.repo}/actions/runs/${a.run_id}/cancel`, await installationToken(env, f.installation_id));
      } catch { /* the run may be gone already */ }
    }
  }
  // A paused fork (for example Actions were off) is tried again after a while.
  await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE state = 'paused' AND updated < ?`, iso(t), iso(t - PAUSE_RETRY_MS));

  // 4. Forks without a live assignment and under their daily budget, least recently served first.
  const forks = await rows(env, `
    SELECT f.installation_id, f.repo, f.state, f.default_branch, f.budget_runs_per_day,
           (SELECT MAX(created) FROM assignments a WHERE a.repo = f.repo) AS last_served,
           (SELECT COUNT(*) FROM assignments a WHERE a.repo = f.repo AND a.created > ?) AS runs_today
    FROM forks f
    WHERE f.state IN ('active', 'needs_sync')
      AND NOT EXISTS (SELECT 1 FROM assignments a WHERE a.repo = f.repo AND a.state IN ('dispatched','running','collecting'))
    ORDER BY last_served IS NOT NULL, last_served, f.installation_id`, iso(t - 24 * 3600 * 1000));
  let assigned = 0;
  for (const f of forks) {
    // A manual dispatch (opts.only) serves one fork and ignores its daily budget.
    if (opts.only) { if (f.repo.toLowerCase() !== String(opts.only).toLowerCase()) continue; }
    else if (f.runs_today >= f.budget_runs_per_day) continue;
    // A fork older than min_commit would run a workflow that vol-collect refuses: ask its owner to sync it
    // (the page shows a "Sync fork" link), and check again at every pass.
    const cur = await forkCurrent(env, f, r.min_commit);
    if (cur === false) {
      if (f.state !== 'needs_sync') {
        await exec(env, `UPDATE forks SET state = 'needs_sync', suspended_reason = ?, updated = ? WHERE installation_id = ?`,
          'older than min_commit: press "Sync fork" on GitHub', iso(now(env)), f.installation_id);
        await log(env, 'needs_sync', `${f.repo}: the fork is older than the trusted workflow; its owner must sync it`);
      }
      continue;
    }
    if (f.state === 'needs_sync') {
      if (cur !== true) continue;
      await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?`, iso(now(env)), f.installation_id);
      await log(env, 'fork', `${f.repo} is synced and active again`);
    }
    let made = null;
    for (let attempt = 0; attempt < 3 && !made; attempt++) {
      const taken = new Set((await rows(env, 'SELECT wu FROM live_wus WHERE campaign = ?', c.id)).map(x => x.wu));
      for (const a of await rows(env, `SELECT wus FROM assignments WHERE campaign = ? AND state = 'done' AND finished >= ?`, c.id, iso(now(env) - DONE_GRACE_MS))) {
        for (const w of JSON.parse(a.wus)) taken.add(w);
      }
      let wus = st.need0.filter(w => !taken.has(w)).sort((x, y) => x - y);
      // A manual dispatch may name the work units; only open, free ones are given.
      if (Array.isArray(opts.wus) && opts.wus.length) { const want = new Set(opts.wus); wus = wus.filter(w => want.has(w)); }
      wus = wus.slice(0, r.assignment_wus);
      if (!wus.length) break;
      const id = randomId();
      const created = iso(now(env));
      try {
        await env.DB.batch([
          q(env, `INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline, attempts, requests) VALUES (?, ?, ?, ?, 'dispatched', ?, ?, 1, 0)`,
            id, c.id, f.repo, JSON.stringify(wus), created, iso(now(env) + r.deadline_hours * 3600 * 1000)),
          ...wus.map(w => q(env, 'INSERT INTO live_wus (campaign, wu, assignment) VALUES (?, ?, ?)', c.id, w, id)),
          ...partsOf(c, wus).map(R => q(env, `INSERT INTO progress (assignment, R, state, updated) VALUES (?, ?, 'pending', ?)`, id, R, created)),
        ]);
        made = { id, wus };
      } catch { /* a work unit or the fork was taken by another pass: read the table again, or skip */ }
    }
    if (!made) continue;
    let res;
    try {
      res = await gh('POST', `/repos/${f.repo}/actions/workflows/vol-run.yml/dispatches`, await installationToken(env, f.installation_id),
        { ref: f.default_branch || 'main', inputs: { assignment: made.id, campaign: c.id, wus: made.wus.join(','), controller: env.CONTROLLER_URL } });
    } catch (e) { res = { status: 0, data: { message: e.message } }; }
    if (res.status === 204) {
      assigned++;
      await log(env, 'dispatch', `${f.repo}: work units ${made.wus.join(',')}`);
    } else {
      const msg = String(res.data?.message || '');
      const why = /disabled|not enabled/i.test(msg) || res.status === 404
        ? `Actions are off in the fork (status ${res.status}): enable them on its Actions tab`
        : `dispatch failed (status ${res.status}${msg ? ': ' + msg.slice(0, 100) : ''})`;
      await finish(env, made.id, 'failed', { reason: why });
      await exec(env, `UPDATE forks SET state = 'paused', suspended_reason = ?, updated = ? WHERE installation_id = ?`, why, iso(now(env)), f.installation_id);
      await log(env, 'paused', `${f.repo}: ${why}`);
    }
  }
  return { assigned };
}

// The helpers that the /admin routes (admin.mjs) use.
const H = { gh, appJwt, installationToken, ownToken, checkFork, finish, log, rows, one, exec, iso, now, json, schedule,
  getSettings, setSetting, campaignUrls, getJson, CAMPAIGN_ID_RE, LIVE, alert, forkCurrent };

// --- entry points -------------------------------------------------------------------------------------------

const CORS = { 'Access-Control-Allow-Origin': '*', 'Access-Control-Allow-Methods': 'GET, OPTIONS', 'Access-Control-Allow-Headers': 'Content-Type' };

export default {
  async fetch(request, env, ctx) {
    const { pathname } = new URL(request.url);
    try {
      if (request.method === 'OPTIONS') return new Response(null, { status: 204, headers: CORS });
      if (pathname === '/admin' || pathname.startsWith('/admin/')) return await admin(request, env, H);
      if (pathname === '/status' && request.method === 'GET') {
        return json(await status(env), 200, { ...CORS, 'Cache-Control': 'public, max-age=10' });
      }
      if (request.method !== 'POST') return json({ error: 'not found' }, 404);
      if (pathname === '/webhook') return await webhook(request, env, ctx);
      if (pathname === '/progress') return await progress(request, env);
      if (pathname === '/collected') return await collected(request, env, ctx);
      return json({ error: 'not found' }, 404);
    } catch (e) {
      console.error('controller error:', e && e.message);   // the message never holds a token
      return json({ error: 'internal error' }, 500);
    }
  },
  async scheduled(_event, env, ctx) {
    ctx.waitUntil(schedule(env, { cron: true }));
  },
};
