const DEFAULT_SOURCE =
  'https://raw.githubusercontent.com/srinjoysom11/-K-NOT_THEORY/vol/ledger/research/exact/volunteer';
const LEASE_MS = 5 * 60 * 1000;
const COMPLETED_LEASE_MS = 60 * 60 * 1000;
const ACCOUNT_RE = /^[a-z0-9-]{1,39}$/;
const CAMPAIGN_RE = /^[A-Za-z0-9-]{1,40}$/;
const CLIENT_RE = /^[A-Za-z0-9_-]{16,100}$/;
const TOKEN_RE = /^[A-Za-z0-9_-]{32,100}$/;

const json = (body, status = 200) => new Response(JSON.stringify(body), {
  status, headers: { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store' },
});
const bearer = request => /^Bearer (.+)$/.exec(request.headers.get('Authorization') || '')?.[1] || '';
const randomToken = () => {
  const bytes = crypto.getRandomValues(new Uint8Array(32));
  return Array.from(bytes, b => b.toString(16).padStart(2, '0')).join('');
};
async function digest(value) {
  const bytes = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(value));
  return Array.from(new Uint8Array(bytes), b => b.toString(16).padStart(2, '0')).join('');
}

/**
 * Select one assignment from an authoritative ledger status.
 * The first-result phase is a hard gate, not a preference: a need1 WU is eligible only when
 * status.need0 is empty, even when every need0 WU currently has a live lease.
 */
export function selectWorkUnit(status, leases, identity, requestedWu = null, { firstPassOnly = false } = {}) {
  if (firstPassOnly && !(status.need0 || []).length) return null;
  const live = new Set(leases.map(lease => Number(lease.wu)));
  const need0 = [...new Set(status.need0 || [])]
    .filter(wu => Number.isInteger(wu) && !live.has(wu));
  if (need0.length) {
    if (requestedWu !== null) return need0.includes(requestedWu) ? requestedWu : null;
    return need0[0];
  }
  if ((status.need0 || []).length) return null;

  const need1 = (status.need1 || [])
    .filter(entry => Array.isArray(entry) && Number.isInteger(entry[0]) &&
      typeof entry[1] === 'string' &&
      entry[1].toLowerCase() !== String(identity || '').toLowerCase() &&
      !live.has(entry[0]));
  if (requestedWu !== null) return need1.some(entry => entry[0] === requestedWu) ? requestedWu : null;
  return need1.length ? need1[0][0] : null;
}

export class VolunteerCoordinator {
  constructor(ctx, env) {
    this.ctx = ctx;
    this.env = env;
    const sql = ctx.storage.sql;
    sql.exec(`CREATE TABLE IF NOT EXISTS leases (
      lease_id TEXT PRIMARY KEY, token_hash TEXT NOT NULL, campaign TEXT NOT NULL,
      wu INTEGER NOT NULL, phase TEXT NOT NULL, identity TEXT, label TEXT NOT NULL,
      client_id TEXT NOT NULL, started INTEGER NOT NULL, expires INTEGER NOT NULL,
      completed INTEGER NOT NULL DEFAULT 0, progress INTEGER NOT NULL DEFAULT 0,
      total INTEGER NOT NULL DEFAULT 0, part INTEGER, UNIQUE(campaign, wu)
    )`);
    sql.exec(`CREATE TABLE IF NOT EXISTS sessions (
      session_id TEXT PRIMARY KEY, campaign TEXT NOT NULL, label TEXT NOT NULL,
      started INTEGER NOT NULL, ended INTEGER, wus_done INTEGER NOT NULL DEFAULT 0,
      parts_done INTEGER NOT NULL DEFAULT 0
    )`);
    sql.exec(`CREATE TABLE IF NOT EXISTS actions (
      run_id TEXT NOT NULL, job TEXT NOT NULL, campaign TEXT NOT NULL,
      status TEXT NOT NULL, wu INTEGER, part INTEGER, parts_total INTEGER,
      started INTEGER NOT NULL, updated INTEGER NOT NULL,
      PRIMARY KEY(run_id, job)
    )`);
    sql.exec(`CREATE TABLE IF NOT EXISTS action_history (
      id INTEGER PRIMARY KEY AUTOINCREMENT, run_id TEXT NOT NULL, job TEXT NOT NULL,
      campaign TEXT NOT NULL, status TEXT NOT NULL, wu INTEGER, part INTEGER, parts_total INTEGER,
      started INTEGER NOT NULL, ended INTEGER NOT NULL
    )`);
    try {
      sql.exec('ALTER TABLE action_history ADD COLUMN parts_total INTEGER');
    } catch (error) {
      if (!String(error.message || error).includes('duplicate column name')) throw error;
    }
  }

  all(sql, ...args) {
    return this.ctx.storage.sql.exec(sql, ...args).toArray();
  }

  one(sql, ...args) {
    return this.all(sql, ...args)[0] || null;
  }

  campaignId(url) {
    const parts = url.pathname.split('/').filter(Boolean);
    const id = parts[0];
    return CAMPAIGN_RE.test(id || '') ? id : null;
  }

  async fetchSource(campaign) {
    const base = String(this.env.SOURCE_BASE_URL || DEFAULT_SOURCE).replace(/\/+$/, '');
    const [campaignResponse, statusResponse] = await Promise.all([
      fetch(`${base}/campaigns/${encodeURIComponent(campaign)}/campaign.json`, { cache: 'no-store' }),
      fetch(`${base}/ledger/${encodeURIComponent(campaign)}/status.json`, { cache: 'no-store' }),
    ]);
    if (!campaignResponse.ok || !statusResponse.ok) throw new Error('campaign status unavailable');
    const [definition, status] = await Promise.all([campaignResponse.json(), statusResponse.json()]);
    if (definition.id !== campaign || status.campaign !== campaign ||
        !Array.isArray(status.need0) || !Array.isArray(status.need1)) {
      throw new Error('campaign status is invalid');
    }
    return { definition, status };
  }

  async identify(request, clientId) {
    const authorization = bearer(request);
    if (authorization && this.env.ACTIONS_TOKEN && authorization === this.env.ACTIONS_TOKEN) {
      return { identity: 'github-actions[bot]', label: 'GitHub Actions',
        clientId: `actions-${clientId}`, actions: true };
    }
    if (authorization) {
      try {
        const response = await fetch('https://api.github.com/user', {
          headers: {
            Authorization: `Bearer ${authorization}`,
            Accept: 'application/vnd.github+json',
            'User-Agent': 'knot-volunteer-coordinator',
          },
        });
        if (response.ok) {
          const user = await response.json();
          const login = String(user.login || '');
          if (ACCOUNT_RE.test(login.toLowerCase())) {
            return { identity: login.toLowerCase(), label: login, clientId, actions: false };
          }
        }
      } catch { /* an unverifiable token is anonymous */ }
    }
    return { identity: null, label: null, clientId, actions: false };
  }

  async fetch(request) {
    const url = new URL(request.url);
    const campaign = this.campaignId(url);
    if (!campaign) return json({ error: 'invalid campaign' }, 400);
    const route = url.pathname.split('/').filter(Boolean).slice(1).join('/');
    const now = Date.now();

    if (request.method === 'GET' && route === 'history') {
      this.closeExpired(now);
      return json({
        sessions: this.all(
          `SELECT label, started, ended, wus_done, parts_done FROM sessions
           WHERE campaign = ? AND ended IS NOT NULL ORDER BY ended DESC LIMIT 50`, campaign),
        actions: this.all(
          `SELECT run_id, job, status, wu, part, parts_total, started, ended FROM action_history
           WHERE campaign = ? ORDER BY ended DESC LIMIT 20`, campaign),
      });
    }

    if (request.method === 'GET' && route === 'live') {
      const leaseId = request.headers.get('X-Compute-Lease') || '';
      const token = request.headers.get('X-Compute-Token') || '';
      if (!TOKEN_RE.test(token)) return json({ error: 'active compute lease required' }, 403);
      const tokenHash = await digest(token);
      const liveLease = this.one(
        'SELECT lease_id FROM leases WHERE lease_id = ? AND token_hash = ? AND expires > ?',
        leaseId, tokenHash, now);
      if (!liveLease) return json({ error: 'active compute lease required' }, 403);
      let source = null;
      try { source = await this.fetchSource(campaign); } catch { /* existing live data remains useful */ }
      return json({
        campaign: source ? {
          id: campaign, phase: source.status.need0.length ? 'first result' : 'double-check',
          accepted: source.status.accepted, total: source.status.n_wus,
          need0: source.status.need0.length, need1: source.status.need1.length,
        } : null,
        volunteers: this.all(
          `SELECT label, wu, phase, started, expires, progress, total, part FROM leases
           WHERE campaign = ? AND expires > ? AND completed = 0 ORDER BY started`, campaign, now),
        actions: this.all(
          `SELECT run_id, job, status, wu, part, parts_total, updated FROM actions
           WHERE campaign = ? ORDER BY updated DESC LIMIT 20`, campaign),
      });
    }

    if (request.method !== 'POST') return json({ error: 'method not allowed' }, 405);
    let body;
    try { body = await request.json(); } catch { return json({ error: 'request body must be JSON' }, 400); }

    if (route === 'actions') return this.updateAction(request, campaign, body, now);

    const clientId = typeof body.clientId === 'string' && CLIENT_RE.test(body.clientId)
      ? body.clientId : '';
    if (!clientId) return json({ error: 'client id is required' }, 400);
    const actor = await this.identify(request, clientId);
    if (route === 'claim') return this.claim(campaign, actor, body, now);
    if (route === 'resume') return this.resume(campaign, body, now);
    if (route === 'heartbeat' || route === 'complete' || route === 'release') {
      return this.updateLease(route, campaign, body, now);
    }
    return json({ error: 'not found' }, 404);
  }

  claim(campaign, actor, body, now) {
    let source;
    return this.fetchSource(campaign).then(({ definition, status }) => {
      source = { definition, status };
      if (!definition.open) {
        return json({ lease: null });
      }
      const id = randomToken();
      const leaseToken = randomToken();
      const tokenHashPromise = digest(leaseToken);
      const requestedWu = body.wu === undefined ? null : body.wu;
      if (requestedWu !== null && (!Number.isInteger(requestedWu) || requestedWu < 0 ||
          requestedWu >= Math.ceil(definition.M / definition.wu_size))) {
        return json({ error: 'invalid work unit' }, 400);
      }
      return tokenHashPromise.then(tokenHash => this.ctx.storage.transactionSync(() => {
        this.closeExpired(now);
        this.reconcileLeases(campaign, status, now);
        const leases = this.all(
          'SELECT wu, phase FROM leases WHERE campaign = ? AND expires > ?', campaign, now);
        const wu = selectWorkUnit(status, leases, actor.identity, requestedWu,
          { firstPassOnly: actor.actions });
        if (wu === null) return json({ lease: null });
        const phase = (status.need0 || []).length ? 'need0' : 'need1';
        const label = this.sessionLabel(campaign, actor, now);
        const expires = now + LEASE_MS;
        this.ctx.storage.sql.exec(
          `INSERT INTO leases (lease_id, token_hash, campaign, wu, phase, identity, label,
            client_id, started, expires, total)
           VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
          id, tokenHash, campaign, wu, phase, actor.identity, label, actor.clientId, now, expires,
          Math.min(definition.wu_size, definition.M - wu * definition.wu_size));
        return json({ lease: { id, token: leaseToken, wu, phase, label, expires } });
      }));
    }).catch(() => json({ error: 'authoritative campaign status unavailable' }, 503));
  }

  sessionLabel(campaign, actor, now) {
    const found = this.one('SELECT label FROM sessions WHERE session_id = ?', actor.clientId);
    if (found) {
      if (actor.identity && found.label !== actor.label) {
        this.ctx.storage.sql.exec(
          'UPDATE sessions SET label = ? WHERE session_id = ?', actor.label, actor.clientId);
        return actor.label;
      }
      return found.label;
    }
    const label = actor.label || `worker-${randomToken().slice(0, 8)}`;
    this.ctx.storage.sql.exec(
      `INSERT INTO sessions (session_id, campaign, label, started) VALUES (?, ?, ?, ?)`,
      actor.clientId, campaign, label, now);
    return label;
  }

  async resume(campaign, body, now) {
    if (typeof body.leaseId !== 'string' || typeof body.token !== 'string' || !TOKEN_RE.test(body.token)) {
      return json({ lease: null });
    }
    const hash = await digest(body.token);
    try {
      const { status } = await this.fetchSource(campaign);
      return this.ctx.storage.transactionSync(() => {
        this.closeExpired(now);
        this.reconcileLeases(campaign, status, now);
        const row = this.one(
          `SELECT lease_id, wu, phase, label, expires FROM leases
           WHERE lease_id = ? AND campaign = ? AND token_hash = ? AND expires > ?`,
          body.leaseId, campaign, hash, now);
        return json({ lease: row ? { id: row.lease_id, token: body.token, wu: row.wu,
          phase: row.phase, label: row.label, expires: row.expires } : null });
      });
    } catch { return json({ error: 'authoritative campaign status unavailable' }, 503); }
  }

  async updateLease(route, campaign, body, now) {
    if (typeof body.leaseId !== 'string' || typeof body.token !== 'string' || !TOKEN_RE.test(body.token)) {
      return json({ error: 'active compute lease required' }, 403);
    }
    const hash = await digest(body.token);
    return this.ctx.storage.transactionSync(() => {
      const row = this.one(
        `SELECT lease_id, client_id, wu, label, completed, total FROM leases
         WHERE lease_id = ? AND campaign = ? AND token_hash = ? AND expires > ?`,
        body.leaseId, campaign, hash, now);
      if (!row) return json({ error: 'active compute lease required' }, 403);
      if (route === 'release') {
        this.ctx.storage.sql.exec('DELETE FROM leases WHERE lease_id = ?', row.lease_id);
        this.endSessionIfIdle(row.client_id, now);
        return json({ ok: true });
      }
      if (route === 'complete') {
        if (!row.completed) {
          this.ctx.storage.sql.exec(
            'UPDATE sessions SET wus_done = wus_done + 1, parts_done = parts_done + ? WHERE session_id = ?',
            row.total, row.client_id);
        }
        this.ctx.storage.sql.exec(
          'UPDATE leases SET completed = 1, expires = ?, progress = total WHERE lease_id = ?',
          now + COMPLETED_LEASE_MS, row.lease_id);
        this.endSessionIfIdle(row.client_id, now);
        return json({ ok: true });
      }
      if (row.completed) return json({ error: 'lease is already completed' }, 409);
      const progress = Number.isInteger(body.progress)
        ? Math.max(0, Math.min(body.progress, row.total)) : 0;
      const part = Number.isInteger(body.part) ? body.part : null;
      const expires = now + LEASE_MS;
      this.ctx.storage.sql.exec(
        `UPDATE leases SET expires = ?, progress = ?, part = ? WHERE lease_id = ?`,
        expires, progress, part, row.lease_id);
      return json({ ok: true, expires, wu: row.wu, label: row.label });
    });
  }

  async updateAction(request, campaign, body, now) {
    if (!this.env.ACTIONS_TOKEN || bearer(request) !== this.env.ACTIONS_TOKEN) {
      return json({ error: 'forbidden' }, 403);
    }
    if (typeof body.run_id !== 'string' || !/^[0-9]{1,30}$/.test(body.run_id) ||
        typeof body.job !== 'string' || !/^[A-Za-z0-9_.-]{1,100}$/.test(body.job) ||
        !['queued', 'running', 'completed', 'failed', 'cancelled', 'conflict'].includes(body.status)) {
      return json({ error: 'invalid Actions activity' }, 400);
    }
    const wu = Number.isInteger(body.wu) && body.wu >= 0 ? body.wu : null;
    const part = Number.isInteger(body.part) && body.part >= 0 ? body.part : null;
    const partsTotal = Number.isInteger(body.total) && body.total >= 0 ? body.total : null;
    const existing = this.one(
      'SELECT status, wu, part, parts_total, started, updated FROM actions WHERE run_id = ? AND job = ?',
      body.run_id, body.job);
    if (body.status === 'completed' || body.status === 'failed' || body.status === 'cancelled' ||
        body.status === 'conflict') {
      this.ctx.storage.sql.exec(
        `INSERT INTO action_history (run_id, job, campaign, status, wu, part, parts_total, started, ended)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)`,
        body.run_id, body.job, campaign, body.status, wu, part,
        partsTotal ?? existing?.parts_total ?? null, existing?.started || now, now);
      this.ctx.storage.sql.exec('DELETE FROM actions WHERE run_id = ? AND job = ?', body.run_id, body.job);
    } else {
      this.ctx.storage.sql.exec(
        `INSERT INTO actions (run_id, job, campaign, status, wu, part, parts_total, started, updated)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
         ON CONFLICT(run_id, job) DO UPDATE SET status = excluded.status,
           wu = excluded.wu, part = excluded.part,
           parts_total = COALESCE(excluded.parts_total, actions.parts_total), updated = excluded.updated`,
        body.run_id, body.job, campaign, body.status, wu, part, partsTotal,
        existing?.started || now, now);
    }
    return json({ ok: true });
  }

  closeExpired(now) {
    const expired = this.all(
      'SELECT client_id, MAX(expires) AS ended FROM leases WHERE expires <= ? GROUP BY client_id', now);
    this.ctx.storage.sql.exec('DELETE FROM leases WHERE expires <= ?', now);
    for (const row of expired) this.endSessionIfIdle(row.client_id, row.ended);
    this.ctx.storage.sql.exec(
      'DELETE FROM action_history WHERE ended < ?', now - 90 * 24 * 60 * 60 * 1000);
    this.ctx.storage.sql.exec('DELETE FROM sessions WHERE ended < ?', now - 90 * 24 * 60 * 60 * 1000);
  }

  reconcileLeases(campaign, status, now) {
    const need0 = new Set(status.need0 || []);
    const firstPassOpen = need0.size > 0;
    const need1 = new Map();
    for (const [wu, account] of status.need1 || []) {
      if (!need1.has(wu)) need1.set(wu, []);
      need1.get(wu).push(String(account).toLowerCase());
    }
    const rows = this.all(
      'SELECT lease_id, client_id, wu, phase FROM leases WHERE campaign = ?', campaign);
    for (const row of rows) {
      const current = row.phase === 'need0' ? need0.has(row.wu)
        : !firstPassOpen && need1.has(row.wu);
      if (!current) {
        this.ctx.storage.sql.exec('DELETE FROM leases WHERE lease_id = ?', row.lease_id);
        this.endSessionIfIdle(row.client_id, now);
      }
    }
  }

  endSessionIfIdle(clientId, now) {
    const active = this.one(
      'SELECT 1 AS active FROM leases WHERE client_id = ? AND completed = 0 LIMIT 1', clientId);
    if (!active) this.ctx.storage.sql.exec(
      'UPDATE sessions SET ended = COALESCE(ended, ?) WHERE session_id = ?', now, clientId);
  }
}

export default {
  async fetch(request, env) {
    const origin = request.headers.get('Origin') || '';
    const allowed = String(env.ALLOWED_ORIGINS || '').split(',').map(s => s.trim()).filter(Boolean);
    const actionsToken = bearer(request);
    const trustedActions = Boolean(env.ACTIONS_TOKEN && actionsToken === env.ACTIONS_TOKEN);
    if (origin && !allowed.includes(origin)) return new Response('origin not allowed', { status: 403 });
    if (!origin && request.method !== 'GET' && !trustedActions) {
      return new Response('origin not allowed', { status: 403 });
    }
    const cors = origin ? {
      'Access-Control-Allow-Origin': origin,
      'Access-Control-Allow-Methods': 'GET, POST, OPTIONS',
      'Access-Control-Allow-Headers': 'Content-Type, Authorization, X-Compute-Lease, X-Compute-Token',
      'Access-Control-Max-Age': '86400',
      'Vary': 'Origin',
    } : {};
    if (request.method === 'OPTIONS') return new Response(null, { status: 204, headers: cors });
    const url = new URL(request.url);
    const match = /^\/([A-Za-z0-9-]{1,40})\/(claim|resume|heartbeat|complete|release|live|history|actions)$/.exec(url.pathname);
    if (!match) return new Response('not found', { status: 404, headers: cors });
    const stub = env.COORDINATOR.get(env.COORDINATOR.idFromName(match[1]));
    const response = await stub.fetch(new Request(`https://coordinator/${match[1]}/${match[2]}${url.search}`, request));
    const headers = new Headers(response.headers);
    for (const [key, value] of Object.entries(cors)) headers.set(key, value);
    return new Response(response.body, { status: response.status, headers });
  },
};
