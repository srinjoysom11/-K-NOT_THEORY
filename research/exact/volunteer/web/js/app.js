// Orchestration (spec 4.8).  No DOM code: it emits events on itself.
//   "campaign" {campaign}           after load()
//   "status" {status}               after load()
//   "nothing" {}                    no WU can be chosen
//   "progress" {wu, done, total, R} once at start, then after each part is saved (R: the part saved)
//   "plan" {wu, Rs, have}           the parts of the WU and those already saved (once at start)
//   "lane" {lane, state}            a worker changed state ('loading','idle','busy','gone')
//   "part-start" {lane, R, t}       a part started on a worker
//   "part-done" {lane, R, ms, memBytes}
//   "retry" {R, attempt, message}   a part failed and runs again
//   "threads" {n, reason}           the number of workers changed
//   "forwarding" {wu}               (signed in) all parts done; waiting until every part is on GitHub
//   "forwarded" {wu, issue, url}    (signed in) the batch is on GitHub; no file to send
//   "sealed" {filename, text, issueUrl}
//   "submitted" {}                  after submitted()
//   "stopped" {}                    after stop() while running
//   "error" {message}               the run stops
import { buildSubmission } from './formats.js';
import { chooseWu } from './chooser.js';
import { Pool } from './pool.js';
import { seal } from './seal.js';
import { AuthLost } from './forward.js';

const ACCOUNT_RE = /^[A-Za-z0-9-]{1,39}$/;
/** A part that fails is run again up to this many times (on a fresh worker) before the run stops. */
export const MAX_ATTEMPTS = 3;
const OUT_OF_MEMORY = /memory|OOM|Aborted|allocation/i;

/** The part numbers R of work unit wu: i*wu_size <= R < min(M, (i+1)*wu_size). */
export function wuParts(c, wu) {
  const lo = wu * c.wu_size;
  const hi = Math.min(c.M, (wu + 1) * c.wu_size);
  const out = [];
  for (let R = lo; R < hi; R++) out.push(R);
  return out;
}

export function nWusOf(c) {
  return Math.ceil(c.M / c.wu_size);
}

/** The GitHub link that opens the result issue (spec 4.8). */
export function issueUrl(repo, campaign, wu, filename) {
  const title = encodeURIComponent(`vol-result ${campaign} WU ${wu}`);
  const body = encodeURIComponent(
    `Attach the file \`${filename}\` below (drag it into this box), then press Submit new issue.\n` +
    'Do not edit the file.');
  return `https://github.com/${repo}/issues/new?labels=vol-result&title=${title}&body=${body}`;
}

async function fetchJson(url) {
  const r = await fetch(url, { cache: 'no-store' });
  if (!r.ok) throw new Error(`HTTP ${r.status} for ${url}`);
  return r.json();
}

export class App extends EventTarget {
  constructor(config, store) {
    super();
    this.config = config;
    this.store = store;
    this.campaign = null;
    this.status = null;
    this.token = null;     // identifies the current run; null when idle
    this.pool = null;
    this.sealed = null;    // {wu} after sealing, until submitted()
    this.threads = 1;
    this.forwarder = null; // a Forwarder (forward.js) when the volunteer is signed in
  }

  /** Change the number of workers, also while running. */
  setThreads(n, reason = 'user') {
    this.threads = Math.max(1, n | 0);
    if (this.pool) this.pool.setSize(this.threads);
    this.emit('threads', { n: this.threads, reason });
  }

  emit(type, detail = {}) {
    this.dispatchEvent(new CustomEvent(type, { detail }));
  }

  /** Fetch the campaign and the status (no cache). */
  async load() {
    try {
      const [campaign, status] = await Promise.all([
        fetchJson(this.config.campaignUrl),
        fetchJson(this.config.statusUrl),
      ]);
      this.campaign = campaign;
      this.status = status;
      this.emit('campaign', { campaign });
      this.emit('status', { status });
    } catch (e) {
      this.campaign = null;
      this.emit('error', { message: String(e.message || e) });
    }
  }

  /** Run one work unit (start rules of spec 4.8). Resolves when the run ends. */
  async start(account, threads) {
    if (this.token) return;
    if (!ACCOUNT_RE.test(account || '')) {
      this.emit('error', { message: 'The GitHub username must be 1 to 39 letters, digits or hyphens.' });
      return;
    }
    await this.load();
    const c = this.campaign;
    if (!c) return;

    const token = {};
    this.token = token;
    this.threads = Math.max(1, threads | 0);
    try {
      await this.store.setMeta('account', account);
      const nWus = nWusOf(c);
      const cur = await this.store.getMeta('current');
      let wu;
      let started;
      if (cur && cur.campaign === c.id && cur.wu < nWus) {
        wu = cur.wu;
        started = cur.started;
      } else {
        wu = chooseWu(this.status, account, nWus);
        if (wu === null) {
          this.emit('nothing');
          return;
        }
        started = new Date().toISOString();
        await this.store.setMeta('current', { campaign: c.id, wu, started });
      }

      const Rs = wuParts(c, wu);
      const have = new Set((await this.store.getParts(c.id, wu)).map(p => p.R));
      const missing = Rs.filter(R => !have.has(R));
      const total = Rs.length;
      let done = total - missing.length;
      this.emit('plan', { wu, Rs, have: [...have] });
      const fwd = this.forwarder;
      if (fwd && have.size) {
        // parts saved earlier that may not have been sent yet (the forwarder skips sent ones)
        for (const p of await this.store.getParts(c.id, wu)) fwd.send(c, wu, account, started, p).catch(() => {});
      }
      this.emit('progress', { wu, done, total, R: null });

      if (missing.length) {
        const pool = new Pool(this.threads, {
          base: this.config.engineBase, sha256Wasm: c.engine.sha256_wasm,
          mock: this.config.mock, targets: c.targets, M: c.M,
        }, (type, d) => {
          if (type === 'lane') { this.emit('lane', d); return; }   // also after stop(): lanes go away
          if (this.token !== token) return;
          else if (type === 'start') this.emit('part-start', d);
          else if (type === 'done') this.emit('part-done', d);
        });
        this.pool = pool;
        try {
          await pool.ready();
          // Parts are saved one at a time, in completion order. A stop() issued in a
          // "progress" listener therefore takes effect before the next part is saved.
          let chain = Promise.resolve();
          const finish = part => {
            chain = chain.then(async () => {
              if (this.token !== token) return;
              await this.store.putPart(c.id, wu, part);
              if (this.forwarder) this.forwarder.send(c, wu, account, started, part).catch(() => {});
              done++;
              this.emit('progress', { wu, done, total, R: part.R });
            });
            return chain;
          };
          // A failed part runs again on a fresh worker.  A crash that looks like running out of
          // memory also lowers the number of workers by one (each worker needs its own memory).
          const attempt = async R => {
            for (let k = 1; ; k++) {
              try {
                return await pool.run(c.N, R, c.P);
              } catch (e) {
                const msg = String(e.message || e);
                if (this.token !== token || msg === 'stopped' || k >= MAX_ATTEMPTS) throw e;
                this.emit('retry', { R, attempt: k + 1, message: msg });
                if (OUT_OF_MEMORY.test(msg) && pool.size() > 1) {
                  this.threads = pool.size() - 1;
                  pool.setSize(this.threads);
                  this.emit('threads', { n: this.threads, reason: 'memory' });
                } else if (pool.size() < this.threads) {
                  pool.setSize(this.threads);     // replace the crashed worker
                }
              }
            }
          };
          await Promise.all(missing.map(R => attempt(R).then(finish)));
        } finally {
          pool.stop();
          if (this.pool === pool) this.pool = null;
        }
      }
      if (this.token !== token) return;

      const parts = await this.store.getParts(c.id, wu);
      if (this.forwarder) {
        try {
          this.emit('forwarding', { wu });
          const r = await this.forwarder.flush(c, wu, account, started, parts);
          if (this.token !== token) return;
          await this.store.setMeta('current', null);
          await this.store.clearWu(c.id, wu);
          this.token = null;
          this.emit('forwarded', { wu, issue: r.issue, url: r.url });
          return;
        } catch (e) {
          if (!(e instanceof AuthLost)) throw e;
          // signed out while sending: fall back to the result file
        }
      }
      const submission = buildSubmission({
        campaign: c.id, wu, account, client: 'wasm-1', engineSha256: c.engine.sha256_wasm,
        started, finished: new Date().toISOString(), parts,
      });
      const envelope = await seal(c.public_key, c.id, submission);
      const filename = `${c.id}-wu${wu}-${account}.vres.txt`;
      const text = JSON.stringify(envelope);
      await this.store.setMeta('current', null);
      this.sealed = { wu };
      this.token = null;
      this.emit('sealed', { filename, text, issueUrl: issueUrl(c.repo || this.config.repo, c.id, wu, filename) });
    } catch (e) {
      if (this.token !== token) return;   // stopped by the user: not an error
      this.emit('error', { message: String(e.message || e) });
      this.stop();
    } finally {
      if (this.token === token) this.token = null;
    }
  }

  /** The volunteer has submitted the sealed file: forget the WU's parts. */
  async submitted() {
    if (!this.sealed) return;
    await this.store.clearWu(this.campaign.id, this.sealed.wu);
    this.sealed = null;
    this.emit('submitted');
  }

  /** Stop a running start(). Saved parts are kept, so the next start resumes. */
  stop() {
    const wasRunning = this.token !== null;
    this.token = null;
    if (this.pool) {
      this.pool.stop();
      this.pool = null;
    }
    if (wasRunning) this.emit('stopped');
  }
}
