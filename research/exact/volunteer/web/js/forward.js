// Forwarding: send each finished part to GitHub as soon as it is saved.  No DOM code.
//
// For a batch (work unit) the page opens one issue in the volunteer's name, titled
// "vol-result <campaign> WU <wu>", whose body holds FORWARD_MARK.  Each part is sealed on its own
// (a submission with one part) and posted as a comment with the envelope in a ```vres block.  The
// intake workflow merges the parts and accepts the batch once all are there
// (py/run_intake.py, intake.process_parts).
//
// The outbox lives in IndexedDB (meta key fwd:<campaign>:<wu> = {issue, sent: [R...]}), so a part
// that could not be sent (offline, GitHub busy) is sent later, also after a reload.  Sending runs one
// request at a time; a failed request is retried after 5 s, 15 s, 1 min, then every 5 min.
//
// Events (EventTarget): 'sent' {wu, R, issue, url}   'send-error' {wu, R, message, retryInSec}
//                       'auth-lost' {}               'issue' {wu, issue, url}
import { buildSubmission } from './formats.js';
import { seal } from './seal.js';

export const FORWARD_MARK = '<!-- vol-forward v1 -->';
const API = 'https://api.github.com';
const BACKOFF_S = [5, 15, 60, 300];
const MAX_COMMENT = 65000;          // GitHub's limit is 65536 characters

export class AuthLost extends Error {}

const sleep = ms => new Promise(r => setTimeout(r, ms));

export class Forwarder extends EventTarget {
  /** store: the IndexedDB store; repo: "owner/name"; getToken: async () => token or null. */
  constructor({ store, repo, getToken }) {
    super();
    this.store = store;
    this.repo = repo;
    this.getToken = getToken;
    this.chain = Promise.resolve();
    this.pending = 0;
  }

  emit(type, detail = {}) { this.dispatchEvent(new CustomEvent(type, { detail })); }

  async _api(method, path, body) {
    const token = await this.getToken();
    if (!token) throw new AuthLost('not signed in');
    const r = await fetch(API + path, {
      method,
      headers: { Authorization: `Bearer ${token}`, Accept: 'application/vnd.github+json',
        'X-GitHub-Api-Version': '2022-11-28', 'Content-Type': 'application/json' },
      body: body ? JSON.stringify(body) : undefined,
    });
    if (r.status === 401) throw new AuthLost('GitHub sign-in expired');
    const d = await r.json().catch(() => ({}));
    if (!r.ok) throw new Error(`GitHub: HTTP ${r.status} ${d.message || ''}`.trim());
    return d;
  }

  _key(cid, wu) { return `fwd:${cid}:${wu}`; }

  async state(cid, wu) {
    return (await this.store.getMeta(this._key(cid, wu))) || { issue: null, url: null, sent: [] };
  }

  async _issue(c, wu) {
    const st = await this.state(c.id, wu);
    if (st.issue) return st;
    const d = await this._api('POST', `/repos/${this.repo}/issues`, {
      title: `vol-result ${c.id} WU ${wu}`,
      body: 'Results of one batch, sent part by part by the volunteer compute page. '
        + 'Each comment holds one encrypted part. The intake robot checks the batch when all parts are here.\n\n'
        + FORWARD_MARK,
    });
    st.issue = d.number;
    st.url = d.html_url;
    await this.store.setMeta(this._key(c.id, wu), st);
    this.emit('issue', { wu, issue: st.issue, url: st.url });
    return st;
  }

  async _send(c, wu, account, started, part) {
    let st = await this.state(c.id, wu);
    if (st.sent.includes(part.R)) return;
    st = await this._issue(c, wu);
    const sub = buildSubmission({ campaign: c.id, wu, account, client: 'wasm-1', engineSha256: c.engine.sha256_wasm,
      started, finished: new Date().toISOString(), parts: [part] });
    const env = JSON.stringify(await seal(c.public_key, c.id, sub));
    const body = `Part ${part.R} of batch ${wu}.\n\`\`\`vres\n${env}\n\`\`\`\n`;
    if (body.length > MAX_COMMENT) throw new Error(`part ${part.R} is too large to send as a comment`);
    await this._api('POST', `/repos/${this.repo}/issues/${st.issue}/comments`, { body });
    st.sent = [...new Set([...st.sent, part.R])];
    await this.store.setMeta(this._key(c.id, wu), st);
    this.emit('sent', { wu, R: part.R, issue: st.issue, url: st.url });
  }

  /** Queue one part.  Resolves when it is sent; rejects only with AuthLost. */
  send(c, wu, account, started, part) {
    this.pending++;
    const job = async () => {
      for (let i = 0; ; i++) {
        try {
          await this._send(c, wu, account, started, part);
          return;
        } catch (e) {
          if (e instanceof AuthLost) { this.emit('auth-lost', {}); throw e; }
          const wait = BACKOFF_S[Math.min(i, BACKOFF_S.length - 1)];
          this.emit('send-error', { wu, R: part.R, message: String(e.message || e), retryInSec: wait });
          await sleep(wait * 1000);
        }
      }
    };
    const p = this.chain.then(job);
    this.chain = p.catch(() => {}).finally(() => { this.pending--; });
    return p;
  }

  /** Send every part not sent yet; resolves with {issue, url} when all of them are on GitHub. */
  async flush(c, wu, account, started, parts) {
    const st = await this.state(c.id, wu);
    await Promise.all(parts.filter(p => !st.sent.includes(p.R)).map(p => this.send(c, wu, account, started, p)));
    const done = await this.state(c.id, wu);
    return { issue: done.issue, url: done.url };
  }

  async forget(cid, wu) { await this.store.setMeta(this._key(cid, wu), null); }
}
