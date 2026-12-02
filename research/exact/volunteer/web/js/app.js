// Orchestration (spec 4.8).  No DOM code: it emits events on itself.
//   "campaign" {campaign}           after load()
//   "status" {status}               after load()
//   "nothing" {}                    no WU can be chosen
//   "progress" {wu, done, total, R} once at start, then after each part is saved (R: the part saved)
//   "plan" {wu, Rs, have}           a batch was opened: its parts and those already saved
//                                   (several batches can be open at once; the events name their wu)
//   "lane" {lane, state}            a worker changed state ('loading','idle','busy','gone')
//   "part-start" {lane, wu, R, t}   a part started on a worker
//   "part-done" {lane, wu, R, ms, memBytes}
//   "retry" {R, attempt, message}   a part failed and runs again
//   "threads" {n, reason}           the number of workers changed
//   "forwarding" {wu, last}         (signed in) all parts of wu done; waiting until they are on GitHub
//   "forwarded" {wu, issue, url}    (signed in) the batch is on GitHub; no file to send
//   "sealed" {wu, filename, text, issueUrl}
//   "submitted" {}                  after submitted()
//   "stopped" {}                    after stop() while running
//   "error" {message}               the run stops
import { buildSubmission } from './formats.js';
import { chooseWu } from './chooser.js';
import { Pool } from './pool.js';
import { seal } from './seal.js';
import { AuthLost } from './forward.js';
import { cutDepth, parseEnum, dealChunks, mergePart } from './split.js';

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

/** How many batches a run works on at once: enough to give every thread a part, plus one. */
export function maxOpen(threads, wuSize) {
  return Math.ceil(Math.max(1, threads) / Math.max(1, wuSize)) + 1;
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
    this.sealed = [];      // sealed batches {wu, filename, text, issueUrl}, until submitted()
    this.threads = 1;
    this.forwarder = null; // a Forwarder (forward.js) when the volunteer is signed in
    this.coordinator = null;
    this.leases = new Map();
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

  /**
   * Run work units until there is nothing left to do (start rules of spec 4.8).  Resolves when the
   * run ends.
   *
   * Batches overlap, so that no thread waits: when every part of the open batches has started and a
   * thread is free, the next batch is opened and its parts go to the free threads.  At most
   * maxOpen(threads, wu_size) batches have parts running at once.  Each batch is still finished on
   * its own (forwarded, or sealed into its own file), exactly as if it had run alone.
   * continuous: keep opening batches until none is left.  When false, new batches are opened only
   * while the first one is unfinished (to keep the threads busy), and the run ends when the batches
   * it opened are done.
   */
  async start(account, threads, { continuous = true } = {}) {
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
    const live = () => this.token === token;
    let pool = null;
    let leaseTimer = null;
    try {
      await this.store.setMeta('account', account);
      const nWus = nWusOf(c);
      const doneMeta = await this.store.getMeta('done-wus');
      const finished = new Set(doneMeta && doneMeta.campaign === c.id ? doneMeta.wus : []);
      for (const s of this.sealed) finished.add(s.wu);

      const open = new Map();      // wu -> started: every batch of this run not yet forwarded or sealed
      const working = new Map();   // wu -> {wu, started, total, done, left}: batches with parts to save
      const queue = [];            // parts not yet given to a thread: {wu, R}
      const finals = [];           // batches being forwarded or sealed
      let firstWu = null;
      let firstFinished = false;
      let inflight = 0;
      let failed = null;

      const saveOpen = () => this.store.setMeta('current', open.size
        ? { campaign: c.id, wus: [...open].map(([wu, started]) => ({ wu, started, lease: this.leases.get(wu) || null })) } : null);
      // A batch leaves `open` only after it is in `finished`, so that claim() never sees it as free.
      const close = async wu => {
        finished.add(wu);
        open.delete(wu);
        await saveOpen();
        await this.store.setMeta('done-wus', { campaign: c.id, wus: [...finished].slice(-500) });
        const lease = this.leases.get(wu);
        if (lease && this.coordinator) {
          try { await this.coordinator.complete(c.id, lease, wuParts(c, wu).length); }
          catch { /* expiry safely makes the assignment available again */ }
          this.leases.delete(wu);
          this.emit('lease-ended', { wu });
        }
      };

      const finalize = b => {
        working.delete(b.wu);
        if (b.wu === firstWu) firstFinished = true;
        const p = (async () => {
          const parts = await this.store.getParts(c.id, b.wu);
          if (this.forwarder) {
            try {
              this.emit('forwarding', { wu: b.wu, last: working.size === 0 && queue.length === 0 });
              const r = await this.forwarder.flush(c, b.wu, account, b.started, parts);
              if (!live()) return;
              await this.store.clearWu(c.id, b.wu);
              await close(b.wu);
              this.emit('forwarded', { wu: b.wu, issue: r.issue, url: r.url });
              return;
            } catch (e) {
              if (!(e instanceof AuthLost)) throw e;
              // signed out while sending: fall back to the result file
            }
          }
          const submission = buildSubmission({
            campaign: c.id, wu: b.wu, account, client: 'wasm-1', engineSha256: c.engine.sha256_wasm,
            started: b.started, finished: new Date().toISOString(), parts,
          });
          const envelope = await seal(c.public_key, c.id, submission);
          if (!live()) return;
          const filename = `${c.id}-wu${b.wu}-${account}.vres.txt`;
          const text = JSON.stringify(envelope);
          await close(b.wu);
          const item = { wu: b.wu, filename, text, issueUrl: issueUrl(c.repo || this.config.repo, c.id, b.wu, filename) };
          this.sealed.push(item);
          this.emit('sealed', item);
        })();
        p.catch(e => { failed = failed || e; });
        finals.push(p);
        p.finally(() => pump());     // a finished batch can make room for another
      };

      const openBatch = async (wu, started) => {
        if (firstWu === null) firstWu = wu;
        open.set(wu, started);
        await saveOpen();
        const Rs = wuParts(c, wu);
        const saved = await this.store.getParts(c.id, wu);
        const have = new Set(saved.map(p => p.R));
        const b = { wu, started, total: Rs.length, done: have.size, left: Rs.length - have.size };
        this.emit('plan', { wu, Rs, have: [...have] });
        if (this.forwarder) {
          // parts saved earlier that may not have been sent yet (the forwarder skips sent ones)
          for (const p of saved) this.forwarder.send(c, wu, account, started, p).catch(() => {});
        }
        this.emit('progress', { wu, done: b.done, total: b.total, R: null });
        const lease = this.leases.get(wu);
        if (lease && this.coordinator) {
          await this.coordinator.heartbeat(c.id, lease, { progress: b.done, total: b.total });
          this.emit('lease', { lease, wu, active: true });
        }
        if (b.left) {
          working.set(wu, b);
          for (const R of Rs) if (!have.has(R)) queue.push({ wu, R });
        } else {
          finalize(b);
        }
      };

      // Open one more batch, if allowed and one is available.
      const claim = async () => {
        if (!continuous && firstWu !== null && firstFinished) return false;
        if (working.size >= maxOpen(this.threads, c.wu_size)) return false;
        if (this.coordinator) {
          const lease = await this.coordinator.claim(c.id);
          if (!lease) return false;
          this.leases.set(lease.wu, lease);
          await openBatch(lease.wu, new Date().toISOString());
          this.emit('lease', { lease, wu: lease.wu, active: true });
          return true;
        }
        const skip = wu => open.has(wu) || finished.has(wu);
        const st = this.status || {};
        const view = { ...st, need0: (st.need0 || []).filter(w => !skip(w)),
          need1: (st.need1 || []).filter(e => !skip(e[0])) };
        const wu = chooseWu(view, account, nWus);
        if (wu === null) return false;
        await openBatch(wu, new Date().toISOString());
        return true;
      };

      // Parts are saved one at a time, in completion order. A stop() issued in a "progress"
      // listener therefore takes effect before the next part is saved.
      let chain = Promise.resolve();
      const finish = (wu, part) => {
        chain = chain.then(async () => {
          if (!live()) return;
          const b = working.get(wu);
          await this.store.putPart(c.id, wu, part);
          await this.store.setMeta(splitKey(part.R), null);
          if (this.forwarder) this.forwarder.send(c, wu, account, b.started, part).catch(() => {});
          b.done++;
          b.left--;
          this.emit('progress', { wu, done: b.done, total: b.total, R: part.R });
          const lease = this.leases.get(wu);
          if (lease && this.coordinator) {
            this.coordinator.heartbeat(c.id, lease, { progress: b.done, total: b.total, part: part.R })
              .catch(e => {
                if (live()) {
                  failed = failed || new Error(`coordinator lease lost: ${e.message || e}`);
                  if (pool) pool.stop();
                  pump();
                }
              });
            this.emit('lease-progress', { wu, done: b.done, total: b.total, R: part.R });
          }
          if (!b.left) finalize(b);
        });
        return chain;
      };

      // A failed job runs again on a fresh worker.  A crash that looks like running out of memory
      // also lowers the number of workers by one (each worker needs its own memory).
      const attempt = async (args, info) => {
        for (let k = 1; ; k++) {
          try {
            const out = await pool.run(args, info);
            if (out.exit !== 0) throw new Error(`the engine stopped with exit ${out.exit}: ${out.stderr.trim().split('\n').pop()}`);
            return out;
          } catch (e) {
            const msg = String(e.message || e);
            if (!live() || msg === 'stopped' || k >= MAX_ATTEMPTS) throw e;
            this.emit('retry', { R: info.R, attempt: k + 1, message: msg });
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

      const makePool = () => {
        pool = new Pool(this.threads, {
          base: this.config.engineBase, sha256Wasm: c.engine.sha256_wasm,
          mock: this.config.mock, targets: c.targets, M: c.M,
        }, (type, d) => {
          if (type === 'lane') { this.emit('lane', d); return; }   // also after stop(): lanes go away
          if (!live()) return;
          if (type === 'start') this.emit('task-start', d);
          else if (type === 'done') this.emit('task-done', d);
        });
        this.pool = pool;
        pool.ready().catch(e => { if (live()) failed = failed || e; pump(); });
      };

      // ---- several threads on one part (split.js) ----
      // A started part is a job {wu, R, t0, en, chunks, outs, next, done}: en is the parsed enum
      // output (null until the enum has run), chunks the lists of subtree keys, outs[i] the output
      // of chunk i once it has run, next the first chunk not yet given to a thread.  Parts are
      // started in queue order, and free threads take the next chunk of the oldest started part, so
      // that the parts finish one after the other (each one about `threads` times faster than on one
      // thread).  The next part's enum is started while the current part still has chunks to give
      // out, so that no thread waits for it.  Every finished chunk is saved (a checkpoint), so a
      // closed tab loses only the chunks that were running.
      const D = cutDepth(c.N);
      const P1 = c.P ? 1 : 0;
      const active = [];
      const splitKey = R => `split:${c.id}:${R}`;
      const saveJob = job => this.store.setMeta(splitKey(job.R), {
        D, enum: job.enOut, n: job.chunks.length,
        outs: Object.fromEntries(job.outs.map((o, i) => [i, o]).filter(e => e[1])),
      });
      const chunkCount = n => Math.min(n, Math.max(8, 16 * this.threads));

      const startJob = async ({ wu, R }) => {
        const job = { wu, R, t0: Date.now(), en: null, enOut: null, chunks: [], outs: [], next: 0, done: 0, enumRunning: false };
        const saved = D === null ? null : await this.store.getMeta(splitKey(R));
        if (saved && saved.D === D && saved.enum) {
          useEnum(job, saved.enum, saved.n);
          for (const [i, o] of Object.entries(saved.outs || {})) if (job.chunks[i]) { job.outs[i] = o; job.done++; }
          while (job.next < job.chunks.length && job.outs[job.next]) job.next++;
        }
        active.push(job);
        this.emit('part-start', { wu, R, t: Date.now() });
        if (job.en) {
          this.emit('part-progress', { wu, R, done: job.done, total: job.chunks.length });
          if (job.done === job.chunks.length) completeJob(job);
        }
      };
      const useEnum = (job, out, n) => {
        job.enOut = { stdout: out.stdout, stderr: out.stderr };
        job.en = parseEnum(out.stdout, out.stderr);
        job.chunks = dealChunks(job.en.keys, n ?? chunkCount(job.en.keys.length));
        job.outs = job.chunks.map(() => null);
      };
      const completeJob = job => {
        const subs = job.outs.map(o => ({ exit: 0, ...o }));
        const part = mergePart(c.N, job.R, c.P, job.en, subs);
        active.splice(active.indexOf(job), 1);
        this.emit('part-done', { wu: job.wu, R: job.R, ms: Date.now() - job.t0 });
        return finish(job.wu, part);
      };
      // The next thing for a free thread to do: {job, kind: 'enum' | 'chunk'}, {start: true} (start
      // the next part of the queue), {claim: true} (open another batch), or null (wait for a running
      // job).  At most two parts are "waiting" (an enum running, or chunks not yet given out): the
      // oldest one being worked on, and the next one being prepared.
      const nextTask = () => {
        const waiting = active.filter(j => j.enumRunning || (j.en && j.next < j.chunks.length)).length;
        const unenum = D !== null && active.find(j => !j.en && !j.enumRunning);
        if (unenum) return { job: unenum, kind: 'enum' };
        const withChunk = active.find(j => j.en && j.next < j.chunks.length);
        if (withChunk && waiting >= 2) return { job: withChunk, kind: 'chunk' };
        if (waiting < 2 && queue.length) return { start: true };
        if (withChunk) return { job: withChunk, kind: 'chunk' };
        if (waiting < 2) return { claim: true };
        return null;
      };
      const runTask = async t => {
        const { job } = t;
        const info = { N: c.N, R: job.R, wu: job.wu };
        if (D === null) {                                   // a short length: the whole part on one thread
          const out = await attempt([c.N, job.R].concat(c.P ? [1] : []), { ...info, kind: 'whole' });
          active.splice(active.indexOf(job), 1);
          this.emit('part-done', { wu: job.wu, R: job.R, ms: Date.now() - job.t0 });
          return finish(job.wu, { N: c.N, R: job.R, P: c.P, ...out });
        }
        if (t.kind === 'enum') {
          const out = await attempt(['enum', c.N, job.R, P1, D], { ...info, kind: 'enum' });
          if (!live()) return;
          job.enumRunning = false;
          useEnum(job, out);
          await saveJob(job);
          this.emit('part-progress', { wu: job.wu, R: job.R, done: 0, total: job.chunks.length });
          if (!job.chunks.length) return completeJob(job);
          return;
        }
        const out = await attempt(['sub', c.N, job.R, P1, D, ...job.chunks[t.i]],
          { ...info, kind: 'chunk', chunk: t.i, of: job.chunks.length });
        if (!live()) return;
        job.outs[t.i] = { stdout: out.stdout, stderr: out.stderr };
        const done = ++job.done;
        const last = done === job.chunks.length;   // decided now: another chunk may finish during the save
        this.emit('part-progress', { wu: job.wu, R: job.R, done, total: job.chunks.length });
        if (last) return completeJob(job);
        await saveJob(job);
      };

      // Give free threads work; open batches as needed.  waitIdle() resolves when nothing runs and
      // nothing more can be started.
      let pumping = false;
      let waiters = [];
      const isIdle = () => !live() || !!failed
        || (!pumping && inflight === 0 && queue.length === 0 && active.length === 0 && working.size === 0);
      const waitIdle = () => (isIdle() ? Promise.resolve() : new Promise(r => waiters.push(r)));
      if (this.coordinator) {
        leaseTimer = setInterval(() => {
          for (const [wu, lease] of this.leases) {
            this.coordinator.heartbeat(c.id, lease).catch(e => {
              if (!live()) return;
              failed = failed || new Error(`coordinator lease lost: ${e.message || e}`);
              if (pool) pool.stop();
              pump();
            });
          }
        }, 60_000);
      }
      let again = false;
      const pump = async () => {
        if (pumping) { again = true; return; }
        pumping = true;
        try {
          do {
            again = false;
            while (live() && !failed && inflight < this.threads) {
              let t = nextTask();
              if (!t) break;                                   // wait for a running job
              if (t.claim) {
                if (!(await claim())) break;
                continue;
              }
              if (t.start) {
                await startJob(queue.shift());
                if (D !== null) continue;
                t = { job: active[active.length - 1], kind: 'whole' };
              }
              if (!pool) makePool();
              if (t.kind === 'enum') t.job.enumRunning = true;
              if (t.kind === 'chunk') t.i = t.job.next++;
              inflight++;
              runTask(t).then(
                () => { inflight--; pump(); },
                e => {
                  inflight--;
                  if (live() && String(e.message || e) !== 'stopped') failed = failed || e;
                  pump();
                });
            }
          } while (again);
        } catch (e) {
          failed = failed || e;
        } finally {
          pumping = false;
        }
        if (isIdle()) { const w = waiters; waiters = []; for (const f of w) f(); }
      };

      // resume the batches of an earlier run, or open the first one
      const cur = await this.store.getMeta('current');
      const resume = cur && cur.campaign === c.id
        ? (cur.wus || [{ wu: cur.wu, started: cur.started }])
          .filter(x => Number.isInteger(x.wu) && x.wu < nWus && !finished.has(x.wu))
        : [];
      let resumed = 0;
      for (const x of resume) {
        if (this.coordinator) {
          let lease = x.lease ? await this.coordinator.resume(c.id, x.lease) : null;
          if (!lease) lease = await this.coordinator.claim(c.id, x.wu);
          if (!lease) continue;
          this.leases.set(x.wu, lease);
        }
        await openBatch(x.wu, x.started);
        resumed++;
      }
      if (!resumed && !(await claim())) {
        await saveOpen();
        this.emit('nothing');
        return;
      }

      // Run until idle, then settle the batches being forwarded or sealed; that can make room for
      // another batch, so look again until nothing new starts.
      for (;;) {
        await pump();
        await waitIdle();
        await chain;
        const n = finals.length;
        await Promise.allSettled(finals);
        if (!live() || failed) break;
        await pump();
        if (isIdle() && finals.length === n) break;
      }
      if (failed) throw failed;
    } catch (e) {
      if (!live()) return;   // stopped by the user: not an error
      this.emit('error', { message: String(e.message || e) });
      this.stop();
    } finally {
      if (leaseTimer) clearInterval(leaseTimer);
      if (pool) {
        pool.stop();
        if (this.pool === pool) this.pool = null;
      }
      if (this.token === token) this.token = null;
    }
  }

  /** The volunteer has submitted the sealed files: forget their parts. */
  async submitted() {
    if (!this.sealed.length) return;
    for (const s of this.sealed) await this.store.clearWu(this.campaign.id, s.wu);
    this.sealed = [];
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
    if (this.coordinator) {
      for (const [wu, lease] of this.leases) {
        this.coordinator.release(this.campaign.id, lease).catch(() => {});
        this.emit('lease-ended', { wu });
      }
      this.leases.clear();
    }
    if (wasRunning) this.emit('stopped');
  }
}
