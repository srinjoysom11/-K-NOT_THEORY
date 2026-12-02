// A pool of engine workers (spec 4.7).  One job per worker at a time.
//
// For the live display every worker has a lane: a small number 0, 1, 2, ... that stays the same
// while the worker lives and is reused by the next worker.  The pool reports what happens through
// the optional callback onEvent(type, detail):
//   'lane'  {lane, state}            state: 'loading' | 'idle' | 'busy' | 'gone'
//   'start' {lane, N, R, t}          a part started (t: epoch milliseconds)
//   'done'  {lane, N, R, ms, memBytes}
//   'fail'  {lane, N, R, message}    the part failed or its worker crashed

export class Pool {
  /** Starts n workers.  initMsg = {base, sha256Wasm, mock, targets, M}; it is sent to each worker. */
  constructor(n, initMsg, onEvent = () => {}) {
    this.initMsg = initMsg;
    this.onEvent = onEvent;
    this.entries = [];      // {worker, lane, state: 'starting'|'idle'|'busy', job, retire, reject}
    this.queue = [];        // jobs not yet sent: {id, N, R, P, resolve, reject}
    this.seq = 0;
    this.stopped = false;
    const starts = [];
    for (let i = 0; i < n; i++) starts.push(this._spawn());
    this.readyP = Promise.all(starts).then(() => undefined);
    this.readyP.catch(() => {});
  }

  _live() {
    return this.entries.filter(e => !e.retire);
  }

  /** Number of workers that are not retiring. */
  size() {
    return this._live().length;
  }

  _freeLane() {
    const used = new Set(this.entries.map(e => e.lane));
    let lane = 0;
    while (used.has(lane)) lane++;
    return lane;
  }

  _lane(entry, state) {
    this.onEvent('lane', { lane: entry.lane, state });
  }

  /** Create one worker; the returned promise resolves on "ready" and rejects on "fatal". */
  _spawn() {
    const worker = new Worker(new URL('./worker.js', import.meta.url), { type: 'module' });
    const entry = { worker, lane: this._freeLane(), state: 'starting', job: null, retire: false, reject: null };
    this.entries.push(entry);
    this._lane(entry, 'loading');
    return new Promise((resolve, reject) => {
      entry.reject = reject;
      worker.onmessage = ev => this._onMessage(entry, ev.data, resolve);
      worker.onerror = ev => {
        ev.preventDefault?.();
        const err = new Error(ev.message || 'worker error');
        if (entry.state === 'starting') reject(err);
        this._kill(entry, err);
      };
      worker.postMessage({ type: 'init', ...this.initMsg });
    });
  }

  _onMessage(entry, msg, resolveReady) {
    if (msg.type === 'ready') {
      entry.state = 'idle';
      entry.reject = null;
      this._lane(entry, 'idle');
      resolveReady();
      this._dispatch();
    } else if (msg.type === 'fatal') {
      const err = new Error(msg.message);
      if (entry.reject) entry.reject(err);
      this._kill(entry, err);
    } else if (msg.type === 'started') {
      const job = entry.job;
      if (job && job.id === msg.id) this.onEvent('start', { lane: entry.lane, N: job.N, R: job.R, t: msg.t });
    } else if (msg.type === 'done' || msg.type === 'error') {
      const job = entry.job;
      entry.job = null;
      if (job && job.id === msg.id) {
        if (msg.type === 'done') {
          this.onEvent('done', { lane: entry.lane, N: job.N, R: job.R, ms: msg.ms, memBytes: msg.memBytes });
          job.resolve(msg.part);
        } else {
          this.onEvent('fail', { lane: entry.lane, N: job.N, R: job.R, message: msg.message });
          job.reject(new Error(msg.message));
        }
      }
      if (entry.retire) {
        this._terminate(entry);
      } else {
        entry.state = 'idle';
        this._lane(entry, 'idle');
        this._dispatch();
      }
    }
  }

  /** Terminate a worker and reject its current job. */
  _kill(entry, err) {
    if (entry.job) {
      this.onEvent('fail', { lane: entry.lane, N: entry.job.N, R: entry.job.R, message: err.message });
      entry.job.reject(err);
      entry.job = null;
    }
    this._terminate(entry);
  }

  _terminate(entry) {
    entry.worker.terminate();
    entry.state = 'dead';
    this.entries = this.entries.filter(e => e !== entry);
    this._lane(entry, 'gone');
  }

  _dispatch() {
    if (this.stopped) return;
    for (const entry of this.entries) {
      if (!this.queue.length) break;
      if (entry.state !== 'idle' || entry.retire) continue;
      const job = this.queue.shift();
      entry.state = 'busy';
      entry.job = job;
      this._lane(entry, 'busy');
      entry.worker.postMessage({ type: 'run', id: job.id, N: job.N, R: job.R, P: job.P });
    }
  }

  /** Resolves when all initial workers are ready; rejects on any "fatal". */
  ready() {
    return this.readyP;
  }

  /** Queue one part.  Resolves with the part {N,R,P,exit,stdout,stderr}. */
  run(N, R, P) {
    if (this.stopped) return Promise.reject(new Error('stopped'));
    return new Promise((resolve, reject) => {
      this.queue.push({ id: ++this.seq, N, R, P, resolve, reject });
      this._dispatch();
    });
  }

  /** Grow to n workers, or shrink to n: idle extra workers stop now, busy ones after their job. */
  setSize(n) {
    if (this.stopped) return;
    let live = this._live().length;
    while (live < n) {
      this._spawn().catch(() => {});
      live++;
    }
    for (const entry of this._live()) {
      if (live <= n) break;
      if (entry.state === 'idle' || entry.state === 'starting') {
        if (entry.reject) entry.reject(new Error('stopped'));
        this._terminate(entry);
      } else {
        entry.retire = true;
        this._lane(entry, 'busy');   // still busy; it goes away after this part
      }
      live--;
    }
    this._dispatch();
  }

  /** Terminate all workers.  Queued and running jobs reject with Error("stopped"). */
  stop() {
    this.stopped = true;
    const err = new Error('stopped');
    const queued = this.queue;
    this.queue = [];
    for (const job of queued) job.reject(err);
    for (const entry of [...this.entries]) {
      if (entry.job) { entry.job.reject(err); entry.job = null; }
      if (entry.state === 'starting' && entry.reject) entry.reject(err);
      entry.worker.terminate();
      this._lane(entry, 'gone');
    }
    this.entries = [];
  }
}
