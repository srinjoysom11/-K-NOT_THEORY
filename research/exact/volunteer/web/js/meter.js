// The live compute meter.  No DOM code.  It turns pool events and probe samples into
//   - a time series, one point per second: {t, busy, eff}
//       busy: workers running a part at that moment;
//       eff:  busy x speed, where speed = (probe time at the start of the run) / (probe time now),
//             at most 1.  eff is "how many full-speed cores you are giving", so it falls when the
//             device is throttled even though the same number of workers are busy;
//   - counters: thread-seconds given this session and parts finished.
// The speed baseline is the median probe time over the first 30 s of running with the current
// number of threads; it is reset when the number of threads changes (the probe shares the CPU with
// the workers, so its time depends on how many workers there are).

const median = xs => { const s = [...xs].sort((a, b) => a - b); return s.length ? s[s.length >> 1] : NaN; };

export class Meter {
  constructor({ windowSec = 3600 } = {}) {
    this.windowSec = windowSec;
    this.series = [];          // {t, busy, eff}
    this.marks = [];           // {t, R, ms}: finished parts
    this.busy = new Map();     // lane -> {R, t0}
    this.threadMs = 0;         // finished thread time, ms
    this.parts = 0;
    this.samples = [];         // recent probe times, ms
    this.baseline = null;
    this.baseSamples = [];
    this.baseUntil = 0;
    this.speed = 1;
    this.lastTick = null;
  }

  resetBaseline(now = Date.now()) {
    this.baseline = null;
    this.baseSamples = [];
    this.baseUntil = now + 30000;
    this.samples = [];
    this.speed = 1;
  }

  start(lane, R, t) { this.busy.set(lane, { R, t0: t }); }

  done(lane, R, ms, t = Date.now()) {
    const b = this.busy.get(lane);
    this.busy.delete(lane);
    this.threadMs += b ? t - b.t0 : ms;
    this.parts++;
    this.marks.push({ t, R, ms });
  }

  /** A job of a thread ended (a piece of a part): its time counts, the part is not finished yet. */
  end(lane, t = Date.now()) {
    const b = this.busy.get(lane);
    if (b) this.threadMs += t - b.t0;
    this.busy.delete(lane);
  }

  /** A part was finished (all its pieces merged); ms is its wall time from start to finish. */
  partDone(R, ms, t = Date.now()) {
    this.parts++;
    this.marks.push({ t, R, ms });
  }

  /** A worker went away (stop, crash, fewer threads): its running time still counts. */
  gone(lane, t = Date.now()) {
    const b = this.busy.get(lane);
    if (b) this.threadMs += t - b.t0;
    this.busy.delete(lane);
  }

  probe(ms, now = Date.now()) {
    if (this.busy.size === 0) return;      // the baseline is about running, not idle
    if (this.baseline === null) {
      this.baseSamples.push(ms);
      if (now >= this.baseUntil && this.baseSamples.length >= 5) this.baseline = median(this.baseSamples);
      return;
    }
    this.samples.push(ms);
    if (this.samples.length > 5) this.samples.shift();
    this.speed = Math.min(1, this.baseline / median(this.samples));
  }

  /** Thread-seconds given so far, including the running parts. */
  threadSeconds(now = Date.now()) {
    let ms = this.threadMs;
    for (const b of this.busy.values()) ms += now - b.t0;
    return ms / 1000;
  }

  /** Called once a second.  Returns the gap in seconds since the last tick (sleep detection). */
  tick(now = Date.now()) {
    const gap = this.lastTick === null ? 0 : (now - this.lastTick) / 1000;
    this.lastTick = now;
    const busy = this.busy.size;
    this.series.push({ t: now, busy, eff: busy * this.speed });
    const cut = now - this.windowSec * 1000;
    while (this.series.length && this.series[0].t < cut) this.series.shift();
    while (this.marks.length && this.marks[0].t < cut) this.marks.shift();
    return gap;
  }

  /** Median time of the parts finished this session, in ms (NaN if none). */
  typicalMs() {
    return median(this.marks.map(m => m.ms));
  }
}
