// Speed probe: every `every` ms, time a fixed piece of integer arithmetic (about 3 ms on a laptop
// core) and post the time.  If the device slows down (heat, battery saver, a background tab put in
// "efficiency mode"), the same arithmetic takes longer.  Cost: about 0.3% of one core.
let timer = null;
function work() {
  let x = 0x9e3779b9 | 0;
  for (let i = 0; i < 2_000_000; i++) { x ^= x << 13; x ^= x >>> 17; x ^= x << 5; }
  return x;
}
self.onmessage = ev => {
  const m = ev.data;
  if (m.type === 'start') {
    clearInterval(timer);
    timer = setInterval(() => {
      const t0 = performance.now();
      const x = work();
      self.postMessage({ type: 'sample', ms: performance.now() - t0, t: performance.timeOrigin + t0, x: x & 1 });
    }, m.every || 2000);
  } else if (m.type === 'stop') {
    clearInterval(timer);
    timer = null;
  }
};
