// Worker: one engine per worker, message protocol of spec 4.6, plus timing for the live display.
//   in:  {type:'init', base, sha256Wasm, mock, targets, M}   {type:'run', id, args}   (args: the arguments of check42)
//   out: {type:'ready', loadMs}   {type:'fatal', message}
//        {type:'started', id, t}  (the engine is about to run; t = performance.timeOrigin + now)
//        {type:'done', id, out, ms, memBytes}   (out: {exit, stdout, stderr})   {type:'error', id, message}
import { loadEngine } from './engine.js';

let runner = null;
const now = () => performance.timeOrigin + performance.now();

self.onmessage = async ev => {
  const m = ev.data;
  if (m.type === 'init') {
    const t0 = performance.now();
    try {
      runner = await loadEngine({ base: m.base, sha256Wasm: m.sha256Wasm, mock: m.mock,
        targets: m.targets, M: m.M });
      self.postMessage({ type: 'ready', loadMs: performance.now() - t0 });
    } catch (e) {
      self.postMessage({ type: 'fatal', message: String(e && e.message ? e.message : e) });
    }
  } else if (m.type === 'run') {
    try {
      if (!runner) throw new Error('engine not initialised');
      self.postMessage({ type: 'started', id: m.id, t: now() });
      const { out, ms, memBytes } = await runner.run(m.args);
      self.postMessage({ type: 'done', id: m.id, out, ms, memBytes });
    } catch (e) {
      self.postMessage({ type: 'error', id: m.id, message: String(e && e.message ? e.message : e) });
    }
  }
};
