// Worker: one engine per worker, message protocol of spec 4.6.
import { loadEngine } from './engine.js';

let runner = null;

self.onmessage = async ev => {
  const m = ev.data;
  if (m.type === 'init') {
    try {
      runner = await loadEngine({ base: m.base, sha256Wasm: m.sha256Wasm, mock: m.mock,
        targets: m.targets, M: m.M });
      self.postMessage({ type: 'ready' });
    } catch (e) {
      self.postMessage({ type: 'fatal', message: String(e && e.message ? e.message : e) });
    }
  } else if (m.type === 'run') {
    try {
      if (!runner) throw new Error('engine not initialised');
      const part = await runner.runPart(m.N, m.R, m.P);
      self.postMessage({ type: 'done', id: m.id, part });
    } catch (e) {
      self.postMessage({ type: 'error', id: m.id, message: String(e && e.message ? e.message : e) });
    }
  }
};
