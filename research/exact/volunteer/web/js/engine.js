// The engine, used inside the worker only (spec 4.4).
import { sha256Hex, linesText } from './formats.js';
import { mockRun } from './mock_engine.js';

/**
 * base: absolute URL of the engine directory (it ends with "/").
 * mock: use mock_engine.js and skip the hash check.
 * targets, M: needed by the mock only (the worker passes them from the campaign).
 */
export async function loadEngine({ base, sha256Wasm, mock, targets = [], M = 1 }) {
  if (mock) {
    return {
      async runPart(N, R, P) {
        return mockRun(N, R, P, targets, M);
      },
    };
  }

  const res = await fetch(base + 'check42.wasm', { cache: 'no-store' });
  if (!res.ok) throw new Error(`cannot fetch engine: HTTP ${res.status}`);
  const bytes = await res.arrayBuffer();
  if ((await sha256Hex(new Uint8Array(bytes))) !== sha256Wasm) throw new Error('engine hash mismatch');
  const mod = await WebAssembly.compile(bytes);
  const createCheck42 = (await import(base + 'check42.mjs')).default;

  return {
    async runPart(N, R, P) {
      const out = [];
      const err = [];
      const m = await createCheck42({
        print: s => out.push(s),
        printErr: s => err.push(s),
        instantiateWasm: (imports, ok) => {
          WebAssembly.instantiate(mod, imports).then(i => ok(i));
          return {};
        },
      });
      const exit = m.callMain([String(N), String(R)].concat(P ? ['1'] : []));
      return { N, R, P, exit, stdout: linesText(out), stderr: linesText(err) };
    },
  };
}
