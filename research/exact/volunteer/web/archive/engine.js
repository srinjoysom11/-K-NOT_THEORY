// The engine, used inside the worker only (spec 4.4).
import { sha256Hex, linesText } from '../js/formats.js';
import { mockRunArgs } from '../js/mock_engine.js';

/**
 * base: absolute URL of the engine directory (it ends with "/").
 * mock: use mock_engine.js and skip the hash check.
 * targets, M: needed by the mock only (the worker passes them from the campaign).
 */
export async function loadEngine({ base, sha256Wasm, mock, targets = [], M = 1 }) {
  if (mock) {
    return {
      async run(args) {
        const t0 = performance.now();
        // The mock waits a little, so that the live display has something to show in tests.
        const R = Number(args[0] === 'enum' || args[0] === 'sub' ? args[2] : args[1]);
        await new Promise(r => setTimeout(r, (args[0] === 'enum' ? 40 : 150) + 50 * (R % 4)));
        return { out: mockRunArgs(args, targets, M), ms: performance.now() - t0, memBytes: 0 };
      },
    };
  }

  const res = await fetch(base + 'check42.wasm', { cache: 'no-cache' });
  if (!res.ok) throw new Error(`cannot fetch engine: HTTP ${res.status}`);
  const bytes = await res.arrayBuffer();
  if ((await sha256Hex(new Uint8Array(bytes))) !== sha256Wasm) throw new Error('engine hash mismatch');
  const mod = await WebAssembly.compile(bytes);
  const createCheck42 = (await import(base + 'check42.mjs')).default;

  return {
    /** Runs `check42 args...` on a fresh instance.  Returns {out: {exit, stdout, stderr}, ms,
     *  memBytes}: out is what check42 prints; ms (wall time) and memBytes (final WebAssembly memory
     *  size) are for the display only. */
    async run(args) {
      const out = [];
      const err = [];
      let instance = null;
      const t0 = performance.now();
      const m = await createCheck42({
        print: s => out.push(s),
        printErr: s => err.push(s),
        instantiateWasm: (imports, ok) => {
          WebAssembly.instantiate(mod, imports).then(i => { instance = i; ok(i); });
          return {};
        },
      });
      const exit = m.callMain(args.map(String));
      // The memory export has a minified name: take the export that is a Memory.
      const mem = Object.values(instance?.exports || {}).find(x => x instanceof WebAssembly.Memory);
      const memBytes = mem ? mem.buffer.byteLength : 0;
      return { out: { exit, stdout: linesText(out), stderr: linesText(err) },
        ms: performance.now() - t0, memBytes };
    },
  };
}
