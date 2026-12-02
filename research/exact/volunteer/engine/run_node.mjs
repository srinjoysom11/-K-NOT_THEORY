// Run the WebAssembly check42 under Node exactly like the native program:
//   node engine/run_node.mjs N R [P]
// stdout and stderr receive the same bytes as from native check42; the exit code is the same.
import createCheck42 from './dist/check42.mjs';
const out = [], err = [];
const m = await createCheck42({ print: s => out.push(s), printErr: s => err.push(s) });
const code = m.callMain(process.argv.slice(2));
process.stdout.write(out.map(s => s + '\n').join(''));
process.stderr.write(err.map(s => s + '\n').join(''));
process.exitCode = code;
