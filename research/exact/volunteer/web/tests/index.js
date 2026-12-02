// Entry point for `node --test web/tests/`: Node 22 runs a directory argument as one file, so this
// file imports every *.test.mjs file, and their tests join this run.
const files = ['contract', 'chooser', 'formats', 'mock', 'meter', 'forward'].map(n => `./${n}.test.mjs`);
await Promise.all(files.map(f => import(f)));
