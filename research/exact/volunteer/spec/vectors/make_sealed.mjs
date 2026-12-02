// Regenerates sealed_by_js.vres.txt (run from this directory: node make_sealed.mjs)
import fs from 'node:fs';
import { seal } from '../../web/js/seal.js';
const pub = JSON.parse(fs.readFileSync('TEST_ONLY_key.pub.jwk'));
const sub = JSON.parse(fs.readFileSync('submission_n24.json'));
fs.writeFileSync('sealed_by_js.vres.txt', JSON.stringify(await seal(pub, sub.campaign, sub)));
