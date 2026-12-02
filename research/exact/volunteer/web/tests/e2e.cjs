// End-to-end runs of the page in Chromium (spec 4.10).   node web/tests/e2e.cjs
//
// The server root is volunteer/ (not web/): the real engine lives in volunteer/engine/dist, and run 2
// reaches it with engine=../engine/dist/ from the page at /web/index.html.  Everything else is
// served from there too (web/, web/tests/fixtures/).
// Runs: 1 mock, 2 real engine (only if engine/dist exists), 3 tamper, 4 resume.
// Prints "E2E PASS" (exit 0), or "E2E FAIL: <step>: <reason>" (exit 1).
'use strict';
const { chromium } = require('playwright');
const { spawn, spawnSync } = require('node:child_process');
const fs = require('node:fs');
const net = require('node:net');
const os = require('node:os');
const path = require('node:path');
const { pathToFileURL } = require('node:url');
const assert = require('node:assert/strict');

const WEB = path.resolve(__dirname, '..');
const VOL = path.resolve(WEB, '..');
const FIX = path.join(__dirname, 'fixtures');
const OPEN_ENV = path.join(FIX, 'open_envelope.py');
const CHECK_PART = path.join(FIX, 'check_part.py');
const NATIVE = path.resolve(VOL, '..', 'lean44', 'ci', '.lake', 'build', 'bin', 'check42');
const STEP_TIMEOUT = 120000;

let C;                    // the campaign builder (ES module, loaded below)
let PY_DIR, TEST_PRIV_FILE, ENGINE_DIST;

function log(msg) {
  console.log(msg);
}

function freePort() {
  return new Promise((resolve, reject) => {
    const s = net.createServer();
    s.on('error', reject);
    s.listen(0, '127.0.0.1', () => {
      const port = s.address().port;
      s.close(() => resolve(port));
    });
  });
}

async function waitHttp(url) {
  const until = Date.now() + 10000;
  for (;;) {
    try {
      const r = await fetch(url);
      if (r.ok) return;
    } catch (_) { /* not up yet */ }
    if (Date.now() > until) throw new Error(`server did not answer at ${url}`);
    await new Promise(r => setTimeout(r, 100));
  }
}

/** Write the two generated campaigns (see fixtures/.gitignore). */
function writeFixtures() {
  const single = C.makeCampaign({ id: 'TEST-N24', N: 24, M: 1, wu_size: 1 });
  const resume = C.makeCampaign({ id: 'TEST-N24', N: 24, M: 2, wu_size: 2 });
  fs.writeFileSync(path.join(FIX, 'campaign_test.json'), JSON.stringify(single, null, 1));
  fs.writeFileSync(path.join(FIX, 'campaign_resume.json'), JSON.stringify(resume, null, 1));
}

function pageUrl(base, params) {
  return `${base}/web/index.html?${new URLSearchParams(params).toString()}`;
}

/** Decrypt an envelope with the TEST key.  Returns {status, stdout, stderr}. */
function openEnvelopeText(text) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'kv-e2e-'));
  try {
    const file = path.join(dir, 'env.vres.txt');
    fs.writeFileSync(file, text);
    const r = spawnSync('python3', ['-I', OPEN_ENV, PY_DIR, TEST_PRIV_FILE, file], { encoding: 'utf8' });
    return { status: r.status, stdout: r.stdout, stderr: r.stderr };
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

function decryptOrThrow(text) {
  const r = openEnvelopeText(text);
  assert.equal(r.status, 0, `open_envelope failed: ${r.stderr}`);
  return JSON.parse(r.stdout);
}

/** agent P's check_part on one part of the sealed submission.  Returns the list of errors. */
function checkPartErrors(campaignJson, part) {
  const r = spawnSync('python3', ['-I', CHECK_PART, PY_DIR],
    { input: JSON.stringify({ campaign: campaignJson, part, R: part.R }), encoding: 'utf8' });
  assert.ok(r.stdout, `check_part printed nothing: ${r.stderr}`);
  return JSON.parse(r.stdout).errors;
}

function campaignFile(name) {
  return JSON.parse(fs.readFileSync(path.join(FIX, name), 'utf8'));
}

async function openPage(browser, params, base, errors) {
  const context = await browser.newContext();
  const page = await context.newPage();
  page.on('pageerror', e => errors.push(`pageerror: ${e.message}`));
  page.on('console', m => {
    if (m.type() === 'error' && !/Failed to load resource/.test(m.text())) errors.push(`console: ${m.text()}`);
  });
  await page.goto(pageUrl(base, params));
  await page.waitForFunction(() => window.__events && window.__events.some(e => e.type === 'campaign' || e.type === 'error'),
    null, { timeout: STEP_TIMEOUT });
  return { context, page };
}

function sealedEnvelope(page) {
  return page.evaluate(() => window.__lastSealed);
}

// ----------------------------------------------------------------------------------------------
async function run1(browser, base, errors, state) {
  const { context, page } = await openPage(browser, {
    campaign: 'tests/fixtures/campaign_test.json', status: 'tests/fixtures/status_test.json',
    mock: '1', threads: '1',
  }, base, errors);
  try {
    await page.fill('#account', 'test-user');
    await page.click('#start');
    await page.waitForSelector('#download', { state: 'visible', timeout: STEP_TIMEOUT });
    const text = await sealedEnvelope(page);
    assert.ok(text, 'window.__lastSealed is empty');
    const { campaign, submission } = decryptOrThrow(text);
    assert.equal(campaign, 'TEST-N24');
    assert.equal(submission.account, 'test-user');
    assert.equal(submission.wu, 0);
    assert.equal(submission.client, 'wasm-1');
    assert.equal(submission.parts.length, 1, 'one part expected');
    assert.equal(submission.parts[0].R, 0);
    const cj = campaignFile('campaign_test.json');
    if (fs.existsSync(path.join(PY_DIR, 'volunteer', 'checks.py'))) {
      const errs = checkPartErrors(cj, submission.parts[0]);
      assert.deepEqual(errs, [], 'check_part errors');
      log('  check_part: OK');
    } else {
      log('  check_part: skipped (checks.py does not exist)');
    }
    state.envelope = text;
    assert.deepEqual(errors, [], 'page errors');
  } finally {
    await context.close();
  }
}

async function run2(browser, base, errors) {
  const { context, page } = await openPage(browser, {
    campaign: 'tests/fixtures/campaign_test.json', status: 'tests/fixtures/status_test.json',
    engine: '../engine/dist/', threads: '1',
  }, base, errors);
  try {
    await page.fill('#account', 'test-user');
    await page.click('#start');
    await page.waitForSelector('#download', { state: 'visible', timeout: STEP_TIMEOUT });
    const { submission } = decryptOrThrow(await sealedEnvelope(page));
    const part = submission.parts[0];
    const nat = spawnSync(NATIVE, ['24', '0'], { encoding: 'buffer' });
    assert.equal(nat.status, 0, 'native check42 24 0 failed');
    assert.equal(part.exit, 0);
    assert.equal(part.stdout, nat.stdout.toString('utf8'), 'stdout differs from native');
    assert.equal(part.stderr, nat.stderr.toString('utf8'), 'stderr differs from native');
    log('  part byte-identical to native check42 24 0');
    assert.deepEqual(errors, [], 'page errors');
  } finally {
    await context.close();
  }
}

async function run3(state) {
  const env = JSON.parse(state.envelope);
  const i = 10;
  const c = env.ct[i];
  env.ct = env.ct.slice(0, i) + (c === 'A' ? 'B' : 'A') + env.ct.slice(i + 1);
  const r = openEnvelopeText(JSON.stringify(env));
  assert.notEqual(r.status, 0, 'a tampered envelope was opened');
  assert.match(r.stderr, /SealError/, 'the tampered envelope did not raise SealError');
  log('  one base64 character changed: open_envelope raised SealError');
}

async function run4(browser, base, errors) {
  const params = {
    campaign: 'tests/fixtures/campaign_resume.json', status: 'tests/fixtures/status_test.json',
    mock: '1', threads: '1',
  };
  // Page 1: stop as soon as the first part is saved.  The stop happens inside the progress
  // listener, so the second part is never saved (App saves parts one at a time).
  const { context, page } = await openPage(browser, params, base, errors);
  try {
    await page.evaluate(() => {
      window.__app.addEventListener('progress', e => {
        if (e.detail.done === 1) window.__app.stop();
      });
    });
    await page.fill('#account', 'test-user');
    await page.click('#start');
    await page.waitForFunction(() => window.__events.some(e => e.type === 'stopped'), null,
      { timeout: STEP_TIMEOUT });
    const types1 = await page.evaluate(() => window.__events.map(e => e.type));
    assert.ok(!types1.includes('sealed'), 'the first page must not seal');

    // Page 2: reload the same page (same browser profile, so IndexedDB keeps part 0). Start again.
    // Only the missing part may run.
    await page.reload();
    await page.waitForFunction(() => window.__events && window.__events.some(e => e.type === 'campaign' || e.type === 'error'),
      null, { timeout: STEP_TIMEOUT });
    await page.fill('#account', 'test-user');
    await page.click('#start');
    await page.waitForSelector('#download', { state: 'visible', timeout: STEP_TIMEOUT });
    const progress = await page.evaluate(() =>
      window.__events.filter(e => e.type === 'progress').map(e => e.detail));
    assert.deepEqual(progress.map(p => p.done), [1, 2], `progress events: ${JSON.stringify(progress)}`);
    assert.ok(progress.every(p => p.wu === 0 && p.total === 2), 'wrong work unit or total');
    const { submission } = decryptOrThrow(await sealedEnvelope(page));
    assert.deepEqual(submission.parts.map(p => p.R), [0, 1], 'sealed submission must hold 2 parts');
    log('  page 2 ran only the missing part (progress events: done 1, then done 2)');
    assert.deepEqual(errors, [], 'page errors');
  } finally {
    await context.close();
  }
}

// ----------------------------------------------------------------------------------------------
async function main() {
  C = await import(pathToFileURL(path.join(FIX, 'campaign.mjs')).href);
  PY_DIR = C.PY_DIR;
  TEST_PRIV_FILE = C.TEST_PRIV_FILE;
  ENGINE_DIST = C.ENGINE_DIST;
  const haveEngine = fs.existsSync(path.join(ENGINE_DIST, 'check42.wasm'));

  let server = null;
  let browser = null;
  let step = 'setup';
  const errors = [];
  const state = {};
  try {
    writeFixtures();
    const port = await freePort();
    const base = `http://127.0.0.1:${port}`;
    server = spawn('python3', ['-m', 'http.server', String(port), '--bind', '127.0.0.1'],
      { cwd: VOL, stdio: 'ignore' });
    await waitHttp(`${base}/web/index.html`);
    browser = await chromium.launch();

    const runs = [
      ['run 1 (mock)', () => run1(browser, base, errors, state)],
      ['run 2 (real engine)', () => run2(browser, base, errors), !haveEngine],
      ['run 3 (tamper)', () => run3(state)],
      ['run 4 (resume)', () => run4(browser, base, errors)],
    ];
    for (const [name, fn, skip] of runs) {
      step = name;
      if (skip) {
        log(`${name}: skipped (engine/dist/check42.wasm does not exist)`);
        continue;
      }
      log(`${name}`);
      errors.length = 0;
      await fn();
      log(`${name}: ok`);
    }
    console.log('E2E PASS');
    process.exitCode = 0;
  } catch (e) {
    console.log(`E2E FAIL: ${step}: ${e.message}`);
    process.exitCode = 1;
  } finally {
    if (browser) await browser.close();
    if (server) server.kill();
  }
}

main();
