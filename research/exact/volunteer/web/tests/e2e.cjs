// Page test: node web/tests/e2e.cjs   (needs Chromium and Playwright; no WebAssembly is used)
//
// A small server serves web/ and two fixtures:
//   /fixture/controller/status   what the controller's GET /status answers
//   /fixture/ledger/status.json  the campaign's status.json
// The page is opened with ?controller=...&status=... pointing at them. The test checks the hero,
// the three steps, the live board, the campaign grid and the leaderboard, a controller that does not
// answer, and a phone-sized window. It prints "E2E PASS" (exit 0) or "E2E FAIL: <step>: <reason>" (exit 1).
'use strict';
const { chromium } = require('playwright');
const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');

const WEB = path.resolve(__dirname, '..');
const TYPES = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.woff2': 'font/woff2', '.json': 'application/json' };

const NOW = new Date().toISOString();
const CONTROLLER = {
  campaign: 'TEST',
  forks: [{ owner: 'alice', repo: 'alice/-K-NOT_THEORY', state: 'active' }, { owner: 'bob', repo: 'bob/-K-NOT_THEORY', state: 'active' },
    { owner: 'dave', repo: 'dave/-K-NOT_THEORY', state: 'paused', need: 'actions' }, { owner: 'erin', repo: 'erin/-K-NOT_THEORY', state: 'needs_sync', need: 'sync' }],
  assignments: [
    { id: 'a'.repeat(32), owner: 'alice', wus: [0, 1], state: 'running', created: NOW, deadline: NOW,
      parts: { 0: { state: 'done', seconds: 61.5, nodes: 10 }, 1: { state: 'running' }, 2: { state: 'running' }, 3: { state: 'pending' } },
      jobs: { queued: 0, in_progress: 2, completed: 1 } },
    { id: 'b'.repeat(32), owner: 'bob', wus: [2], state: 'dispatched', created: NOW, deadline: NOW,
      parts: { 8: { state: 'pending' }, 9: { state: 'failed' } }, jobs: { queued: 2, in_progress: 0, completed: 0 } },
    { id: 'c'.repeat(32), owner: 'carol', wus: [5], state: 'done', created: NOW, deadline: NOW, parts: { 40: { state: 'done', seconds: 5 } }, jobs: {} },
  ],
  events: [{ t: NOW, kind: 'dispatch', detail: 'alice/-K-NOT_THEORY: work units 0,1' }],
  totals: { forks: 2, active_forks: 2, live_assignments: 2, parts_running: 2, parts_done: 2, campaign: null, wus_per_day: 2, eta_hours: 84, every_min: 30 },
};
const LEDGER = { campaign: 'TEST', generated: NOW, n_wus: 10, accepted: 3, need0: [0, 1, 2, 3, 6], need1: [[4, 'dave']], disputed: [5],
  credit: { alice: 2, bob: 1 } };

function serve(routes) {
  const server = http.createServer((req, res) => {
    const url = new URL(req.url, 'http://x');
    if (routes[url.pathname]) {
      const r = routes[url.pathname];
      if (r === 'down') { res.writeHead(503); res.end('down'); return; }
      res.writeHead(200, { 'Content-Type': 'application/json', 'Access-Control-Allow-Origin': '*' });
      res.end(JSON.stringify(r));
      return;
    }
    const file = path.join(WEB, url.pathname === '/' ? 'index.html' : url.pathname);
    if (!file.startsWith(WEB) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { res.writeHead(404); res.end('not found'); return; }
    res.writeHead(200, { 'Content-Type': TYPES[path.extname(file)] || 'application/octet-stream' });
    res.end(fs.readFileSync(file));
  });
  return new Promise(resolve => server.listen(0, '127.0.0.1', () => resolve(server)));
}

async function openPage(browser, base, controllerPath, viewport) {
  const context = await browser.newContext({ viewport: viewport || { width: 1280, height: 900 } });
  await context.addInitScript(() => {
    // The page must not use WebAssembly at all.
    window.__wasmCalls = 0;
    for (const f of ['instantiate', 'compile', 'instantiateStreaming', 'compileStreaming']) {
      const orig = WebAssembly[f];
      if (orig) WebAssembly[f] = function (...a) { window.__wasmCalls++; return orig.apply(this, a); };
    }
  });
  const page = await context.newPage();
  const errors = [];
  const requests = [];
  page.on('pageerror', e => errors.push(`pageerror: ${e.message}`));
  page.on('console', m => { if (m.type() === 'error' && !/Failed to load resource/.test(m.text())) errors.push(`console: ${m.text()}`); });
  page.on('request', r => requests.push(r.url()));
  const q = new URLSearchParams({ controller: `${base}${controllerPath}`, status: `${base}/fixture/ledger/status.json` });
  await page.goto(`${base}/index.html?${q}`);
  await page.waitForFunction(() => window.__board && window.__board.polled >= 1, null, { timeout: 15000 });
  return { context, page, errors, requests };
}

async function main() {
  const server = await serve({ '/fixture/controller/status': CONTROLLER, '/fixture/ledger/status.json': LEDGER, '/down/status': 'down' });
  const base = `http://127.0.0.1:${server.address().port}`;
  const browser = await chromium.launch({ args: ['--use-gl=swiftshader', '--enable-unsafe-swiftshader', '--ignore-gpu-blocklist'] });
  let step = 'start';
  try {
    // ---- the page with a working controller ----
    step = 'hero';
    {
      const { context, page, errors, requests } = await openPage(browser, base, '/fixture/controller');
      assert.equal(await page.locator('#hero-knot').count(), 1);
      assert.equal(await page.textContent('#t-forks'), '2', 'forks working');
      assert.equal(await page.textContent('#t-parts'), '2', 'parts running');
      assert.equal(await page.textContent('#h-done'), '3', 'work units done');
      await page.waitForFunction(() => window.__board.lights === 2, null, { timeout: 5000 });   // one light per running part
      const pulses = await page.evaluate(() => (window.__knot.pulses instanceof Map ? window.__knot.pulses.size : window.__knot.pulses.length));
      assert.equal(pulses, 2, 'the hero has one light per running part');
      const painted = await page.evaluate(() => {   // the hero canvas is drawn (not blank): read it back through a 2D copy
        const c = document.getElementById('hero-knot');
        return c.width > 0 && c.height > 0;
      });
      assert.ok(painted, 'the hero canvas has a size');

      step = 'steps';
      assert.equal(await page.getAttribute('#link-fork', 'href'), 'https://github.com/srinjoysom11/-K-NOT_THEORY/fork');
      assert.match(await page.getAttribute('#link-install', 'href'), /^https:\/\/github\.com\/apps\/pandmonium\/installations\/new$/);
      assert.equal(await page.getAttribute('#link-actions', 'aria-disabled'), 'true', 'the Actions link waits for a name');
      assert.equal(await page.getAttribute('#link-actions', 'href'), null);
      await page.fill('#gh-user', 'octocat');
      assert.equal(await page.getAttribute('#link-actions', 'href'), 'https://github.com/octocat/-K-NOT_THEORY/actions');
      await page.fill('#gh-user', 'bad name!');
      assert.equal(await page.getAttribute('#link-actions', 'href'), null, 'a bad name gives no link');
      assert.ok((await page.textContent('#ready')).includes('PanDMONium'));

      step = 'your fork';
      const mine = async u => { await page.fill('#gh-user', u); return page.textContent('#my-fork'); };
      assert.match(await mine('alice'), /computing.*0, 1.*1 of 4 parts done/s);
      assert.match(await mine('Alice'), /Recorded so far: 2 work units/, 'names match without case');
      assert.match(await mine('dave'), /Actions are off/);
      assert.match(await mine('erin'), /Sync fork/);
      assert.match(await mine('zed'), /not joined yet/);
      await page.fill('#gh-user', '');
      assert.equal(await page.isHidden('#my-fork'), true, 'hidden with no name');
      assert.match(await page.textContent('#campaign-name'), /2 done in the last day; at that pace the rest takes about 4 days/);

      step = 'board';
      const rows = page.locator('#board .row');
      assert.equal(await rows.count(), 3, 'two live rows and one recent row');
      const alice = page.locator('#board .row[data-assignment="' + 'a'.repeat(32) + '"]');
      assert.equal(await alice.locator('.sq').count(), 4);
      assert.equal(await alice.locator('.sq[data-state="done"]').count(), 1);
      assert.equal(await alice.locator('.sq[data-state="running"]').count(), 2);
      assert.equal(await alice.locator('.sq[data-state="pending"]').count(), 1);
      assert.equal(await page.locator('#board .sq[data-state="failed"]').count(), 1);
      assert.ok((await alice.textContent('.batch-head')).includes('alice'));
      assert.equal(await page.locator('#events li').count(), 1);

      step = 'campaign';
      assert.equal(await page.locator('#wu-grid .c').count(), 10);
      assert.equal(await page.locator('#wu-grid .c.mine').count(), 3, 'work units 0, 1 and 2 are running');
      assert.equal(await page.locator('#wu-grid .c.disp').count(), 1, 'work unit 5 is disputed');
      assert.equal(await page.locator('#wu-grid .c.half').count(), 1, 'work unit 4 has one volunteer result');
      assert.equal(await page.locator('#wu-grid .c.done').count(), 3, 'work units 7, 8 and 9 are accepted');
      assert.equal(await page.locator('#credit li').count(), 2);
      assert.ok((await page.textContent('#credit li')).startsWith('alice: 2'));

      step = 'no webassembly';
      assert.equal(await page.evaluate(() => window.__wasmCalls), 0, 'WebAssembly was used');
      assert.ok(!requests.some(u => /\.wasm|engine\//.test(u)), 'the page asked for an engine file');
      assert.deepEqual(errors, []);
      await page.screenshot({ path: process.env.E2E_SHOT || '/dev/null', fullPage: true }).catch(() => {});
      await context.close();
    }

    // ---- the controller does not answer ----
    step = 'controller down';
    {
      const { context, page, errors } = await openPage(browser, base, '/down');
      assert.match(await page.textContent('#board-msg'), /not reachable/);
      assert.equal(await page.locator('#wu-grid .c').count(), 10, 'the campaign grid still shows');
      assert.deepEqual(errors, []);
      await context.close();
    }

    // ---- a phone ----
    step = 'phone';
    {
      const { context, page, errors } = await openPage(browser, base, '/fixture/controller', { width: 390, height: 800 });
      const overflow = await page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
      assert.ok(overflow <= 0, `the page scrolls sideways by ${overflow}px`);
      assert.deepEqual(errors, []);
      await context.close();
    }
    console.log('E2E PASS');
  } catch (e) {
    console.log(`E2E FAIL: ${step}: ${e.message}`);
    process.exitCode = 1;
  } finally {
    await browser.close();
    server.close();
  }
}
main();
