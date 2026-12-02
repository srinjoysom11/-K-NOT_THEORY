// Connects the page to App events (spec 4.9).  Display only: no protocol logic lives here.
// Test hooks (used by tests/e2e.cjs): window.__app, window.__events (every App event, in order),
// window.__lastSealed (the sealed file text).
import { readConfig } from './config.js';
import { openStore } from './store.js';
import { App } from './app.js';

const $ = id => document.getElementById(id);
const EVENT_TYPES = ['campaign', 'status', 'nothing', 'progress', 'sealed', 'submitted', 'stopped', 'error'];
const LOG_MAX = 20;

const config = readConfig(window.location);
const store = await openStore();
const app = new App(config, store);
window.__app = app;
window.__events = [];

const logLines = [];
let busy = false;
let runStartedAt = 0;
let ticker = null;
let blobUrl = null;

function log(text) {
  logLines.push(`${new Date().toLocaleTimeString()}  ${text}`);
  while (logLines.length > LOG_MAX) logLines.shift();
  $('log').textContent = logLines.join('\n');
}

function formatElapsed(ms) {
  const s = Math.floor(ms / 1000);
  return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, '0')}`;
}

function tick() {
  $('elapsed').textContent = formatElapsed(Date.now() - runStartedAt);
}

function refreshButtons() {
  $('start').disabled = busy || !!app.sealed;
  $('stop').disabled = !busy;
  $('account').disabled = busy;
  $('threads').disabled = busy;
}

function setBusy(value) {
  busy = value;
  if (busy) {
    runStartedAt = Date.now();
    tick();
    ticker = setInterval(tick, 1000);
  } else if (ticker) {
    clearInterval(ticker);
    ticker = null;
  }
  refreshButtons();
}

function showError(message) {
  $('error').textContent = message;
}

async function startRun() {
  const input = $('account');
  if (!input.checkValidity()) {
    input.reportValidity();
    return;
  }
  showError('');
  const account = input.value.trim();
  const threads = Number($('threads').value);
  setBusy(true);
  try {
    await app.start(account, threads);
  } finally {
    setBusy(false);
  }
}

function renderCampaign(c) {
  const nWus = Math.ceil(c.M / c.wu_size);
  $('campaign-name').textContent =
    `Campaign ${c.id}: N = ${c.N}, ${c.M} parts, ${nWus} work units of up to ${c.wu_size} parts.`;
}

function renderStatus(s) {
  $('acc').textContent = `${s.accepted} of ${s.n_wus} work units accepted.`;
  $('generated').textContent = `Status generated ${s.generated}.`;
  const list = $('credit');
  list.replaceChildren();
  const top = Object.entries(s.credit || {})
    .sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]))
    .slice(0, 20);
  for (const [name, n] of top) {
    const li = document.createElement('li');
    li.textContent = `${name}: ${n}`;
    list.appendChild(li);
  }
}

function showSealed({ filename, text, issueUrl }) {
  if (blobUrl) URL.revokeObjectURL(blobUrl);
  blobUrl = URL.createObjectURL(new Blob([text], { type: 'application/json' }));
  const dl = $('download');
  dl.href = blobUrl;
  dl.download = filename;
  dl.textContent = `Download ${filename}`;
  const issue = $('issue');
  issue.href = issueUrl;
  $('sealed-section').hidden = false;
  window.__lastSealed = text;
}

function hideSealed() {
  $('sealed-section').hidden = true;
  if (blobUrl) URL.revokeObjectURL(blobUrl);
  blobUrl = null;
}

// Every event: record it for the tests, log it for the reader, and update the display.
for (const type of EVENT_TYPES) {
  app.addEventListener(type, ev => {
    window.__events.push({ type, detail: ev.detail });
    switch (type) {
      case 'campaign':
        renderCampaign(ev.detail.campaign);
        break;
      case 'status':
        renderStatus(ev.detail.status);
        break;
      case 'nothing':
        log('no work unit is open for you right now');
        break;
      case 'progress': {
        const { wu, done, total } = ev.detail;
        $('wu').textContent = String(wu);
        $('bar').max = Math.max(1, total);
        $('bar').value = done;
        $('parts-text').textContent = `${done} of ${total} parts`;
        log(`work unit ${wu}: ${done} of ${total} parts done`);
        break;
      }
      case 'sealed':
        log('work unit sealed. Download the file and attach it to the issue.');
        showSealed(ev.detail);
        break;
      case 'submitted':
        log('submitted. Starting the next work unit.');
        hideSealed();
        break;
      case 'stopped':
        log('stopped. Saved parts are kept.');
        break;
      case 'error':
        log(`error: ${ev.detail.message}`);
        showError(ev.detail.message);
        break;
    }
  });
}

$('start').addEventListener('click', () => { startRun(); });
$('stop').addEventListener('click', () => app.stop());
$('submitted').addEventListener('click', async () => {
  await app.submitted();
  await startRun();
});

$('threads').max = String(Math.max(1, navigator.hardwareConcurrency || 1));
$('threads').value = String(config.threads);
const syncThreads = () => { $('threads-out').textContent = $('threads').value; };
$('threads').addEventListener('input', syncThreads);
syncThreads();

const savedAccount = await store.getMeta('account');
if (typeof savedAccount === 'string') $('account').value = savedAccount;

refreshButtons();
await app.load();
