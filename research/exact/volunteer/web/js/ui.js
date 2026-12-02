// Connects the page to App events (spec 4.9), the device check, the live meter and the settings.
// Display only: no protocol logic lives here.
// Test hooks (used by tests/e2e.cjs): window.__app, window.__events (every App event, in order),
// window.__lastSealed (the sealed file text), window.__meter.
import { readConfig } from './config.js';
import { openStore } from './store.js';
import { App } from './app.js';
import { Meter } from './meter.js';
import { runSelfTest } from './selftest.js';
import { loadAuthConfig, beginSignIn, completeSignIn, currentAuth, signOut, getToken } from './auth.js';
import { Forwarder } from './forward.js';
import { KnotView } from './knot.js';

const $ = id => document.getElementById(id);
const EVENT_TYPES = ['campaign', 'status', 'nothing', 'progress', 'plan', 'lane', 'part-start', 'part-done',
  'retry', 'threads', 'forwarding', 'forwarded', 'sealed', 'submitted', 'stopped', 'error'];
const LOG_MAX = 200;
const CHECK_MAX_AGE_MS = 7 * 24 * 3600 * 1000;   // the device check is redone after a week
const STATUS_POLL_MS = 3 * 60 * 1000;

const config = readConfig(window.location);
const store = await openStore();
const app = new App(config, store);
const meter = new Meter();
window.__app = app;
window.__events = [];
window.__meter = meter;

const cores = Math.max(1, navigator.hardwareConcurrency || 2);
const settings = Object.assign({ effort: 'balanced', custom: Math.max(1, Math.floor(cores / 2)),
  awake: false, battery: false, auto: true, window: 600 }, (await store.getMeta('settings')) || {});
let preflight = (await store.getMeta('preflight')) || null;   // {sha, when, ok, rates, rec, cores}
let stats = Object.assign({ sec: 0, parts: 0, wus: 0 }, (await store.getMeta('stats')) || {});
let sessionBase = 0;           // meter.threadSeconds() already added to stats.sec

let busy = false;              // a run (or the check before it) is in progress
let checking = false;
let blobUrl = null;
let wakeLock = null;
let pausedForBattery = false;
let currentWu = null;
let hiddenSince = null;
let signedInAs = null;          // GitHub login when signed in (results are forwarded)
let authCfg = null;
const sentParts = new Set();     // parts of the current batch that are on GitHub
let stateKind = 'idle';
const knot = new KnotView($('hero-knot'));
window.__knot = knot;
const reduceMotion = matchMedia('(prefers-reduced-motion: reduce)').matches;

// ---- small helpers ----------------------------------------------------------------------------
const logLines = [];
function log(text) {
  logLines.push(`${new Date().toLocaleTimeString()}  ${text}`);
  while (logLines.length > LOG_MAX) logLines.shift();
  $('log').textContent = logLines.join('\n');
}
function hms(sec) {
  const s = Math.max(0, Math.floor(sec));
  return `${Math.floor(s / 3600)}:${String(Math.floor(s / 60) % 60).padStart(2, '0')}:${String(s % 60).padStart(2, '0')}`;
}
function ms(msv) {
  const s = Math.max(0, Math.round(msv / 1000));
  return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, '0')}`;
}
const pl = (n, w, ws = w + 's') => `${n} ${n === 1 ? w : ws}`;
function bump(el) { el.classList.remove('bump'); void el.offsetWidth; el.classList.add('bump'); }
const saveSettings = () => store.setMeta('settings', settings).catch(() => {});
function showError(message) { $('error').textContent = message; }

function setState(kind, text) {
  stateKind = kind;
  $('state-line').querySelector('.dot').className = `dot ${kind}`;
  $('state-text').textContent = text;
  $('d-dot').className = `dot ${kind}`;
  $('d-text').textContent = kind === 'run' ? 'Working' : kind === 'warn' ? 'Needs you' : 'Paused';
  setFavicon();
}

// ---- tab title, favicon, dock: the state is visible from another tab and from anywhere on the page
const FAV = { run: '#009e73', warn: '#d55e00', idle: '#0072b2' };
let favKey = '';
function setFavicon() {
  const frac = squares.size ? [...squares.values()].filter(d => d.classList.contains('saved')).length / squares.size : 0;
  const key = `${stateKind}:${busy ? Math.round(frac * 8) : -1}`;
  if (key === favKey) return;
  favKey = key;
  // a lattice square in the state colour; while running, a white bar fills up with the batch
  const bar = busy ? `<rect x='2' y='11' width='${Math.max(1, Math.round(12 * frac))}' height='3' fill='white'/>` : '';
  const svg = `<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 16 16'><rect width='16' height='16' fill='${FAV[stateKind] || FAV.idle}'/>`
    + `<rect x='2' y='2' width='12' height='7' fill='none' stroke='white' stroke-width='1.5'/>${bar}</svg>`;
  $('favicon').href = 'data:image/svg+xml,' + encodeURIComponent(svg);
}
const BASE_TITLE = document.title;
function renderTitleAndDock(sec) {
  document.title = busy ? `${hms(sec)} \u00b7 ${pl(meter.parts, 'part')} \u00b7 ${BASE_TITLE}` : BASE_TITLE;
  $('d-time').textContent = hms(sec);
  $('d-parts').textContent = pl(meter.parts, 'part');
  $('dock').hidden = !(busy && !liveInView);
}
let liveInView = true;
new IntersectionObserver(es => { liveInView = es[0].isIntersecting; $('dock').hidden = !(busy && !liveInView); },
  { threshold: 0.08 }).observe($('progress-section'));
$('d-pause').addEventListener('click', () => app.stop());

function refreshButtons() {
  $('start').disabled = busy || !!app.sealed;
  $('stop').disabled = !busy || checking;
  $('account').disabled = busy || !!signedInAs;
  $('check').disabled = busy;
  $('start').textContent = busy ? 'Running' : (meter.parts || currentWu !== null ? 'Resume' : 'Start');
}

// ---- threads: presets, slider and the explanation ----------------------------------------------
const engineSha = () => app.campaign?.engine?.sha256_wasm || '';
const checkValid = () => preflight && preflight.ok && preflight.sha === engineSha()
  && Date.now() - preflight.when < CHECK_MAX_AGE_MS;
const recommended = () => (checkValid() ? preflight.rec : Math.max(1, Math.floor(cores / 2)));

function threadsFor(effort) {
  const rec = recommended();
  if (effort === 'light') return 1;
  if (effort === 'balanced') return Math.max(1, Math.round(rec / 2));
  if (effort === 'full') return rec;
  return Math.min(cores, Math.max(1, settings.custom | 0));
}

function renderThreads() {
  const rec = recommended();
  const n = threadsFor(settings.effort);
  const slider = $('threads');
  slider.max = String(cores);
  slider.value = String(n);
  $('threads-out').textContent = String(n);
  $('threads-of').textContent = `of ${cores} cores reported by your browser`;
  for (const r of document.querySelectorAll('input[name="effort"]')) r.checked = r.value === settings.effort;
  $('balanced-sub').textContent = `${Math.max(1, Math.round(rec / 2))} thread${Math.round(rec / 2) > 1 ? 's' : ''}. `
    + 'Fine for working alongside.';
  $('full-sub').textContent = `${rec} thread${rec > 1 ? 's' : ''}, ${checkValid() ? 'measured best for your device' : 'a guess until the check runs'}.`;

  let help;
  if (checkValid()) {
    const r1 = preflight.rates[1];
    const parts = Object.keys(preflight.rates).map(Number).sort((a, b) => a - b)
      .map(k => `${k}: ${(preflight.rates[k] / r1).toFixed(1)}x`);
    help = `Each thread keeps one core busy. Your device check measured the speed with ${parts.join(', ')}. `
      + `So ${rec} thread${rec > 1 ? 's give' : ' gives'} almost all the speed your device has.`;
  } else {
    help = 'Each thread keeps one core busy. More threads help only while there are free cores. '
      + 'Run the device check above to measure what your device can do.';
  }
  $('threads-help').textContent = help;
  const warn = $('threads-warn');
  if (n > rec && checkValid()) {
    warn.hidden = false;
    warn.textContent = `More than ${rec} threads did not make your device faster in the test; it only makes it hotter and slower to use.`;
  } else {
    warn.hidden = true;
  }
  if (busy && app.pool && app.threads !== n) app.setThreads(n);
}

for (const r of document.querySelectorAll('input[name="effort"]')) {
  r.addEventListener('change', () => { settings.effort = r.value; saveSettings(); renderThreads(); });
}
$('threads').addEventListener('input', () => {
  settings.effort = 'custom';
  settings.custom = Number($('threads').value);
  saveSettings();
  renderThreads();
});

// ---- the device check --------------------------------------------------------------------------
function setStep(id, state, text) {
  const li = document.querySelector(`#checklist li[data-step="${id}"]`);
  if (!li) return;
  li.dataset.state = state;
  li.querySelector('.txt').textContent = text;
  if (state === 'fail' || state === 'warn') log(`check: ${text}`);
}

function renderSpeedBars() {
  const box = $('speed-bars');
  box.replaceChildren();
  if (!checkValid()) { $('speed-result').hidden = true; return; }
  const r1 = preflight.rates[1];
  const ks = Object.keys(preflight.rates).map(Number).sort((a, b) => a - b);
  const max = Math.max(...ks.map(k => preflight.rates[k] / r1));
  for (const k of ks) {
    const x = preflight.rates[k] / r1;
    const label = document.createElement('span');
    label.textContent = `${k} thread${k > 1 ? 's' : ''}`;
    const bar = document.createElement('div');
    bar.className = 'bar' + (k === preflight.rec ? ' rec' : '');
    bar.style.width = `${(100 * x) / max}%`;
    const val = document.createElement('span');
    val.textContent = `${x.toFixed(1)}x` + (k === preflight.rec ? ' (recommended)' : '');
    box.append(label, bar, val);
  }
  $('speed-result').hidden = false;
}

function showCheckDone() {
  if (!checkValid()) return;
  const when = new Date(preflight.when).toLocaleString();
  for (const li of document.querySelectorAll('#checklist li')) {
    if (!li.dataset.state) { li.dataset.state = 'ok'; li.querySelector('.txt').textContent = `passed on ${when}`; }
  }
  $('check-intro').textContent = `Passed on ${when}. Run it again if you change browser or device settings.`;
  renderSpeedBars();
}

async function runCheck() {
  if (checking) return false;
  checking = true;
  refreshButtons();
  showError('');
  for (const li of document.querySelectorAll('#checklist li')) {
    li.dataset.state = '';
    li.querySelector('.txt').textContent = 'waiting';
  }
  $('speed-result').hidden = true;
  setState('run', 'Checking your device...');
  if (!app.campaign) await app.load();
  const res = await runSelfTest({
    campaign: app.campaign, engineBase: config.engineBase, mock: config.mock, store, cores,
    deviceMemory: navigator.deviceMemory, partMb: null, onStep: setStep,
  });
  checking = false;
  if (res.ok) {
    preflight = { sha: engineSha(), when: Date.now(), ok: true, rates: res.rates, rec: res.rec, cores };
    await store.setMeta('preflight', preflight).catch(() => {});
    log(`device check passed; recommended threads: ${res.rec}`);
    $('check-intro').textContent = 'Passed. Your device is ready.';
    renderSpeedBars();
    setState('idle', 'Device check passed. Ready to start.');
  } else {
    setState('warn', 'The device check did not pass. See the list above.');
  }
  renderThreads();
  refreshButtons();
  return res.ok;
}
$('check').addEventListener('click', () => { runCheck(); });

// ---- live meter: probe, tick, graph ------------------------------------------------------------
let probe = null;
function startProbe() {
  if (probe) return;
  probe = new Worker(new URL('./probe_worker.js', import.meta.url), { type: 'module' });
  probe.onmessage = ev => { if (ev.data.type === 'sample') meter.probe(ev.data.ms, ev.data.t); };
  probe.postMessage({ type: 'start', every: 2000 });
  meter.resetBaseline();
}
function stopProbe() {
  if (probe) { probe.terminate(); probe = null; }
}

function cssVar(name) { return getComputedStyle(document.documentElement).getPropertyValue(name).trim(); }

function drawGraph() {
  const cv = $('graph');
  const dpr = window.devicePixelRatio || 1;
  const w = cv.clientWidth;
  const h = cv.clientHeight;
  if (!w || !h) return;
  if (cv.width !== Math.round(w * dpr)) { cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr); }
  const g = cv.getContext('2d');
  g.setTransform(dpr, 0, 0, dpr, 0, 0);
  g.clearRect(0, 0, w, h);
  const now = Date.now();
  const win = settings.window * 1000;
  const maxY = Math.max(cores, app.threads || 1, 1);
  const L = 26, R = 6, T = 8, B = 18;
  const x = t => L + ((t - (now - win)) / win) * (w - L - R);
  const y = v => T + (1 - v / maxY) * (h - T - B);
  const fg = cssVar('--muted'), line = cssVar('--line');
  g.font = '500 11px Archivo, "Helvetica Neue", Arial, sans-serif';
  g.fillStyle = fg;
  g.strokeStyle = line;
  g.lineWidth = 1;
  const step = maxY <= 8 ? 1 : Math.ceil(maxY / 8);
  for (let v = 0; v <= maxY; v += step) {
    g.beginPath(); g.moveTo(L, y(v) + 0.5); g.lineTo(w - R, y(v) + 0.5); g.stroke();
    g.fillText(String(v), 4, y(v) + 4);
  }
  const label = settings.window >= 3600 ? '1 hour ago' : `${settings.window / 60} min ago`;
  g.fillText(label, L, h - 4);
  g.textAlign = 'right'; g.fillText('now', w - R, h - 4); g.textAlign = 'left';

  const pts = meter.series.filter(p => p.t >= now - win - 2000);
  if (pts.length) {
    // threads working: filled steps
    const grad = g.createLinearGradient(0, T, 0, h - B);
    grad.addColorStop(0, cssVar('--busy'));
    grad.addColorStop(1, cssVar('--track'));
    g.fillStyle = grad;
    g.beginPath(); g.moveTo(x(pts[0].t), y(0));
    for (let i = 0; i < pts.length; i++) {
      const p = pts[i];
      const nx = i + 1 < pts.length ? pts[i + 1].t : now;
      if (nx - p.t > 5000) { g.lineTo(x(p.t), y(p.busy)); g.lineTo(x(p.t + 1000), y(p.busy)); g.lineTo(x(p.t + 1000), y(0)); g.lineTo(x(nx), y(0)); continue; }
      g.lineTo(x(p.t), y(p.busy)); g.lineTo(x(nx), y(p.busy));
    }
    g.lineTo(x(now), y(0)); g.closePath(); g.fill();
    // full-speed cores: line
    g.strokeStyle = cssVar('--accent'); g.lineWidth = 2;
    g.beginPath();
    pts.forEach((p, i) => (i ? g.lineTo(x(p.t), y(p.eff)) : g.moveTo(x(p.t), y(p.eff))));
    g.stroke();
  }
  // saved parts: green ticks
  g.fillStyle = cssVar('--ok');
  for (const m of meter.marks) if (m.t >= now - win) g.fillRect(x(m.t) - 1, T, 2, h - T - B);
  // hover: a crosshair and the values at that moment
  const tip = graphTip();
  if (hoverX !== null && hoverX >= L && hoverX <= w - R && pts.length) {
    const t = now - win + ((hoverX - L) / (w - L - R)) * win;
    let best = null;
    for (const p of pts) if (!best || Math.abs(p.t - t) < Math.abs(best.t - t)) best = p;
    if (best && Math.abs(best.t - t) < 4000) {
      g.strokeStyle = cssVar('--fg'); g.lineWidth = 1; g.setLineDash([3, 3]);
      g.beginPath(); g.moveTo(Math.round(x(best.t)) + 0.5, T); g.lineTo(Math.round(x(best.t)) + 0.5, h - B); g.stroke();
      g.setLineDash([]);
      g.fillStyle = cssVar('--accent');
      g.fillRect(x(best.t) - 3, y(best.eff) - 3, 6, 6);
      const ago = Math.round((now - best.t) / 1000);
      tip.textContent = `${pl(best.busy, 'thread')} working \u00b7 ${best.eff.toFixed(1)} full-speed \u00b7 ${ago ? hms(ago) + ' ago' : 'now'}`;
      tip.style.left = `${Math.min(w - 90, Math.max(90, x(best.t)))}px`;
      tip.classList.add('on');
      return;
    }
  }
  tip.classList.remove('on');
}
let hoverX = null;
function graphTip() {
  let t = document.querySelector('.graph-tip');
  if (!t) { t = document.createElement('div'); t.className = 'graph-tip'; $('graph').parentElement.appendChild(t); }
  return t;
}
$('graph').addEventListener('pointermove', e => { hoverX = e.offsetX; drawGraph(); });
$('graph').addEventListener('pointerleave', () => { hoverX = null; drawGraph(); });

function renderTiles() {
  const now = Date.now();
  const sec = meter.threadSeconds(now);
  $('t-time').textContent = hms(sec);
  $('t-time-all').textContent = `all time: ${hms(stats.sec + sec - sessionBase)}`;
  $('h-time').textContent = hms(stats.sec + sec - sessionBase);
  renderTitleAndDock(sec);
  $('t-parts').textContent = String(meter.parts);
  $('t-parts-all').textContent = `all time: ${pl(stats.parts, 'part')}, ${pl(stats.wus, 'batch', 'batches')}`;
  const n = meter.busy.size;
  $('t-now').textContent = `${n} thread${n === 1 ? '' : 's'}`;
  $('t-speed').textContent = meter.baseline === null
    ? (n ? 'speed: measuring (30 s)...' : 'speed: not measured yet')
    : `speed: ${Math.round(meter.speed * 100)}% of the start of this run`;
}

// lanes
const lanes = new Map();   // lane -> {el, fill, label, R, t0}
function laneEl(lane) {
  let L = lanes.get(lane);
  if (L) return L;
  const el = document.createElement('div');
  el.className = 'lane';
  el.innerHTML = '<span class="name"></span><div class="track"><div class="fill"></div><div class="label"></div></div>';
  el.querySelector('.name').textContent = `Thread ${lane + 1}`;
  const rows = [...$('lanes').children];
  const before = rows.find(r => Number(r.dataset.lane) > lane);
  el.dataset.lane = String(lane);
  $('lanes').insertBefore(el, before || null);
  L = { el, fill: el.querySelector('.fill'), label: el.querySelector('.label'), R: null, t0: 0 };
  lanes.set(lane, L);
  return L;
}
function renderLanes() {
  const now = Date.now();
  const typ = meter.typicalMs();
  for (const L of lanes.values()) {
    if (L.R === null) continue;
    const el = now - L.t0;
    let text = `part ${L.R}: working ${ms(el)}`;
    if (Number.isFinite(typ)) {
      text += ` (typical part ${ms(typ)})`;
      L.fill.style.width = `${Math.min(95, (100 * el) / (typ * 1.5))}%`;
    } else {
      text += ' (estimate after the first part)';
    }
    L.label.textContent = text;
  }
}

// squares of the current batch
const squares = new Map();
function renderPlan({ wu, Rs, have }) {
  currentWu = wu;
  $('wu-label').textContent = `(batch ${wu}, ${pl(Rs.length, 'part')})`;
  $('wu').textContent = String(wu);
  const box = $('squares');
  box.replaceChildren();
  squares.clear();
  const haveSet = new Set(have);
  for (const R of Rs) {
    const d = document.createElement('div');
    d.className = 'sq' + (haveSet.has(R) ? ' saved' : '');
    d.title = `part ${R}`;
    d.dataset.r = String(R);
    box.appendChild(d);
    squares.set(R, d);
  }
  renderGrid();
}

// ---- the whole search --------------------------------------------------------------------------
function renderCampaign(c) {
  knotCaption();
  const nWus = Math.ceil(c.M / c.wu_size);
  $('campaign-name').textContent =
    `Campaign ${c.id}: all paths of length ${c.N}, split into ${pl(c.M, 'part')} and ${pl(nWus, 'batch', 'batches')} of up to ${pl(c.wu_size, 'part')}.`;
}
function renderGrid() {
  const s = app.status;
  const c = app.campaign;
  if (!s || !c) return;
  const box = $('wu-grid');
  box.replaceChildren();
  const need0 = new Set(s.need0 || []);
  const need1 = new Set((s.need1 || []).map(e => e[0]));
  $('strip-done').style.width = `${(100 * (s.accepted || 0)) / Math.max(1, s.n_wus)}%`;
  $('strip-half').style.width = `${(100 * need1.size) / Math.max(1, s.n_wus)}%`;
  for (let wu = 0; wu < s.n_wus; wu++) {
    const d = document.createElement('div');
    let cls = 'done', what = 'done';
    if (wu === currentWu && busy) { cls = 'mine'; what = 'yours, in progress'; }
    else if (need1.has(wu)) { cls = 'half'; what = 'one result in'; }
    else if (need0.has(wu)) { cls = ''; what = 'open'; }
    d.className = `c ${cls}`;
    d.textContent = String(wu);
    d.title = `batch ${wu}: ${what}`;
    box.appendChild(d);
  }
}
function renderStatus(s) {
  const vols = Object.keys(s.credit || {}).length;
  $('h-batches').textContent = `${s.accepted} / ${s.n_wus}`;
  $('h-vols').textContent = String(Math.max(vols, new Set((s.need1 || []).map(e => e[1])).size));
  $('acc').textContent = `${s.accepted} of ${pl(s.n_wus, 'batch', 'batches')} done by ${pl(vols, 'volunteer')}`
    + (vols ? '.' : ' so far. Be the first!');
  $('generated').textContent = `Status updated ${new Date(s.generated).toLocaleString()} (the robot checks for new results every hour).`;
  const list = $('credit');
  list.replaceChildren();
  const top = Object.entries(s.credit || {})
    .sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]))
    .slice(0, 20);
  for (const [name, n] of top) {
    const li = document.createElement('li');
    li.textContent = `${name}: ${n} batch${n === 1 ? '' : 'es'}`;
    list.appendChild(li);
  }
  renderGrid();
}

// ---- sealed ------------------------------------------------------------------------------------
function showSealed({ filename, text, issueUrl }) {
  if (blobUrl) URL.revokeObjectURL(blobUrl);
  blobUrl = URL.createObjectURL(new Blob([text], { type: 'application/json' }));
  const dl = $('download');
  dl.href = blobUrl;
  dl.download = filename;
  dl.textContent = `Download ${filename}`;
  $('issue').href = issueUrl;
  $('sealed-section').hidden = false;
  $('sealed-section').scrollIntoView({ behavior: 'smooth', block: 'center' });
  window.__lastSealed = text;
}
function hideSealed() {
  $('sealed-section').hidden = true;
  if (blobUrl) URL.revokeObjectURL(blobUrl);
  blobUrl = null;
}

// ---- running -----------------------------------------------------------------------------------
async function persistStats() {
  const sec = meter.threadSeconds();
  stats.sec += sec - sessionBase;
  sessionBase = sec;
  await store.setMeta('stats', stats).catch(() => {});
}

async function wake(on) {
  try {
    if (on && settings.awake && 'wakeLock' in navigator && !wakeLock && document.visibilityState === 'visible') {
      wakeLock = await navigator.wakeLock.request('screen');
      wakeLock.addEventListener('release', () => { wakeLock = null; });
    } else if (!on && wakeLock) {
      await wakeLock.release();
      wakeLock = null;
    }
  } catch { wakeLock = null; }
}

async function startRun() {
  if (busy) return;
  const input = $('account');
  if (!input.checkValidity() || !input.value.trim()) {
    input.reportValidity();
    showError('Enter your GitHub username first.');
    input.focus();
    return;
  }
  showError('');
  const account = input.value.trim();
  if (!app.campaign) await app.load();
  if (!checkValid() && !config.mock) {
    log('running the device check first');
    busy = true;
    const ok = await runCheck();
    busy = false;
    if (!ok) { refreshButtons(); return; }
  }
  busy = true;
  refreshButtons();
  setState('run', 'Starting the engine...');
  startProbe();
  wake(true);
  try {
    await app.start(account, threadsFor(settings.effort));
  } finally {
    busy = false;
    stopProbe();
    wake(false);
    for (const [lane, L] of lanes) { meter.gone(lane); L.R = null; L.label.textContent = 'idle'; L.fill.style.width = '0'; L.el.classList.remove('busy'); }
    await persistStats();
    if (!app.sealed && !pausedForBattery) setState('idle', meter.parts ? 'Paused. Your saved parts are kept; press Resume to go on.' : 'Not running.');
    refreshButtons();
    renderGrid();
  }
}

function onEvent(type, d) {
  switch (type) {
    case 'campaign':
      renderCampaign(d.campaign);
      renderThreads();
      showCheckDone();
      break;
    case 'status':
      renderStatus(d.status);
      break;
    case 'nothing':
      log('no batch is open for you right now');
      setState('idle', 'Every batch is taken or done. Thank you! Check back later.');
      break;
    case 'plan':
      renderPlan(d);
      sentParts.clear();
      if (app.forwarder && app.campaign) {
        app.forwarder.state(app.campaign.id, d.wu).then(st => {
          for (const R of st.sent) markSent(R, st);
        });
      }
      log(`batch ${d.wu}: ${d.have.length} of ${d.Rs.length} parts already saved`);
      break;
    case 'lane': {
      const L = laneEl(d.lane);
      if (d.state === 'gone') { L.el.remove(); lanes.delete(d.lane); meter.gone(d.lane); }
      else if (d.state === 'loading') { L.label.textContent = 'loading the engine...'; }
      else if (d.state === 'idle') { L.R = null; L.el.classList.remove('busy'); L.label.textContent = 'idle'; L.fill.style.width = '0'; }
      break;
    }
    case 'part-start': {
      const L = laneEl(d.lane);
      L.R = d.R; L.t0 = d.t;
      L.el.classList.add('busy');
      L.fill.style.width = '0';
      meter.start(d.lane, d.R, d.t);
      squares.get(d.R)?.classList.add('run');
      setState('run', `Working: ${meter.busy.size} thread${meter.busy.size === 1 ? '' : 's'} busy on batch ${currentWu}.`);
      break;
    }
    case 'part-done': {
      meter.done(d.lane, d.R, d.ms);
      stats.parts++;
      const L = lanes.get(d.lane);
      if (L) {
        L.el.classList.add('flash');
        setTimeout(() => L.el.classList.remove('flash'), 800);
      }
      log(`part ${d.R} finished in ${ms(d.ms)}` + (d.memBytes ? `, memory ${Math.round(d.memBytes / 2 ** 20)} MB` : ''));
      bump($('t-parts'));
      break;
    }
    case 'progress': {
      const { wu, done, total, R } = d;
      $('bar').max = Math.max(1, total);
      $('bar').value = done;
      $('parts-text').textContent = `${done} of ${total} parts`;
      if (R !== null && R !== undefined) {
        const sq = squares.get(R);
        if (sq) { sq.classList.remove('run'); sq.classList.add('saved', 'new'); }
        knot.flash('#00c08b', 800);
        setFavicon();
        log(`part ${R} saved (checkpoint): batch ${wu} has ${done} of ${total}`);
        persistStats();
      }
      break;
    }
    case 'retry':
      log(`part ${d.R} failed (${d.message}); trying again (attempt ${d.attempt})`);
      break;
    case 'threads':
      log(d.reason === 'memory'
        ? `your device ran short of memory; continuing with ${d.n} thread${d.n === 1 ? '' : 's'}`
        : `now using ${d.n} thread${d.n === 1 ? '' : 's'}`);
      meter.resetBaseline();
      break;
    case 'forwarding':
      setState('run', 'All parts are done. Making sure every part has reached GitHub...');
      break;
    case 'forwarded':
      stats.wus++;
      persistStats();
      log(`batch ${d.wu} is complete on GitHub: ${d.url}`);
      celebrate(`Batch ${d.wu} is on GitHub. Thank you!`);
      setState('idle', `Batch ${d.wu} is on GitHub (issue #${d.issue}). The robot checks it within the hour. Thank you!`);
      currentWu = null;
      if (settings.auto) setTimeout(() => { if (!busy) startRun(); }, 1500);
      break;
    case 'sealed':
      stats.wus++;
      persistStats();
      log('batch sealed. Download the file and attach it to the issue.');
      celebrate('Batch done: send the file in.');
      setState('idle', 'Batch done! Send the file in (see below).');
      showSealed(d);
      break;
    case 'submitted':
      log('submitted.');
      hideSealed();
      currentWu = null;
      break;
    case 'stopped':
      log('paused. Saved parts are kept.');
      break;
    case 'error':
      log(`error: ${d.message}`);
      showError(d.message);
      setState('warn', 'Stopped by an error (see the message above).');
      break;
  }
}

for (const type of EVENT_TYPES) {
  app.addEventListener(type, ev => {
    window.__events.push({ type, detail: ev.detail });
    onEvent(type, ev.detail);
  });
}

$('start').addEventListener('click', () => { startRun(); });
$('stop').addEventListener('click', () => app.stop());
$('submitted').addEventListener('click', async () => {
  await app.submitted();
  refreshButtons();
  if (settings.auto) await startRun();
  else setState('idle', 'Thank you! Press Start for the next batch.');
});

// ---- signing in and forwarding ---------------------------------------------------------------
function markSent(R, st) {
  sentParts.add(R);
  squares.get(R)?.classList.add('sent');
  const total = squares.size;
  const t = $('sent-text');
  t.hidden = false;
  t.replaceChildren();
  const a = document.createElement('a');
  a.href = st.url || '#';
  a.target = '_blank';
  a.rel = 'noopener';
  a.textContent = `issue #${st.issue}`;
  t.append(`${sentParts.size} of ${total} parts are on GitHub (`, a, '). They are encrypted; only the campaign can read them.');
  knot.flash('#56b4e9', 600);
}

function showAuth() {
  $('gh-auth').hidden = !authCfg;
  $('gh-auth').querySelector('.auth-out').hidden = !!signedInAs;
  $('gh-auth').querySelector('.auth-in').hidden = !signedInAs;
  $('manual-account').hidden = !!signedInAs;
  $('account-label').textContent = authCfg ? 'Or, without signing in, your GitHub username' : 'Your GitHub username';
  if (signedInAs) {
    $('gh-login').textContent = '@' + signedInAs;
    $('account').value = signedInAs;
  }
  refreshButtons();
}

function useForwarder(auth) {
  signedInAs = auth.login;
  const fwd = new Forwarder({ store, repo: config.repo, getToken: () => getToken(authCfg, store) });
  fwd.addEventListener('issue', e => log(`opened issue #${e.detail.issue} for batch ${e.detail.wu}: ${e.detail.url}`));
  fwd.addEventListener('sent', e => {
    log(`part ${e.detail.R} sent to GitHub (issue #${e.detail.issue})`);
    if (e.detail.wu === currentWu) markSent(e.detail.R, e.detail);
  });
  fwd.addEventListener('send-error', e => {
    log(`could not send part ${e.detail.R} (${e.detail.message}); trying again in ${e.detail.retryInSec} s. It is saved here meanwhile.`);
  });
  fwd.addEventListener('auth-lost', () => {
    signedInAs = null;
    app.forwarder = null;
    showError('Your GitHub sign-in has expired. Sign in again: finished parts are kept here and will be sent.');
    showAuth();
  });
  app.forwarder = fwd;
  showAuth();
}

$('signin').addEventListener('click', () => { beginSignIn(authCfg, store); });
$('signout').addEventListener('click', async () => {
  await signOut(store);
  signedInAs = null;
  app.forwarder = null;
  log('signed out; batches will need to be sent by hand');
  showAuth();
});

// ---- more settings -----------------------------------------------------------------------------
$('opt-awake').checked = settings.awake;
$('opt-auto').checked = settings.auto;
$('opt-window').value = String(settings.window);
$('opt-notify').checked = !!settings.notify && 'Notification' in window && Notification.permission === 'granted';
$('opt-notify-row').hidden = !('Notification' in window);
$('opt-notify').addEventListener('change', async e => {
  settings.notify = e.target.checked;
  if (settings.notify && Notification.permission !== 'granted') {
    settings.notify = (await Notification.requestPermission()) === 'granted';
    e.target.checked = settings.notify;
  }
  saveSettings();
});
$('opt-awake').addEventListener('change', e => { settings.awake = e.target.checked; saveSettings(); wake(busy && settings.awake); });
$('opt-auto').addEventListener('change', e => { settings.auto = e.target.checked; saveSettings(); });
$('opt-window').addEventListener('change', e => { settings.window = Number(e.target.value); saveSettings(); drawGraph(); });

if ('getBattery' in navigator) {
  try {
    const battery = await navigator.getBattery();
    $('opt-battery-row').hidden = false;
    $('opt-battery').checked = settings.battery;
    const onPower = () => {
      if (!settings.battery) return;
      if (!battery.charging && busy) {
        pausedForBattery = true;
        log('on battery: paused (it resumes when you plug in)');
        setState('warn', 'Paused: on battery. It resumes when the charger is plugged in.');
        app.stop();
      } else if (battery.charging && pausedForBattery && !busy) {
        pausedForBattery = false;
        log('charger plugged in: resuming');
        startRun();
      }
    };
    battery.addEventListener('chargingchange', onPower);
    $('opt-battery').addEventListener('change', e => { settings.battery = e.target.checked; saveSettings(); onPower(); });
  } catch { /* not available */ }
}

// ---- timers, visibility, sleep -----------------------------------------------------------------
document.addEventListener('visibilitychange', () => {
  if (document.visibilityState === 'hidden') {
    hiddenSince = Date.now();
  } else {
    if (hiddenSince && busy) log(`welcome back: the tab was in the background for ${ms(Date.now() - hiddenSince)}`);
    hiddenSince = null;
    if (busy) wake(true);
    drawGraph();
  }
});

let lowSince = null;
setInterval(() => {
  const gap = meter.tick();
  if (gap > 20 && busy) {
    log(`no activity for ${ms(gap * 1000)} (the computer was probably asleep); the work went on from where it was`);
  }
  // throttle warning: below 70% of the starting speed for 30 s
  const t = $('throttle');
  if (busy && meter.baseline !== null && meter.speed < 0.7) {
    lowSince = lowSince || Date.now();
    if (Date.now() - lowSince > 30000) {
      t.hidden = false;
      t.textContent = `Your device is running at about ${Math.round(meter.speed * 100)}% of the speed it had when this `
        + 'run started. Common causes: it is hot, it is on battery saver, or this tab is in the background. '
        + 'Plugging in the charger or keeping this tab visible usually helps.';
    }
  } else {
    lowSince = null;
    t.hidden = true;
  }
  if (document.visibilityState === 'visible') drawGraph();
  knot.setRate(busy ? meter.busy.size * meter.speed : 0);
  knotCaption();
}, 1000);

// ---- the hero knot's caption, and the end-of-batch celebration -----------------------------------
function knotCaption() {
  const n = meter.busy.size;
  $('hero-caption').textContent = busy && n
    ? `The light flows at the speed of your computer: ${pl(n, 'thread')} at ${Math.round(meter.speed * 100)}% speed, `
      + `${pl(meter.parts, 'part')} finished so far.`
    : 'The trefoil, the simplest knot, needs 24 steps on the lattice. The light flows when your computer is working.';
}

function celebrate(text) {
  knot.flash('#00c08b', 1600);
  if (settings.notify && document.visibilityState === 'hidden' && 'Notification' in window && Notification.permission === 'granted') {
    try { new Notification('Knot search', { body: text, tag: 'knot-batch' }); } catch { /* not allowed here */ }
  }
  if (reduceMotion) return;
  // a burst of lattice squares in the Fox colours from the batch squares, falling under gravity
  const cv = $('confetti');
  const dpr = window.devicePixelRatio || 1;
  cv.width = innerWidth * dpr; cv.height = innerHeight * dpr;
  const g = cv.getContext('2d');
  const r = $('squares').getBoundingClientRect();
  const ox = r.width ? r.left + r.width / 2 : innerWidth / 2, oy = r.height ? r.top + r.height / 2 : innerHeight / 2;
  const cols = ['#0072b2', '#d55e00', '#009e73', '#cc79a7', '#56b4e9', '#e69f00'];
  const bits = Array.from({ length: 90 }, () => {
    const a = -Math.PI / 2 + (Math.random() - 0.5) * 2.2, v = 6 + Math.random() * 9;
    return { x: ox, y: oy, vx: Math.cos(a) * v, vy: Math.sin(a) * v, s: 5 + Math.random() * 6, r: Math.random() * 6,
      vr: (Math.random() - 0.5) * 0.3, c: cols[(Math.random() * cols.length) | 0] };
  });
  const t0 = performance.now();
  const step = now => {
    const k = (now - t0) / 1600;
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.clearRect(0, 0, innerWidth, innerHeight);
    if (k >= 1) return;
    g.globalAlpha = 1 - k * k;
    for (const b of bits) {
      b.vy += 0.38; b.vx *= 0.985; b.x += b.vx; b.y += b.vy; b.r += b.vr;
      g.save(); g.translate(b.x, b.y); g.rotate(b.r); g.fillStyle = b.c; g.fillRect(-b.s / 2, -b.s / 2, b.s, b.s); g.restore();
    }
    requestAnimationFrame(step);
  };
  requestAnimationFrame(step);
}

setInterval(() => {
  if (document.visibilityState !== 'visible') return;
  renderTiles();
  renderLanes();
}, 250);

setInterval(async () => {
  if (document.visibilityState !== 'visible') return;
  try {
    const r = await fetch(config.statusUrl, { cache: 'no-store' });
    if (r.ok) { app.status = await r.json(); renderStatus(app.status); }
  } catch { /* offline: keep the old status */ }
}, STATUS_POLL_MS);

window.addEventListener('resize', drawGraph);
window.addEventListener('beforeunload', e => {
  if (busy || (app.forwarder && app.forwarder.pending > 0)) { persistStats(); e.preventDefault(); e.returnValue = ''; }
});
window.__celebrate = celebrate;

// ---- start-up ----------------------------------------------------------------------------------
const savedAccount = await store.getMeta('account');
if (typeof savedAccount === 'string') $('account').value = savedAccount;
authCfg = await loadAuthConfig(location.href);
if (authCfg) {
  try {
    const fresh = await completeSignIn(authCfg, store);
    if (fresh) log(`signed in as @${fresh.login}`);
  } catch (e) {
    showError(`Sign-in did not work: ${e.message}`);
  }
  const auth = await currentAuth(store);
  if (auth) useForwarder(auth);
}
showAuth();
const cur = await store.getMeta('current');
if (cur && typeof cur.wu === 'number') {
  currentWu = cur.wu;
  setState('idle', `You have an unfinished batch (${cur.wu}). Press Resume to continue it.`);
}
renderThreads();
renderTiles();
refreshButtons();
await app.load();
drawGraph();
