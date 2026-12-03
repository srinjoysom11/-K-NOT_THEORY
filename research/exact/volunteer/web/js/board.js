// The live page: reads the controller's /status and the campaign's status.json, and draws them.
// Plain DOM, no libraries.  Display only: nothing here decides what is true.
// Test hooks: window.__board (what was drawn last), window.__knot (the hero).
import { readConfig, links } from './config.js';
import { KnotView } from './knot.js';
import { KnotGL } from './knot_gl.js';

const $ = id => document.getElementById(id);
const POLL_MS = 10 * 1000;
const LEDGER_POLL_MS = 3 * 60 * 1000;
const LIVE = ['dispatched', 'running', 'collecting'];
// One colour per fork (the same in the hero's lights, the rows and the squares).
const COLORS = ['#ff8a3d', '#ffd23f', '#3dd6ff', '#ff5fa2', '#a6f06a', '#b48cff', '#ff6b6b', '#5fffd0',
  '#ffb3f0', '#f0f07a', '#7ab8ff', '#ffa07a'];

const config = readConfig(window.location);

function hash(s) {
  let h = 2166136261;
  for (const ch of s) h = Math.imul(h ^ ch.charCodeAt(0), 16777619);
  return h >>> 0;
}
export const forkColor = owner => COLORS[hash(owner) % COLORS.length];

function el(tag, attrs = {}, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === 'class') e.className = v;
    else if (k === 'style') e.style.cssText = v;
    else e.setAttribute(k, v);
  }
  for (const k of kids) e.append(k);
  return e;
}
const pl = (n, w, ws = w + 's') => `${n} ${n === 1 ? w : ws}`;
function ago(iso) {
  const s = Math.max(0, (Date.now() - Date.parse(iso)) / 1000);
  if (!Number.isFinite(s)) return '';
  if (s < 90) return 'just now';
  if (s < 5400) return `${Math.round(s / 60)} min ago`;
  return `${Math.round(s / 3600)} h ago`;
}
function hms(sec) {
  const s = Math.max(0, Math.floor(sec));
  return `${Math.floor(s / 3600)}:${String(Math.floor(s / 60) % 60).padStart(2, '0')}:${String(s % 60).padStart(2, '0')}`;
}

// ---- the hero -------------------------------------------------------------------------------
let knot;
try { knot = new KnotGL($('hero-knot')); } catch { knot = new KnotView($('hero-knot')); }
window.__knot = knot;

let control = null;          // the controller's last /status answer, or null
let ledger = null;           // the campaign's last status.json, or null
const seenDone = new Set();  // "assignment:R" of parts that were done at the last poll

/** The lights: one per running part of a live assignment, in the colour of its fork. */
function runningParts() {
  const out = [];
  for (const a of (control?.assignments || [])) {
    if (!LIVE.includes(a.state)) continue;
    for (const [R, p] of Object.entries(a.parts || {})) {
      if (p.state === 'running') out.push({ id: `${a.id}:${R}`, color: forkColor(a.owner) });
    }
  }
  return out;
}
function drawLights() {
  // The controller does not know how far a part is. A light drifts round the knot once a minute,
  // from a start place that depends on the part, so lights do not sit on top of each other.
  const t = Date.now() / 60000;
  const lights = runningParts().map(p => ({ ...p, pos: (hash(p.id) / 4294967296 + t) % 1 }));
  knot.setPulses(lights);
  knot.setRate(lights.length);
  window.__board = Object.assign(window.__board || {}, { lights: lights.length });
}
setInterval(drawLights, 1000);

// ---- the steps ------------------------------------------------------------------------------
function drawSteps() {
  const user = $('gh-user').value.trim();
  const l = links(config, user);
  $('link-fork').href = l.fork;
  $('link-install').href = l.install;
  const a = $('link-actions');
  if (l.actions) { a.href = l.actions; a.removeAttribute('aria-disabled'); a.classList.remove('disabled'); }
  else { a.removeAttribute('href'); a.setAttribute('aria-disabled', 'true'); a.classList.add('disabled'); }
}
$('gh-user').addEventListener('input', () => {
  drawSteps(); drawMine();
  try { localStorage.setItem('pandmonium-user', $('gh-user').value.trim()); } catch { /* private window */ }
});
try { $('gh-user').value = localStorage.getItem('pandmonium-user') || ''; } catch { /* private window */ }
drawSteps();

// ---- your fork: what the controller knows about the fork of the name typed in step 02 ---------------
// After installing the App, GitHub sends the volunteer back here with ?installed=1 (the App's Setup URL).
const justInstalled = new URL(window.location.href).searchParams.has('installed');
function drawMine() {
  const box = $('my-fork');
  const user = $('gh-user').value.trim();
  const ok = /^[A-Za-z0-9-]{1,39}$/.test(user);
  box.replaceChildren();
  if (justInstalled) box.append(el('p', { class: 'mine-thanks' }, 'Thank you for installing PanDMONium. ' + (ok ? '' : 'Type your GitHub username in step 02 to watch your fork join.')));
  if (!ok) { box.hidden = !justInstalled; return; }
  box.hidden = false;
  const say = (...kids) => box.append(el('p', {}, ...kids));
  const link = (href, text) => el('a', { href, target: '_blank', rel: 'noopener' }, text);
  if (!control) { say('Your fork: the controller is not reachable right now, so its state is unknown.'); return; }
  const f = (control.forks || []).find(x => x.owner.toLowerCase() === user.toLowerCase());
  const credit = ledger?.credit ? Object.entries(ledger.credit).find(([k]) => k.toLowerCase() === user.toLowerCase())?.[1] : null;
  if (!f) {
    say(el('b', {}, 'Your fork: '), justInstalled
      ? 'not seen yet. It appears here within a minute of installing the App on the fork. If it does not, check that the fork is public and that you chose it when installing.'
      : 'not joined yet. Do the three steps above; it appears here within a minute of the last one.');
  } else if (f.need === 'actions') {
    say(el('b', {}, 'Your fork: waiting for you. '), 'Actions are off in your fork. ', link(links(config, user).actions, 'Open its Actions page'), ' and press the green button. It gets work at the next hand-out.');
  } else if (f.need === 'sync') {
    say(el('b', {}, 'Your fork: waiting for you. '), 'Your fork is older than the workflow we trust. ', link(`https://github.com/${f.repo}`, 'Open your fork'), ', press "Sync fork", then "Update branch". It gets work at the next hand-out.');
  } else if (f.state === 'suspended') {
    say(el('b', {}, 'Your fork: suspended. '), 'A result from it was refused, so it gets no work for now. ', link(`https://github.com/${config.repo}/issues`, 'Open an issue'), ' and we will look at it with you.');
  } else if (f.state === 'paused') {
    say(el('b', {}, 'Your fork: paused. '), 'The controller will try it again within six hours.');
  } else {
    const a = (control.assignments || []).find(x => x.owner.toLowerCase() === user.toLowerCase() && LIVE.includes(x.state));
    if (a) {
      const ps = Object.values(a.parts || {});
      say(el('b', {}, 'Your fork: computing. '), `${pl(a.wus.length, 'work unit')} (${a.wus.join(', ')}), ${ps.filter(p => p.state === 'done').length} of ${pl(ps.length, 'part')} done. Your row is on the live board below.`);
    } else {
      const every = control.totals?.every_min || 5;
      say(el('b', {}, 'Your fork: ready. '), control.totals?.paused ? 'The hand-out is paused by the maintainers for now.' : `It gets work at the next hand-out (every ${every} minutes) while work units are open.`);
    }
  }
  if (credit) say(`Recorded so far: ${pl(credit, 'work unit')}. Thank you.`);
}
drawMine();

// ---- the live board -------------------------------------------------------------------------
function drawBoard() {
  const box = $('board');
  box.replaceChildren();
  if (!control) {
    box.append(el('p', { class: 'note', id: 'board-msg' }, 'The controller is not reachable right now, so the live board is empty. The campaign progress below is still current.'));
    return;
  }
  const live = control.assignments.filter(a => LIVE.includes(a.state));
  const recent = control.assignments.filter(a => !LIVE.includes(a.state)).slice(0, 3);
  if (!live.length) {
    box.append(el('p', { class: 'note', id: 'board-msg' },
      control.totals.active_forks ? `No fork is computing at this moment. Work is handed out every ${control.totals.every_min || 5} minutes.` : 'No fork has joined yet. Be the first: follow the three steps above.'));
  }
  for (const a of [...live, ...recent]) {
    const color = forkColor(a.owner);
    const squares = el('div', { class: 'batch-grid' });
    const parts = Object.entries(a.parts).sort((x, y) => x[0] - y[0]);
    for (const [R, p] of parts) {
      const cls = { running: 'sq run', done: 'sq saved', failed: 'sq fail' }[p.state] || 'sq';
      const sq = el('div', { class: cls, 'data-r': R, 'data-state': p.state, style: `--lane:${color}` });
      if (p.state === 'running') sq.append(el('i'));
      sq.title = `part ${R}: ${p.state}` + (p.seconds != null ? `, ${hms(p.seconds)}` : '');
      squares.append(sq);
    }
    const doneSecs = parts.reduce((s, [, p]) => s + (p.seconds || 0), 0);
    const when = a.created ? ago(a.created) : '';
    const row = el('div', { class: LIVE.includes(a.state) ? 'batch row' : 'batch row finished', 'data-assignment': a.id, 'data-state': a.state },
      el('div', { class: 'batch-head' },
        el('b', { style: `--lane:${color}`, class: 'who' }, a.owner),
        el('span', { class: 'batch-state' }, `${pl(a.wus.length, 'work unit')} (${a.wus.join(', ')}), ${a.state}, started ${when}` +
          (doneSecs ? `, ${hms(doneSecs)} of computing` : ''))),
      squares);
    box.append(row);
  }
  const ev = $('events');
  ev.replaceChildren(...control.events.slice(0, 8).map(e => el('li', {}, el('span', { class: 'ev-t' }, ago(e.t)), ` ${e.detail}`)));
  $('t-forks').textContent = control.totals.active_forks;
  $('t-parts').textContent = control.totals.parts_running;
}

// ---- the campaign ---------------------------------------------------------------------------
function drawCampaign() {
  const s = ledger;
  if (!s) { $('campaign-name').textContent = 'The campaign status could not be loaded.'; return; }
  const n = s.n_wus || 0;
  const half = new Set((s.need1 || []).map(x => x[0]));
  const disputed = new Set(s.disputed || []);
  const running = new Set();
  for (const a of (control?.assignments || [])) if (LIVE.includes(a.state)) for (const w of a.wus) running.add(w);
  const open = new Set([...(s.need0 || [])]);
  const eta = control?.totals?.eta_hours;
  $('campaign-name').textContent = `Campaign ${s.campaign}: ${s.accepted} of ${pl(n, 'work unit')} done.` +
    (control?.totals?.wus_per_day ? ` ${control.totals.wus_per_day} done in the last day; at that pace the rest takes about ${eta < 48 ? pl(Math.round(eta), 'hour') : pl(Math.round(eta / 24), 'day')}.` : '');
  $('strip-done').style.width = `${(100 * (s.accepted || 0)) / Math.max(1, n)}%`;
  const grid = $('wu-grid');
  grid.replaceChildren();
  for (let w = 0; w < n; w++) {
    let cls = 'c';
    if (running.has(w)) cls += ' mine';
    else if (disputed.has(w)) cls += ' disp';
    else if (half.has(w)) cls += ' half';
    else if (!open.has(w)) cls += ' done';
    grid.append(el('div', { class: cls, title: `work unit ${w}` }, String(w)));
  }
  $('generated').textContent = `Ledger updated ${s.generated ? new Date(s.generated).toLocaleString() : ''}.`;
  $('h-done').textContent = s.accepted ?? '0';
  const top = Object.entries(s.credit || {}).sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1)).slice(0, 30);
  $('credit').replaceChildren(...top.map(([who, n]) => el('li', {}, `${who}: ${pl(n, 'work unit')}`)));
  if (!top.length) $('credit').append(el('li', { class: 'note' }, 'No work unit is recorded yet.'));
}

// ---- polling --------------------------------------------------------------------------------
async function getJson(url) {
  const r = await fetch(url, { cache: 'no-cache' });
  if (!r.ok) throw new Error(`${url}: ${r.status}`);
  return r.json();
}
async function pollControl() {
  try {
    const next = await getJson(`${config.controllerUrl}/status`);
    // a part that turned done since the last poll: a green wave round the knot
    for (const a of next.assignments) {
      for (const [R, p] of Object.entries(a.parts || {})) {
        const key = `${a.id}:${R}`;
        if (p.state === 'done' && !seenDone.has(key)) {
          if (control) knot.burst(key, '#00c08b');
          seenDone.add(key);
        }
      }
    }
    control = next;
  } catch { control = null; }
  drawBoard();
  drawCampaign();
  drawLights();
  drawMine();
  window.__board = Object.assign(window.__board || {}, { polled: (window.__board?.polled || 0) + 1 });
}
async function pollLedger() {
  try { ledger = await getJson(config.statusUrl); } catch { ledger = null; }
  drawCampaign();
  drawMine();
}
await pollLedger();
await pollControl();
// Poll only while the tab is visible, and at once when it becomes visible again: a hidden tab costs the
// controller nothing.
const visible = () => document.visibilityState !== 'hidden';
setInterval(() => { if (visible()) pollControl(); }, POLL_MS);
setInterval(() => { if (visible()) pollLedger(); }, LEDGER_POLL_MS);
document.addEventListener('visibilitychange', () => { if (visible()) { pollControl(); pollLedger(); } });
