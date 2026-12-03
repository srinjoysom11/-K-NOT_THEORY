// The live page: reads the controller's /status and the campaign's status.json, and draws what every fork is
// computing.  Plain DOM, no libraries.  Display only: nothing here decides what is true.
//
// Cost: one GET /status every 15 seconds (the controller keeps its answer 15 seconds, so many visitors cost one
// database read), and status.json every 3 minutes, both only while the tab is visible.  Clocks and estimates
// move between polls on their own, from the times in the last answer; nothing else is fetched.
// Test hooks: window.__board (what was drawn last), window.__knot (the hero).
import { readConfig, links } from './config.js';
import { KnotView } from './knot.js';
import { KnotGL } from './knot_gl.js';

const $ = id => document.getElementById(id);
const POLL_MS = 15 * 1000;
const LEDGER_POLL_MS = 3 * 60 * 1000;
const LIVE = ['dispatched', 'running', 'collecting'];
// One colour per fork (the same in the hero's lights, the cards and the campaign map).
const COLORS = ['#ff8a3d', '#e0b400', '#1fb5e0', '#ff5fa2', '#5cbf2a', '#9b6bff', '#ff6b6b', '#14c4a4',
  '#e07ad0', '#b8a800', '#4f8fff', '#ff9f6b'];
const STAGES = [
  ['sent', 'Sent', 'The controller asked GitHub to start the run. It waits for a free runner.'],
  ['build', 'Setup', 'The run reads the campaign and gets check42, the search program.'],
  ['compute', 'Compute', 'The parts run, several side by side on each runner.'],
  ['check', 'Check', 'Our repository verifies GitHub’s signature and records the parts.'],
  ['done', 'Saved', 'The work units are in the public ledger.'],
];

// What the card says under the fork's name, stage by stage.
const DOING = ['Waiting for a runner', 'Setting up', 'Computing', 'Checking the signature', 'Recorded'];

const config = readConfig(window.location);
const reduced = window.matchMedia?.('(prefers-reduced-motion: reduce)').matches;

function hash(s) {
  let h = 2166136261;
  for (const ch of s) h = Math.imul(h ^ ch.charCodeAt(0), 16777619);
  return h >>> 0;
}
export const forkColor = owner => COLORS[hash(String(owner).toLowerCase()) % COLORS.length];

function el(tag, attrs = {}, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === undefined || v === null || v === false) continue;
    if (k === 'class') e.className = v;
    else if (k === 'style') e.style.cssText = v;
    else e.setAttribute(k, v === true ? '' : v);
  }
  for (const k of kids) if (k !== null && k !== undefined && k !== false) e.append(k);
  return e;
}
const link = (href, text, cls) => el('a', { href, target: '_blank', rel: 'noopener', class: cls }, text);
const pl = (n, w, ws = w + 's') => `${n} ${n === 1 ? w : ws}`;
const big = n => (n >= 1e9 ? (n / 1e9).toFixed(1) + ' billion' : n >= 1e6 ? (n / 1e6).toFixed(1) + ' million' : n.toLocaleString('en'));
const secsSince = iso => Math.max(0, (Date.now() - Date.parse(iso)) / 1000);
function ago(iso) {
  const s = secsSince(iso);
  if (!Number.isFinite(s)) return '';
  if (s < 45) return 'just now';
  if (s < 5400) return `${Math.round(s / 60)} min ago`;
  if (s < 2 * 86400) return `${Math.round(s / 3600)} h ago`;
  return `${Math.round(s / 86400)} days ago`;
}
function clock(sec) {
  const s = Math.max(0, Math.floor(sec));
  const h = Math.floor(s / 3600), m = Math.floor(s / 60) % 60, r = s % 60;
  return h ? `${h}:${String(m).padStart(2, '0')}:${String(r).padStart(2, '0')}` : `${m}:${String(r).padStart(2, '0')}`;
}
const ranges = ns => {
  const out = [];
  for (const n of [...ns].sort((a, b) => a - b)) {
    const last = out[out.length - 1];
    if (last && n === last[1] + 1) last[1] = n; else out.push([n, n]);
  }
  return out.map(([a, b]) => (a === b ? `${a}` : `${a}–${b}`)).join(', ');
};

// ---- the hero -------------------------------------------------------------------------------------------
let knot;
try { knot = new KnotGL($('hero-knot')); } catch { knot = new KnotView($('hero-knot')); }
window.__knot = knot;

let control = null;          // the controller's last /status answer, or null
let ledger = null;           // the campaign's last status.json, or null
let firstPoll = true;
const seenDone = new Set();  // "assignment:R" of parts that were done at the last poll
const fresh = new Set();     // the same keys, for parts that turned done at the last poll (they pop once)

/** The typical time of a part: the median of the finished parts in the answer (null below 3). */
function typicalSeconds() {
  const xs = [];
  for (const a of control?.assignments || []) for (const p of Object.values(a.parts || {})) if (p.state === 'done' && p.seconds > 0) xs.push(p.seconds);
  if (xs.length < 3) return null;
  xs.sort((a, b) => a - b);
  return xs[xs.length >> 1];
}
/** How far a running part probably is, in [0, 0.97]: its time so far over the typical time. An estimate. */
function guess(p, typical) {
  if (!p.since || !typical) return null;
  return Math.min(0.97, secsSince(p.since) / typical);
}

function drawLights() {
  const typical = typicalSeconds();
  const t = Date.now() / 60000;
  const lights = [];
  for (const a of control?.assignments || []) {
    if (!LIVE.includes(a.state)) continue;
    for (const [R, p] of Object.entries(a.parts || {})) {
      if (p.state !== 'running') continue;
      const id = `${a.id}:${R}`;
      const g = guess(p, typical);
      lights.push({ id, color: forkColor(a.owner), pos: g ?? ((hash(id) / 4294967296 + t) % 1) });
    }
  }
  knot.setPulses(lights);
  knot.setRate(lights.length);
  window.__board = Object.assign(window.__board || {}, { lights: lights.length });
}

// ---- the steps and the username -----------------------------------------------------------------------------
const userInput = $('gh-user');
const user = () => userInput.value.trim();
const validUser = u => /^[A-Za-z0-9-]{1,39}$/.test(u);
function drawSteps() {
  const l = links(config, user());
  $('link-fork').href = l.fork;
  $('link-install').href = l.install;
  const a = $('link-actions');
  if (l.actions) { a.href = l.actions; a.removeAttribute('aria-disabled'); a.classList.remove('disabled'); }
  else { a.removeAttribute('href'); a.setAttribute('aria-disabled', 'true'); a.classList.add('disabled'); }
}
userInput.addEventListener('input', () => {
  drawSteps(); drawMine(); drawBoard();
  try { localStorage.setItem('pandmonium-user', user()); } catch { /* private window */ }
});
try { userInput.value = localStorage.getItem('pandmonium-user') || ''; } catch { /* private window */ }
drawSteps();

// ---- one assignment: its stage, its parts, its clocks -------------------------------------------------------
function stageOf(a) {
  if (a.state === 'done') return 4;
  if (a.state === 'collecting') return 3;
  if (a.state === 'dispatched') return 0;
  const ps = Object.values(a.parts || {});
  if (a.state === 'running' && ps.some(p => p.state !== 'pending')) return 2;
  if (a.state === 'running') return 1;
  return -1;                                                     // failed, expired
}
const isMine = a => validUser(user()) && a.owner.toLowerCase() === user().toLowerCase();

function pipeline(a) {
  const s = stageOf(a);
  const ol = el('ol', { class: 'pipe' + (s < 0 ? ' broken' : ''), 'aria-label': 'Stages of this run' });
  STAGES.forEach(([key, name, what], i) => {
    const state = s < 0 ? 'off' : i < s ? 'past' : i === s ? (i === 4 ? 'past' : 'now') : 'next';
    ol.append(el('li', { 'data-stage': key, 'data-state': state, title: what }, el('i', { 'aria-hidden': 'true' }), el('span', {}, name)));
  });
  return ol;
}

function partTiles(a, typical, wide) {
  const box = el('div', { class: wide ? 'tiles big' : 'tiles' });
  const parts = Object.entries(a.parts || {}).sort((x, y) => x[0] - y[0]);
  for (const [R, p] of parts) {
    const key = `${a.id}:${R}`;
    const g = p.state === 'running' ? guess(p, typical) : null;
    const tip = `part ${R}: ${p.state}` + (p.seconds != null ? `, ${clock(p.seconds)}` : '') + (p.nodes != null ? `, ${p.nodes.toLocaleString('en')} search nodes` : '');
    const t = el('div', { class: `tile t-${p.state}${fresh.has(key) ? ' pop' : ''}`, 'data-r': R, 'data-state': p.state, title: tip,
      style: g != null ? `--p:${g.toFixed(3)}` : undefined, 'data-since': p.state === 'running' ? p.since : undefined });
    if (wide) {
      t.append(el('b', {}, R));
      if (p.state === 'running') t.append(el('span', { class: 'tclock', 'data-since': p.since || '' }, p.since ? clock(secsSince(p.since)) : '…'));
      else if (p.state === 'done') t.append(el('span', {}, p.seconds != null ? clock(p.seconds) : 'done'));
      else if (p.state === 'failed') t.append(el('span', {}, 'failed'));
      else t.append(el('span', {}, 'waiting'));
    }
    box.append(t);
  }
  return box;
}

function tackling(a) {
  const i = control?.info;
  const parts = Object.keys(a.parts || {}).map(Number);
  const what = [];
  what.push(el('span', {}, `${a.wus.length > 1 ? 'Work units' : 'Work unit'} ${ranges(a.wus)}`));
  if (parts.length) what.push(el('span', {}, `parts ${ranges(parts)}${i?.M ? ' of ' + i.M : ''}`));
  if (i?.N) what.push(el('span', {}, `closed paths of ${i.N} steps`));
  if (a.campaign) what.push(el('span', { class: 'muted' }, `campaign ${a.campaign}`));
  return el('p', { class: 'tackling' }, ...what.flatMap((w, k) => (k ? [' · ', w] : [w])));
}

function card(a, typical, { mine = false } = {}) {
  const color = forkColor(a.owner);
  const ps = Object.values(a.parts || {});
  const done = ps.filter(p => p.state === 'done').length;
  const running = ps.filter(p => p.state === 'running').length;
  const nodes = ps.reduce((s, p) => s + (p.nodes || 0), 0);
  const s = stageOf(a);
  const head = el('header', { class: 'c-head' },
    el('img', { class: 'avatar', src: `https://github.com/${encodeURIComponent(a.owner)}.png?size=64`, alt: '', width: 32, height: 32, loading: 'lazy', referrerpolicy: 'no-referrer' }),
    el('div', { class: 'c-who' }, el('b', {}, a.owner), el('span', { class: 'muted' }, s >= 0 ? DOING[s] : a.state)),
    el('span', { class: 'c-clock', 'data-since': a.created, title: 'time since the controller sent this work' }, clock(secsSince(a.created))));
  const meter = el('div', { class: 'c-meter', 'aria-hidden': 'true' }, el('span', { style: `width:${(100 * done) / Math.max(1, ps.length)}%` }));
  const facts = el('p', { class: 'c-facts' },
    `${done} of ${pl(ps.length, 'part')} done`, running ? ` · ${running} running` : '',
    nodes ? ` · ${big(nodes)} search nodes so far` : '',
    typical && running ? ` · a part takes about ${clock(typical)}` : '');
  const foot = el('p', { class: 'c-foot' },
    a.run_id ? link(`https://github.com/${a.repo || a.owner + '/' + config.repo.split('/')[1]}/actions/runs/${a.run_id}`, 'Watch the run on GitHub') : el('span', { class: 'muted' }, 'The run link appears when GitHub starts the run.'),
    a.deadline && LIVE.includes(a.state) ? el('span', { class: 'muted' }, ` · due within ${Math.max(0, Math.round((Date.parse(a.deadline) - Date.now()) / 3600000))} h`) : '');
  return el('article', { class: 'run' + (mine ? ' mine' : '') + (LIVE.includes(a.state) ? '' : ' ended'), style: `--fork:${color}`,
    'data-assignment': a.id, 'data-state': a.state },
  head, pipeline(a), tackling(a), partTiles(a, typical, mine), meter, facts, foot);
}

// ---- your fork ----------------------------------------------------------------------------------------------
// After installing the App, GitHub sends the volunteer back here with ?installed=1 (the App's Setup URL).
const justInstalled = new URL(window.location.href).searchParams.has('installed');
function drawMine() {
  const box = $('my-fork');
  const u = user();
  box.replaceChildren();
  if (justInstalled) box.append(el('p', { class: 'mine-thanks' }, 'Thank you for installing PanDMONium. ' + (validUser(u) ? 'Your fork joins within a minute.' : 'Type your GitHub username above to watch your fork join.')));
  if (!validUser(u)) {
    box.append(el('p', { class: 'note' }, 'Type your GitHub username to follow your fork here: what it is computing now, how far it is, and what it has done. ',
      'Not a volunteer yet? ', el('a', { href: '#join' }, 'Join in three steps'), '.'));
    return;
  }
  const say = (...kids) => box.append(el('p', { class: 'mine-line' }, ...kids));
  if (!control) { say('The controller is not reachable right now, so the state of your fork is unknown.'); return; }
  const lc = u.toLowerCase();
  const f = (control.forks || []).find(x => x.owner.toLowerCase() === lc);
  const credit = ledger?.credit ? Object.entries(ledger.credit).find(([k]) => k.toLowerCase() === lc)?.[1] : null;
  const repoName = config.repo.split('/')[1];
  const forkUrl = `https://github.com/${f?.repo || u + '/' + repoName}`;
  const typical = typicalSeconds();
  if (!f) {
    say(el('b', {}, 'Not joined yet. '), justInstalled
      ? 'Your fork appears here within a minute of installing the App on it. If it does not, check that the fork is public and that you picked it when installing.'
      : el('span', {}, 'Do the ', el('a', { href: '#join' }, 'three steps'), '; your fork appears here within a minute of the last one.'));
  } else if (f.need === 'actions') {
    say(el('b', {}, 'Waiting for you. '), 'Actions are off in your fork. ', link(links(config, u).actions, 'Open its Actions page'), ' and press the green button. It gets work at the next hand-out.');
  } else if (f.need === 'sync') {
    say(el('b', {}, 'Waiting for you. '), 'Your fork is older than the workflow we trust. ', link(forkUrl, 'Open your fork'), ', press "Sync fork", then "Update branch".');
  } else if (f.need === 'own') {
    say(el('b', {}, 'Waiting for you. '), 'Your fork has commits of its own on its main branch, so its workflow cannot be trusted. ', link(forkUrl, 'Open your fork'), ', press "Sync fork", then "Discard commits".');
  } else if (f.need === 'resume' || f.state === 'owner_paused') {
    say(el('b', {}, 'Paused by you. '), 'The vol-run workflow is disabled in your fork. ', link(`${forkUrl}/actions/workflows/vol-run.yml`, 'Enable it'), ' to get work again.');
  } else if (f.state === 'suspended') {
    say(el('b', {}, 'Suspended. '), 'A result from your fork was refused, so it gets no work for now. ', link(`https://github.com/${config.repo}/issues`, 'Open an issue'), ' and we will look at it with you.');
  } else if (f.state === 'paused') {
    say(el('b', {}, 'Resting. '), 'The last hand-out to your fork failed. The controller tries again within six hours.');
  }
  const live = (control.assignments || []).find(x => x.owner.toLowerCase() === lc && LIVE.includes(x.state));
  if (live) box.append(card(live, typical, { mine: true }));
  else if (f && f.state === 'active' && !f.need) {
    const every = control.totals?.every_min || 5;
    say(el('b', {}, 'Ready. '), control.totals?.paused ? 'The hand-out is paused by the maintainers for now.' : `Your fork gets work at the next hand-out (every ${every} minutes) while work units are open.`);
  }
  const last = (control.assignments || []).find(x => x.owner.toLowerCase() === lc && !LIVE.includes(x.state));
  if (last && !live) say(el('span', { class: 'muted' }, `Last run: ${last.state}, ${ago(last.finished || last.created)}, ${pl(last.wus.length, 'work unit')}.`));
  if (f) {
    const badge = `${config.controllerUrl}/badge/${encodeURIComponent(f.owner)}.svg`;
    const md = `[![PanDMONium](${badge})](https://github.com/${config.repo})`;
    const copy = el('button', { class: 'btn btn-sm btn-outline', type: 'button' }, 'Copy badge Markdown');
    copy.onclick = async () => { try { await navigator.clipboard.writeText(md); copy.textContent = 'Copied'; } catch { copy.textContent = 'Select the text to copy'; } };
    box.append(el('div', { class: 'mine-foot' },
      el('span', {}, credit ? `Recorded so far: ${pl(credit, 'work unit')}. Thank you.` : 'Nothing recorded yet.'),
      el('img', { src: badge, alt: `PanDMONium badge of ${f.owner}`, height: 20, loading: 'lazy' }), copy,
      f.state === 'active' ? link(`${forkUrl}/actions/workflows/vol-run.yml`, 'Pause my fork', 'muted') : ''));
  }
}

// ---- live now -----------------------------------------------------------------------------------------------
function drawBoard() {
  const box = $('board');
  const recent = $('recent');
  if (!control) {
    box.replaceChildren(el('p', { class: 'note', id: 'board-msg' }, 'The controller is not reachable right now. The progress of the whole search below is still current.'));
    $('live-note').textContent = '';
    return;
  }
  const typical = typicalSeconds();
  const live = control.assignments.filter(a => LIVE.includes(a.state)).sort((x, y) => Number(isMine(y)) - Number(isMine(x)));
  box.replaceChildren();
  if (!live.length) {
    box.append(el('p', { class: 'note', id: 'board-msg' },
      control.totals.active_forks ? `No fork is computing at this moment. Work is handed out every ${control.totals.every_min || 5} minutes.` : 'No fork has joined yet. Be the first: follow the three steps below.'));
  }
  for (const a of live) box.append(card(a, typical, { mine: isMine(a) }));
  const ended = control.assignments.filter(a => !LIVE.includes(a.state)).slice(0, 12);
  recent.replaceChildren(...ended.map(a => el('div', { class: 'r-row', style: `--fork:${forkColor(a.owner)}`, 'data-state': a.state },
    el('b', {}, a.owner), el('span', {}, `${pl(a.wus.length, 'work unit')} (${ranges(a.wus)})`),
    el('span', { class: `r-state s-${a.state}` }, a.state === 'done' ? 'recorded' : a.state),
    el('span', { class: 'muted' }, ago(a.finished || a.created)))));
  if (!ended.length) recent.append(el('p', { class: 'note' }, 'Nothing has finished yet.'));
  const t = control.totals;
  $('live-note').textContent = t.paused ? 'The hand-out is paused by the maintainers.' : `Work is handed out every ${t.every_min || 5} minutes. This view refreshes every 15 seconds.`;
  $('t-forks').textContent = t.active_forks;
  $('t-parts').textContent = t.parts_running;
  const nodes = control.assignments.reduce((s, a) => s + Object.values(a.parts || {}).reduce((x, p) => x + (p.nodes || 0), 0), 0);
  $('t-nodes').textContent = nodes ? big(nodes) : '0';
  $('kicker-text').textContent = live.length ? `${pl(live.length, 'fork')} computing now` : 'Waiting for the next hand-out';
  document.querySelector('.kicker').dataset.live = live.length ? '1' : '0';
}

function drawEvents() {
  const ev = $('events');
  if (!control) { ev.replaceChildren(); return; }
  ev.replaceChildren(...control.events.slice(0, 12).map(e => el('li', { 'data-kind': e.kind },
    el('span', { class: 'ev-t', 'data-t': e.t }, ago(e.t)), el('span', { class: 'ev-d' }, e.detail))));
  if (!control.events.length) ev.append(el('li', { class: 'note' }, 'Nothing yet.'));
}

function drawExplain() {
  const box = $('part-explain');
  const i = control?.info;
  if (!i) { box.replaceChildren(el('p', {}, 'The campaign details load with the live status.')); return; }
  const knots = (i.targets || []).map(t => `${t.name} (${t.L})`);
  box.replaceChildren(
    el('p', {}, `The current campaign, ${i.id}, checks every closed path of ${i.N} steps on the cubic lattice. The search grows the paths step by step, as a tree, and the tree is cut into ${i.M} parts. One part is one branch of that tree. A work unit is ${pl(i.wu_size, 'part')} in a row.`),
    el('p', {}, knots.length
      ? `Every path in a part is tested against the knots whose shortest known length is more than ${i.N}: ${knots.join(', ')}. If no path of ${i.N} steps ties one of them, that knot needs more than ${i.N} steps.`
      : `The campaign tests no knot at this length.`),
    el('p', {}, `A part prints the paths that survive the tests and a count of search nodes. Each result is signed by GitHub, so it counts as if we had run it ourselves.`),
    i.P ? el('p', { class: 'muted' }, 'This campaign uses the plane test, proved in the paper.') : '');
}

// ---- the whole search ---------------------------------------------------------------------------------------
function drawCampaign() {
  const s = ledger;
  if (!s) { $('campaign-name').textContent = 'The campaign status could not be loaded.'; return; }
  const n = s.n_wus || 0;
  const disputed = new Set(s.disputed || []);
  const running = new Map();
  for (const a of control?.assignments || []) if (LIVE.includes(a.state)) for (const w of a.wus) running.set(w, a.owner);
  const open = new Set([...(s.need0 || []), ...(s.need1 || []).map(x => x[0])]);
  const eta = control?.totals?.eta_hours;
  $('campaign-name').textContent = `Campaign ${s.campaign}: ${s.accepted} of ${pl(n, 'work unit')} done.` +
    (control?.totals?.wus_per_day ? ` ${control.totals.wus_per_day} done in the last day; at that pace the rest takes about ${eta < 48 ? pl(Math.round(eta), 'hour') : pl(Math.round(eta / 24), 'day')}.` : '');
  $('strip-done').style.width = `${(100 * (s.accepted || 0)) / Math.max(1, n)}%`;
  const grid = $('wu-grid');
  grid.replaceChildren();
  for (let w = 0; w < n; w++) {
    let cls = 'c', style;
    if (running.has(w)) { cls += ' going'; style = `--fork:${forkColor(running.get(w))}`; }
    else if (disputed.has(w)) cls += ' disp';
    else if (!open.has(w)) cls += ' done';
    grid.append(el('div', { class: cls, style, title: `work unit ${w}` + (running.has(w) ? `: ${running.get(w)} is computing it` : '') }));
  }
  $('generated').textContent = `Ledger updated ${s.generated ? new Date(s.generated).toLocaleString() : ''}.`;
  $('h-done').textContent = s.accepted ?? '0';
  const top = Object.entries(s.credit || {}).sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1)).slice(0, 30);
  $('credit').replaceChildren(...top.map(([who, k], idx) => el('li', { style: `--fork:${forkColor(who)}` },
    el('span', { class: 'rank' }, String(idx + 1)), el('b', {}, who), el('span', {}, pl(k, 'work unit')))));
  if (!top.length) $('credit').append(el('li', { class: 'note' }, 'No work unit is recorded yet.'));
}

// ---- the clocks: once a second, from the times of the last answer ------------------------------------------
function tick() {
  for (const e of document.querySelectorAll('[data-since]')) {
    const since = e.getAttribute('data-since');
    if (!since) continue;
    if (e.classList.contains('c-clock') || e.classList.contains('tclock')) e.textContent = clock(secsSince(since));
  }
  const typical = typicalSeconds();
  if (typical) {
    for (const t of document.querySelectorAll('.tile.t-running[data-since]')) {
      t.style.setProperty('--p', Math.min(0.97, secsSince(t.getAttribute('data-since')) / typical).toFixed(3));
    }
  }
  for (const e of document.querySelectorAll('.ev-t[data-t]')) e.textContent = ago(e.getAttribute('data-t'));
  drawLights();
}
setInterval(tick, 1000);

// ---- polling ------------------------------------------------------------------------------------------------
async function getJson(url) {
  const r = await fetch(url, { cache: 'no-cache' });
  if (!r.ok) throw new Error(`${url}: ${r.status}`);
  return r.json();
}
async function pollControl() {
  try {
    const next = await getJson(`${config.controllerUrl}/status`);
    fresh.clear();
    // A part that turned done since the last poll: a green wave round the knot, and its tile pops once.
    for (const a of next.assignments) {
      for (const [R, p] of Object.entries(a.parts || {})) {
        const key = `${a.id}:${R}`;
        if (p.state === 'done' && !seenDone.has(key)) {
          if (!firstPoll) { fresh.add(key); if (!reduced) knot.burst(key, forkColor(a.owner)); }
          seenDone.add(key);
        }
      }
    }
    control = next;
  } catch { control = null; }
  firstPoll = false;
  drawBoard();
  drawEvents();
  drawExplain();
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
// Poll only while the tab is visible, and at once when it becomes visible again: a hidden tab costs nothing.
const visible = () => document.visibilityState !== 'hidden';
setInterval(() => { if (visible()) pollControl(); }, POLL_MS);
setInterval(() => { if (visible()) pollLedger(); }, LEDGER_POLL_MS);
document.addEventListener('visibilitychange', () => { if (visible()) { pollControl(); pollLedger(); } });
