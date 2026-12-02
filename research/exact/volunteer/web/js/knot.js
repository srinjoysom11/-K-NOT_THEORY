// The hero picture: the shortest trefoil on the cubic lattice (24 steps), turning slowly, with
// light flowing along it.  The flow speed follows the compute the volunteer is giving, so the picture
// is itself a live meter: still when idle, faster with more full-speed cores.  No DOM other than the
// canvas it is given.
//
// Drawing: the closed path is cut into short pieces; the pieces are drawn from back to front, each
// first as a wide stroke in the background colour and then as a narrower white stroke.  A piece in
// front therefore cuts a gap into the strand behind it, which is how knot diagrams show crossings.

export const TREFOIL = 'wsusseddnnuusuwwddeeennw';
const STEP = { e: [1, 0, 0], w: [-1, 0, 0], n: [0, 1, 0], s: [0, -1, 0], u: [0, 0, 1], d: [0, 0, -1] };
const SUB = 6;   // pieces per lattice step

/** The vertices of the closed lattice path of a word, centred at the origin. */
export function pathOf(word) {
  const pts = [[0, 0, 0]];
  for (const ch of word) {
    const [x, y, z] = pts[pts.length - 1];
    const d = STEP[ch];
    pts.push([x + d[0], y + d[1], z + d[2]]);
  }
  pts.pop();                       // the walk is closed: the last point is the first
  const c = [0, 1, 2].map(i => pts.reduce((s, p) => s + p[i], 0) / pts.length);
  return pts.map(p => p.map((v, i) => v - c[i]));
}

export class KnotView {
  constructor(canvas, { word = TREFOIL } = {}) {
    this.cv = canvas;
    this.g = canvas.getContext('2d');
    const P = pathOf(word);
    this.n = P.length;
    this.pts = [];                 // fine points along the closed path
    for (let i = 0; i < P.length; i++) {
      const a = P[i], b = P[(i + 1) % P.length];
      for (let k = 0; k < SUB; k++) {
        const t = k / SUB;
        this.pts.push([a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t]);
      }
    }
    this.radius = Math.max(...P.map(p => Math.hypot(...p))) + 0.6;
    this.angle = 0.8;              // a view in which the three lobes separate
    this.flow = 0;                 // position of the light along the path, in lattice steps
    this.rate = 0;                 // full-speed cores (from the meter); 0 = idle
    this.shown = 0;                // the rate actually drawn (eases towards rate)
    this.flashUntil = 0;
    this.flashColor = '#009e73';
    this.reduce = matchMedia('(prefers-reduced-motion: reduce)').matches;
    this.last = performance.now();
    this.frame = this.frame.bind(this);
    requestAnimationFrame(this.frame);
  }

  setRate(cores) { this.rate = Math.max(0, cores || 0); }

  /** One light per busy thread: [{id, color, pos}], pos in [0, 1) = progress of its part. */
  setPulses(list) { this.pulses = list.map(p => ({ color: p.color, pos: ((p.pos % 1) + 1) % 1 })); }

  burst(id, color = '#00c08b') { this.flash(color, 900); }

  /** A short wash of colour over the whole knot (a part saved, a batch done). */
  flash(color = '#009e73', ms = 700) {
    this.flashColor = color;
    this.flashUntil = performance.now() + ms;
  }

  colors() {
    const s = getComputedStyle(this.cv);
    return {
      bg: s.getPropertyValue('--knot-bg').trim() || '#0072b2',
      fg: s.getPropertyValue('--knot-fg').trim() || '#ffffff',
      glow: s.getPropertyValue('--knot-glow').trim() || '#ffb27a',
      dot: s.getPropertyValue('--knot-dot').trim() || 'rgba(255,255,255,.28)',
    };
  }

  frame(now) {
    requestAnimationFrame(this.frame);
    if (document.hidden) { this.last = now; return; }
    const dt = Math.min(0.1, (now - this.last) / 1000);
    this.last = now;
    this.shown += (this.rate - this.shown) * Math.min(1, dt * 2);
    if (!this.reduce) {
      this.angle += dt * (0.12 + 0.05 * Math.min(this.shown, 8));
      this.flow += dt * this.shown * 2.2;      // lattice steps per second per full-speed core
    }
    this.draw(now);
  }

  draw(now) {
    const cv = this.cv, g = this.g;
    const dpr = window.devicePixelRatio || 1;
    const w = cv.clientWidth, h = cv.clientHeight;
    if (!w || !h) return;
    if (cv.width !== Math.round(w * dpr) || cv.height !== Math.round(h * dpr)) {
      cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr);
    }
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.clearRect(0, 0, w, h);
    const C = this.colors();
    const scale = Math.min(w, h) / (2 * this.radius) * 0.92;
    const ca = Math.cos(this.angle), sa = Math.sin(this.angle);
    const tilt = 0.52, ct = Math.cos(tilt), st = Math.sin(tilt);
    const proj = ([x, y, z]) => {
      const x1 = x * ca - y * sa, y1 = x * sa + y * ca;   // turn about the vertical (z) axis
      const y2 = y1 * ct - z * st, z2 = y1 * st + z * ct; // tilt towards the viewer
      return [w / 2 + x1 * scale, h / 2 - z2 * scale, y2];  // y2: depth (larger = farther)
    };
    const Q = this.pts.map(proj);
    const m = Q.length;

    // the lattice points of the path, faint
    g.fillStyle = C.dot;
    for (let i = 0; i < m; i += SUB) { g.beginPath(); g.arc(Q[i][0], Q[i][1], 1.6, 0, 7); g.fill(); }

    const pieces = [];
    for (let i = 0; i < m; i++) pieces.push(i);
    pieces.sort((a, b) => (Q[b][2] + Q[(b + 1) % m][2]) - (Q[a][2] + Q[(a + 1) % m][2]));

    const lw = Math.max(2.5, scale * 0.12);
    // depth cue: strands farther away are drawn fainter, so the picture reads as 3D
    let zmin = Infinity, zmax = -Infinity;
    for (const q of Q) { zmin = Math.min(zmin, q[2]); zmax = Math.max(zmax, q[2]); }
    const zr = Math.max(1e-6, zmax - zmin);
    const flashing = now < this.flashUntil;
    const fl = flashing ? (this.flashUntil - now) / 700 : 0;
    // one light per busy thread when known; otherwise three lights moving with the compute rate
    const own = this.pulses && this.pulses.length;
    const heads = own ? this.pulses.map(p => p.pos * this.n)
      : [0, 1 / 3, 2 / 3].map(f => (this.flow + f * this.n) % this.n);
    const headColor = own ? this.pulses.map(p => p.color) : heads.map(() => C.glow);
    for (const i of pieces) {
      const a = Q[i], b = Q[(i + 1) % m];
      g.lineWidth = lw + lw * 0.9;
      g.lineCap = 'butt';
      g.strokeStyle = C.bg;
      g.beginPath(); g.moveTo(a[0], a[1]); g.lineTo(b[0], b[1]); g.stroke();
      // brightness: a light just behind each head, fading back along the strand
      const pos = i / SUB;
      let k = 0;
      let glow = C.glow;
      if (this.shown > 0.02 || own) {
        heads.forEach((hd, j) => {
          let dist = hd - pos;
          if (dist < 0) dist += this.n;
          if (dist < 3.2 && 1 - dist / 3.2 > k) { k = 1 - dist / 3.2; glow = headColor[j]; }
        });
        if (!own) k *= Math.min(1, this.shown);
      }
      g.lineWidth = lw;
      g.lineCap = 'round';
      const far = 0.42 * ((a[2] + b[2]) / 2 - zmin) / zr;   // 0 = nearest, 0.42 = farthest
      g.strokeStyle = mix(k > 0.01 ? mix(C.fg, glow, k) : C.fg, C.bg, far);
      if (flashing) g.strokeStyle = mix(g.strokeStyle, this.flashColor, Math.min(1, fl * 1.2));
      g.beginPath(); g.moveTo(a[0], a[1]); g.lineTo(b[0], b[1]); g.stroke();
    }
  }
}

function hex(c) {
  const m = /^#([0-9a-f]{6})$/i.exec(c);
  if (!m) return [255, 255, 255];
  const v = parseInt(m[1], 16);
  return [v >> 16, (v >> 8) & 255, v & 255];
}
function mix(a, b, t) {
  const A = a.startsWith('#') ? hex(a) : (a.match(/\d+/g) || [255, 255, 255]).slice(0, 3).map(Number);
  const B = hex(b);
  return `rgb(${A.map((v, i) => Math.round(v + (B[i] - v) * t)).join(',')})`;
}
