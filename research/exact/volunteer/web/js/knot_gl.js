// The hero picture, drawn with WebGL: the shortest trefoil on the cubic lattice (24 steps) as a lit
// tube, turning slowly.  Every thread that is computing is a light of its own colour travelling
// through the tube; one trip around the knot is one part, so the light's place shows how far that
// thread is through its part.  A finished part sends a green wave along the tube.
//
// Same interface as KnotView (knot.js), which is used where WebGL is not available:
//   setRate(cores)                 full-speed cores (turning speed and brightness follow it)
//   setPulses([{id, color, pos}])  one light per busy thread; pos in [0, 1) = progress of its part
//   flash(color, ms)               a wash of colour (part saved, part sent, batch done)
//   burst(id, color)               a wave that starts at the light `id` and runs once around the knot
import { TREFOIL, pathOf } from './knot.js';

const RING = 18;          // vertices around the tube
const PER_STEP = 10;      // centre-line samples per lattice step
const ROUND = 0.32;       // corner rounding, in lattice steps
const TUBE = 0.17;        // tube radius, in lattice steps
const MAXP = 16;          // lights drawn at most

const VS = `
attribute vec3 aPos; attribute vec3 aNor; attribute float aS;
uniform mat4 uMV; uniform mat4 uP;
varying vec3 vN; varying vec3 vV; varying float vS; varying float vZ;
void main() {
  vec4 p = uMV * vec4(aPos, 1.0);
  vN = mat3(uMV) * aNor; vV = -p.xyz; vS = aS; vZ = p.z;
  gl_Position = uP * p;
}`;

const FS = `
precision highp float;
varying vec3 vN; varying vec3 vV; varying float vS; varying float vZ;
uniform float uL;                       // length of the knot, in lattice steps
uniform vec4 uPulse[${MAXP}];           // xyz: colour, w: head position (steps); w < 0: unused
uniform vec4 uWave[4];                  // xyz: colour (already faded), w: front position (steps); w < 0: unused
uniform vec3 uBase; uniform vec3 uBg; uniform vec4 uFlash; uniform float uZn; uniform float uZf;
uniform float uGlow;
float behind(float head, float s) { float d = head - s; return d - uL * floor(d / uL); }
void main() {
  vec3 n = normalize(vN); vec3 v = normalize(vV);
  vec3 l = normalize(vec3(-0.45, 0.75, 0.6));
  float dif = max(dot(n, l), 0.0);
  float spec = pow(max(dot(reflect(-l, n), v), 0.0), 40.0);
  float rim = pow(1.0 - max(dot(n, v), 0.0), 2.2);
  float shade = 0.5 + 0.5 * dif;
  // the white tube fades a little towards the background with depth; the lights do not
  float far = clamp((-vZ - uZn) / (uZf - uZn), 0.0, 1.0);
  vec3 col = mix(uBase * shade, uBg, far * 0.32);
  // each thread's light: the tube takes the thread's colour along a trail behind the head
  for (int i = 0; i < ${MAXP}; i++) {
    if (uPulse[i].w < 0.0) continue;
    float d = behind(uPulse[i].w, vS);
    float a = (d < 6.0 ? 1.0 - d / 6.0 : 0.0);    // the trail: full colour at the head, gone 6 steps back
    a = sqrt(a) * (0.75 + 0.25 * uGlow);
    float ahead = uL - d;                          // a short, sharp front just ahead of the head
    float head = exp(-d * d * 6.0) + (ahead < 0.6 ? exp(-ahead * ahead * 30.0) : 0.0);
    a = clamp(max(a, head), 0.0, 1.0);
    vec3 lit = uPulse[i].rgb * (0.7 + 0.45 * dif) + vec3(1.0) * head * 0.25;
    col = mix(col, lit, a);
  }
  col += vec3(0.5) * spec;
  vec3 emit = vec3(0.0);
  for (int i = 0; i < 4; i++) {
    if (uWave[i].w < 0.0) continue;
    float b = behind(uWave[i].w, vS);
    float d = min(b, uL - b);
    emit += uWave[i].rgb * exp(-d * d * 1.5) * 1.3;
  }
  col = col + emit + rim * vec3(0.35, 0.55, 0.75) * 0.25;
  col = mix(col, uFlash.rgb, uFlash.a);
  gl_FragColor = vec4(col, 1.0);
}`;

function hexRgb(c, dflt = [1, 1, 1]) {
  const m = /^#([0-9a-f]{6})$/i.exec(String(c).trim());
  if (!m) return dflt;
  const v = parseInt(m[1], 16);
  return [(v >> 16) / 255, ((v >> 8) & 255) / 255, (v & 255) / 255];
}
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
const mul = (a, k) => [a[0] * k, a[1] * k, a[2] * k];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const norm = a => { const l = Math.hypot(...a) || 1; return mul(a, 1 / l); };

/** The centre line: the closed lattice path with rounded corners, as points with arc length s. */
function centreLine(word) {
  const P = pathOf(word);
  const n = P.length;
  const pts = [];
  for (let i = 0; i < n; i++) {
    const a = P[i], b = P[(i + 1) % n], c = P[(i + 2) % n];
    // the straight part of step a->b (after a's rounding, before b's), then the rounded corner at b
    const d1 = sub(b, a), d2 = sub(c, b);
    const straight = Math.round(PER_STEP * (1 - 2 * ROUND));
    for (let k = 0; k < straight; k++) pts.push(add(a, mul(d1, ROUND + (1 - 2 * ROUND) * k / straight)));
    const corner = PER_STEP - straight;
    const p0 = add(a, mul(d1, 1 - ROUND)), p2 = add(b, mul(d2, ROUND));
    for (let k = 0; k < corner; k++) {
      const t = k / corner;   // quadratic Bezier with control point b (a straight line when d1 = d2)
      pts.push(add(add(mul(p0, (1 - t) * (1 - t)), mul(b, 2 * t * (1 - t))), mul(p2, t * t)));
    }
  }
  // arc length, scaled so that one lattice step is 1
  const s = [0];
  for (let i = 1; i < pts.length; i++) s.push(s[i - 1] + Math.hypot(...sub(pts[i], pts[i - 1])));
  const total = s[s.length - 1] + Math.hypot(...sub(pts[0], pts[pts.length - 1]));
  return { pts, s: s.map(x => (x * n) / total), L: n };
}

function buildMesh(word) {
  const { pts, s, L } = centreLine(word);
  const m = pts.length;
  const T = pts.map((p, i) => norm(sub(pts[(i + 1) % m], pts[(i + m - 1) % m])));
  // parallel-transport frames (the tube is round, so a twist at the seam does not show)
  let N = norm(cross(T[0], Math.abs(T[0][2]) < 0.9 ? [0, 0, 1] : [1, 0, 0]));
  const Ns = [];
  for (let i = 0; i < m; i++) {
    if (i) { N = norm(sub(N, mul(T[i], dot(N, T[i])))); }
    Ns.push(N);
  }
  // transported once around, N comes back turned by an angle about T[0]; undo it gradually, so the
  // two ends of the tube meet without a twist
  const back = norm(sub(Ns[m - 1], mul(T[0], dot(Ns[m - 1], T[0]))));
  const twist = Math.atan2(dot(cross(Ns[0], back), T[0]), dot(Ns[0], back));
  const frames = Ns.map((n0, i) => {
    const a = -twist * i / m, B0 = cross(T[i], n0);
    const n1 = add(mul(n0, Math.cos(a)), mul(B0, Math.sin(a)));
    return [n1, cross(T[i], n1)];
  });
  const pos = [], nor = [], arc = [], idx = [];
  for (let i = 0; i <= m; i++) {
    const j = i % m;
    const [A, B] = frames[j];
    for (let k = 0; k < RING; k++) {
      const th = (2 * Math.PI * k) / RING;
      const d = add(mul(A, Math.cos(th)), mul(B, Math.sin(th)));
      pos.push(...add(pts[j], mul(d, TUBE)));
      nor.push(...d);
      arc.push(i === m ? L : s[j]);
    }
  }
  for (let i = 0; i < m; i++) {
    for (let k = 0; k < RING; k++) {
      const a = i * RING + k, b = i * RING + ((k + 1) % RING), c = a + RING, d = b + RING;
      idx.push(a, c, b, b, c, d);
    }
  }
  const radius = Math.max(...pts.map(p => Math.hypot(...p))) + TUBE;
  return { pos: new Float32Array(pos), nor: new Float32Array(nor), arc: new Float32Array(arc),
    idx: new Uint16Array(idx), L, radius };
}

function compile(gl, type, src) {
  const sh = gl.createShader(type);
  gl.shaderSource(sh, src);
  gl.compileShader(sh);
  if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(sh));
  return sh;
}

function rotX(a) { const c = Math.cos(a), s = Math.sin(a); return [1, 0, 0, 0, 0, c, s, 0, 0, -s, c, 0, 0, 0, 0, 1]; }
function rotZ(a) { const c = Math.cos(a), s = Math.sin(a); return [c, s, 0, 0, -s, c, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]; }
function rotY(a) { const c = Math.cos(a), s = Math.sin(a); return [c, 0, -s, 0, 0, 1, 0, 0, s, 0, c, 0, 0, 0, 0, 1]; }
function mm(a, b) {           // column-major 4x4 product a*b
  const o = new Array(16).fill(0);
  for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) for (let k = 0; k < 4; k++) o[c * 4 + r] += a[k * 4 + r] * b[c * 4 + k];
  return o;
}

export class KnotGL {
  /** Throws when WebGL is not available (the caller then uses KnotView). */
  constructor(canvas, { word = TREFOIL } = {}) {
    const gl = canvas.getContext('webgl', { antialias: true, alpha: true, premultipliedAlpha: true });
    if (!gl) throw new Error('no WebGL');
    this.cv = canvas;
    this.gl = gl;
    const prog = gl.createProgram();
    gl.attachShader(prog, compile(gl, gl.VERTEX_SHADER, VS));
    gl.attachShader(prog, compile(gl, gl.FRAGMENT_SHADER, FS));
    gl.linkProgram(prog);
    if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(prog));
    gl.useProgram(prog);
    this.prog = prog;
    const mesh = buildMesh(word);
    this.mesh = mesh;
    const buf = (data, name, size) => {
      const b = gl.createBuffer();
      gl.bindBuffer(gl.ARRAY_BUFFER, b);
      gl.bufferData(gl.ARRAY_BUFFER, data, gl.STATIC_DRAW);
      const loc = gl.getAttribLocation(prog, name);
      gl.enableVertexAttribArray(loc);
      gl.vertexAttribPointer(loc, size, gl.FLOAT, false, 0, 0);
    };
    buf(mesh.pos, 'aPos', 3);
    buf(mesh.nor, 'aNor', 3);
    buf(mesh.arc, 'aS', 1);
    const ib = gl.createBuffer();
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, ib);
    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, mesh.idx, gl.STATIC_DRAW);
    this.u = {};
    for (const n of ['uMV', 'uP', 'uL', 'uPulse', 'uWave', 'uBase', 'uBg', 'uFlash', 'uZn', 'uZf', 'uGlow']) {
      this.u[n] = gl.getUniformLocation(prog, n);
    }
    gl.enable(gl.DEPTH_TEST);
    gl.enable(gl.CULL_FACE);

    this.angle = 0.8;
    this.rate = 0;
    this.shown = 0;
    this.pulses = new Map();         // id -> {color [r,g,b], pos (target, 0..1), cur (drawn, steps)}
    this.waves = [];                 // {color, t0}
    this.flashUntil = 0;
    this.flashColor = [0, 0.75, 0.55];
    this.flashMs = 700;
    this.tiltX = 0; this.tiltY = 0; this.aimX = 0; this.aimY = 0;
    this.reduce = matchMedia('(prefers-reduced-motion: reduce)').matches;
    this.visible = true;
    new IntersectionObserver(es => { this.visible = es[0].isIntersecting; }).observe(canvas);
    const host = canvas.closest('header') || canvas;
    host.addEventListener('pointermove', e => {
      const r = canvas.getBoundingClientRect();
      this.aimX = Math.max(-1, Math.min(1, (e.clientX - (r.left + r.width / 2)) / (r.width || 1)));
      this.aimY = Math.max(-1, Math.min(1, (e.clientY - (r.top + r.height / 2)) / (r.height || 1)));
    });
    host.addEventListener('pointerleave', () => { this.aimX = 0; this.aimY = 0; });
    this.last = performance.now();
    this.frame = this.frame.bind(this);
    requestAnimationFrame(this.frame);
  }

  setRate(cores) { this.rate = Math.max(0, cores || 0); }

  setPulses(list) {
    const seen = new Set();
    for (const p of list) {
      seen.add(p.id);
      const e = this.pulses.get(p.id);
      const pos = ((p.pos % 1) + 1) % 1;
      if (e) { e.pos = pos; e.color = hexRgb(p.color); }
      else this.pulses.set(p.id, { pos, cur: pos * this.mesh.L, color: hexRgb(p.color), born: performance.now() });
    }
    for (const id of [...this.pulses.keys()]) if (!seen.has(id)) this.pulses.delete(id);
  }

  flash(color = '#009e73', ms = 700) {
    this.flashColor = hexRgb(color);
    this.flashMs = ms;
    this.flashUntil = performance.now() + ms;
  }

  burst(id, color = '#00c08b') {
    const p = this.pulses.get(id);
    this.waves.push({ color: hexRgb(color), start: p ? p.cur : 0, t0: performance.now() });
    if (this.waves.length > 4) this.waves.shift();
  }

  frame(now) {
    requestAnimationFrame(this.frame);
    const dt = Math.min(0.1, (now - this.last) / 1000);
    this.last = now;
    if (document.hidden || !this.visible) return;
    this.shown += (this.rate - this.shown) * Math.min(1, dt * 2);
    if (!this.reduce) {
      this.angle += dt * (0.1 + 0.04 * Math.min(this.shown, 8));
      this.tiltX += (this.aimY * 0.35 - this.tiltX) * Math.min(1, dt * 3);
      this.tiltY += (this.aimX * 0.45 - this.tiltY) * Math.min(1, dt * 3);
    }
    const L = this.mesh.L;
    for (const p of this.pulses.values()) {
      // ease the drawn head towards the thread's progress, always forwards around the loop
      const target = p.pos * L;
      let d = target - p.cur;
      d -= L * Math.floor(d / L);
      p.cur = (p.cur + (this.reduce ? d : d * Math.min(1, dt * 2.5))) % L;
    }
    this.draw(now);
  }

  draw(now) {
    const { gl, cv } = this;
    const dpr = Math.min(2, window.devicePixelRatio || 1);
    const w = cv.clientWidth, h = cv.clientHeight;
    if (!w || !h) return;
    if (cv.width !== Math.round(w * dpr) || cv.height !== Math.round(h * dpr)) {
      cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr);
    }
    gl.viewport(0, 0, cv.width, cv.height);
    gl.clearColor(0, 0, 0, 0);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);

    const css = getComputedStyle(cv);
    const bg = hexRgb(css.getPropertyValue('--knot-bg'), [0, 0.45, 0.7]);
    const base = hexRgb(css.getPropertyValue('--knot-fg'), [1, 1, 1]);
    const R = this.mesh.radius;
    const dist = R * 5.0;
    // model: turn about the vertical axis, tilt towards the viewer, follow the pointer a little
    let M = rotZ(this.angle);
    M = mm(rotX(-1.05 + this.tiltX), M);
    M = mm(rotY(this.tiltY), M);
    M[14] -= dist;
    const f = 1 / Math.tan((26 * Math.PI) / 360);
    const asp = w / h;
    const zn = dist - R * 1.2, zf = dist + R * 1.2;
    const P = [f / asp, 0, 0, 0, 0, f, 0, 0, 0, 0, (zf + zn) / (zn - zf), -1, 0, 0, (2 * zf * zn) / (zn - zf), 0];
    const u = this.u;
    gl.uniformMatrix4fv(u.uMV, false, new Float32Array(M));
    gl.uniformMatrix4fv(u.uP, false, new Float32Array(P));
    gl.uniform1f(u.uL, this.mesh.L);
    gl.uniform3fv(u.uBase, base);
    gl.uniform3fv(u.uBg, bg);
    gl.uniform1f(u.uZn, dist - R);
    gl.uniform1f(u.uZf, dist + R);
    gl.uniform1f(u.uGlow, 0.35 + 0.65 * Math.min(1, this.shown));
    const pulses = new Float32Array(4 * MAXP).fill(-1);
    let i = 0;
    for (const p of this.pulses.values()) {
      if (i >= MAXP) break;
      const fade = Math.min(1, (now - p.born) / 600);
      pulses.set([p.color[0] * fade, p.color[1] * fade, p.color[2] * fade, p.cur], 4 * i++);
    }
    gl.uniform4fv(u.uPulse, pulses);
    const waves = new Float32Array(16).fill(-1);
    this.waves = this.waves.filter(wv => now - wv.t0 < 2200);
    this.waves.forEach((wv, k) => {
      const age = (now - wv.t0) / 2200;             // 0..1: the wave runs once around the knot
      const fade = 1 - age;
      waves.set([wv.color[0] * fade, wv.color[1] * fade, wv.color[2] * fade,
        (wv.start + age * this.mesh.L) % this.mesh.L], 4 * k);
    });
    gl.uniform4fv(u.uWave, waves);
    const fl = now < this.flashUntil ? (this.flashUntil - now) / this.flashMs : 0;
    gl.uniform4f(u.uFlash, ...this.flashColor, Math.min(0.85, fl * 0.9));
    gl.drawElements(gl.TRIANGLES, this.mesh.idx.length, gl.UNSIGNED_SHORT, 0);
  }
}
