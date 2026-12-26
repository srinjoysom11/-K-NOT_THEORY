#!/usr/bin/env python3
"""Numerical test of `Lattice.Cut.Doubles` (lean/lattice/Lattice/CutEnd.lean).

Builds the curve of CutData / CutCurve / CutFront, finds all double points of its shadow, takes for WR / WL the
upper points of all wrongly ordered double points (this choice is forced by `Front.Ok`), and checks `sep` and the
count against `Chain.cost`.

Offsets: per face, ordered by the levels of the joints, magnitude 3^rank, signs from the chains, then a small random
perturbation. Two modes for the cell that carries the one crossing of a chain:
  common : one cell for all four phases (one `o` for all phases; false, not what `Doubles` asks)
  phase  : one cell per phase (offsets depend on the phase i; what `Doubles` asks)

usage: doubles_test.py stored | random N SEED [dense|cable]     (MODES=phase or common to run one mode)

Result: mode phase passes; mode common fails (see common_offset.py): one `o` cannot serve all four phases.
"""
import cmath, math, random, sys, os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '../../../lattice_conjecture/data/polygons_1295.txt')
VEC = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
LET = 'ewnsud'
def opp(s): return s ^ 1
def hv(s): return VEC[s][:2]
def u(s): return complex(*hv(s))
def tau(s): return 1 + 0j if hv(s)[0] == 0 else 1j
def rot(A, c): return (c + 4) % 6 if A == 0 else (c + 2) % 6 if A == 1 else c

def vertices(w):
    p, out = (0, 0, 0), []
    for s in w:
        out.append(p)
        p = tuple(a + b for a, b in zip(p, VEC[s]))
    return out, p

def valid(w):
    """the conditions of `structure Polygon`"""
    n = len(w)
    if n <= 2:
        return False
    for i in range(n):
        a, b, c = w[i], w[(i + 1) % n], w[(i + 2) % n]
        if c == opp(a):
            return False
        if a // 2 != b // 2 and c // 2 not in (a // 2, b // 2):
            if w[(i + 3) % n] == opp(a) and w[(i + 4) % n] == opp(b):
                return False
    v, end = vertices(w)
    return end == (0, 0, 0) and len(set(v)) == n

# ---------------------------------------------------------------- cells, pieces, chains

def ang(x, y):
    if y == x: return 2 * (x - 1)
    if (y + 4 - x) % 4 == 1: return 2 * (x - 1) + 1
    return (2 * (x - 1) + 7) % 8
def hcode(A, c):
    if c // 2 == A: return 0
    if c // 2 == (A + 1) % 3: return 1 if c % 2 == 0 else 3
    return 2 if c % 2 == 0 else 4
def qdir(p, h): return ang(hcode(2, p), hcode(2, h))

def wrong(sg, n, Ms, Mt, qs, qt):
    return Mt + n + (sg * qt - Mt - n) % 4 <= Ms + n + (sg * qs - Ms - n) % 4

class Poly:
    def __init__(self, w):
        self.w, n = w, len(w)
        v, _ = vertices(w)
        hs = [i for i in range(n) if w[i] < 4]
        K = self.K = len(hs)
        self.cin, self.cout, self.zin, self.zout, self.site, self.len = [], [], [], [], [], []
        for q in range(K):
            i, j = hs[q], hs[(q + 1) % K]
            self.cin.append(opp(w[i])); self.cout.append(w[j])
            self.zin.append(v[(i + 1) % n][2]); self.zout.append(v[j][2])
            self.site.append(v[(i + 1) % n][:2]); self.len.append((j - i - 1) % n)
        self.M = [a + b for a, b in zip(self.zin, self.zout)]
        self.pieces = [q for q in range(K) if self.cin[q] != self.cout[q]]
        N = self.N = len(self.pieces)
        self.joint_of = [None] * K
        for j in range(N):
            q, end = self.pieces[j], self.pieces[(j + 1) % N]
            while True:
                self.joint_of[q] = j
                q = (q + 1) % K
                if q == end:
                    break

    # states (c, d, eps)
    def above(self, c, d):
        return self.site[c] == self.site[d] and 2 <= self.M[d] - self.M[c] <= 3
    def shift(self, x, k=1):
        c, d, e = x
        return ((c + k) % self.K, (d + (k if e else -k)) % self.K, e)
    def fo(self, e, d): return self.cout[d] if e else self.cin[d]
    def fi(self, e, d): return self.cin[d] if e else self.cout[d]
    def ahead(self, x): return self.cout[x[0]] == self.fo(x[2], x[1])
    def behind(self, x): return self.cin[x[0]] == self.fi(x[2], x[1])
    def link(self, x): return self.above(x[0], x[1]) and self.ahead(x) and self.above(*self.shift(x)[:2])

    def chains(self):
        by_site = {}
        for q in range(self.K):
            by_site.setdefault(self.site[q], []).append(q)
        out = []
        for qs in by_site.values():
            for c in qs:
                for d in qs:
                    if not self.above(c, d):
                        continue
                    for e in (True, False):
                        x = (c, d, e)
                        if not (self.ahead(x) or self.behind(x)) or self.link(self.shift(x, -1)):
                            continue
                        states = [x]
                        while self.link(states[-1]):
                            states.append(self.shift(states[-1]))
                            assert len(states) <= self.K, 'cyclic chain'
                        out.append(states)
        return out

    def cost_data(self, states):
        """for a full chain: the phases (sigma, n) that are wrong in every cell; and per cell"""
        table = []
        for c, d, e in states:
            dc = self.zout[c] - self.zin[c]
            dd = self.zout[d] - self.zin[d]
            dt = dd if e else -dd
            ks, kt = self.zin[c], self.zin[d] if e else self.zout[d]
            ps = opp(self.cin[c])                 # travel direction into the cell
            pt = opp(self.fi(e, d))
            qs, qt = qdir(ps, self.cout[c]), qdir(pt, self.fo(e, d))
            table.append({(sg, n): wrong(sg, n, 2 * ks + dc, 2 * kt + dt, qs, qt)
                          for sg in (1, -1) for n in range(1, 5)})
        return table

# ---------------------------------------------------------------- offsets

def seg_cross(A, B, C, D):
    """parameters of the crossing point of two segments, or None; 'overlap' if collinear and overlapping"""
    r, s = B - A, D - C
    den = (r.conjugate() * s).imag
    q = C - A
    if abs(den) <= 1e-13 * abs(r) * abs(s):
        if abs((r.conjugate() * q).imag) <= 1e-13 * abs(r):
            t0 = (q * r.conjugate()).real / abs(r) ** 2
            t1 = ((D - A) * r.conjugate()).real / abs(r) ** 2
            if max(t0, t1) > 0 and min(t0, t1) < 1:
                return 'overlap'
        return None
    t = (q.conjugate() * s).imag / den
    v = (q.conjugate() * r).imag / den
    if -1e-12 <= t <= 1 + 1e-12 and -1e-12 <= v <= 1 + 1e-12:
        return t, v
    return None

def S(P, q): return complex(*P.site[q])
def mid(P, q): return S(P, q) + u(P.cout[q]) / 2

def constraints(P, states):
    """the shared faces of a chain: index k = entry side of cell k; returns (faces, s_start, s_end)"""
    x, last = states[0], states[-1]
    m = len(states)
    faces = {}
    def add(k, qc, qd):
        h = u(P.cout[qc])
        chi = 1 if (h.conjugate() * tau(P.cout[qc])).imag > 0 else -1
        Jc, Jd = P.joint_of[qc], P.joint_of[qd]
        assert mid(P, qc) == mid(P, qd), 'not a common face'
        faces[k] = (Jc, Jd, chi)
    for k, (c, d, e) in enumerate(states):
        if P.behind((c, d, e)):
            add(k, (c - 1) % P.K, (d - 1) % P.K if e else d)
        if P.ahead((c, d, e)):
            add(k + 1, c, d if e else (d - 1) % P.K)

    def forced(state, face_at_exit):
        c, d, e = state
        Jc, Jd, chi = faces[m if face_at_exit else m - 1 if m - 1 in faces else 0]
        A = S(P, c) + u(P.cin[c]) / 2
        B = S(P, c) + u(P.cout[c]) / 2
        C = S(P, c) + u(P.fi(e, d)) / 2
        E = S(P, c) + u(P.fo(e, d)) / 2
        good = []
        for lam in (1, -1):
            if face_at_exit:          # first cell: the strands share the exit
                E2 = E + lam * chi * 0.01 * tau(P.cout[c])
                B2 = B
            else:                     # last cell: the strands share the entry
                C = S(P, c) + u(P.fi(e, d)) / 2 + lam * chi_in * 0.01 * tau(P.cout[(c - 1) % P.K])
                E2, B2 = E, B
            if seg_cross(A, B2, C, E2) is None:
                good.append(lam)
        assert len(good) == 1, ('forced side not unique', good)
        return good[0]

    s0 = s1 = None
    if not P.behind(x):
        # face 1 = exit of the first cell
        Jc, Jd, chi = faces[1]
        c, d, e = x
        A, B = S(P, c) + u(P.cin[c]) / 2, S(P, c) + u(P.cout[c]) / 2
        C = S(P, c) + u(P.fi(e, d)) / 2
        good = [lam for lam in (1, -1)
                if seg_cross(A, B, C, B + lam * chi * 0.01 * tau(P.cout[c])) is None]
        assert len(good) == 1, ('start side', good)
        s0 = good[0]
    if not P.ahead(last):
        Jc, Jd, chi = faces[m - 1]
        c, d, e = last
        A, B = S(P, c) + u(P.cin[c]) / 2, S(P, c) + u(P.cout[c]) / 2
        E = S(P, c) + u(P.fo(e, d)) / 2
        t = tau(P.cout[(c - 1) % P.K])
        good = [lam for lam in (1, -1) if seg_cross(A, B, A + lam * chi * 0.01 * t, E) is None]
        assert len(good) == 1, ('end side', good)
        s1 = good[0]
    if s0 is None:
        s0 = s1 if s1 is not None else 1
    if s1 is None:
        s1 = s0
    return faces, s0, s1

def offsets(P, chains, info, cross_at, rng):
    """o[j] for every joint: cross_at[chain] = the cell that carries the crossing"""
    sign = {}
    for t, states in enumerate(chains):
        faces, s0, s1 = info[t]
        for k, (Jc, Jd, chi) in faces.items():
            lam = s0 if k <= cross_at[t] else s1
            val = lam * chi
            assert sign.setdefault(Jd, val) == val, ('two constraints on one joint', Jd)
    h = [min(P.zout[q] for q in range(P.K) if P.joint_of[q] == j) for j in range(P.N)]
    by_face = {}
    for j in range(P.N):
        m = mid(P, P.pieces[j])
        by_face.setdefault((round(2 * m.real), round(2 * m.imag)), []).append(j)
    big = max(len(v) for v in by_face.values())
    unit = 0.008 / 3 ** (big - 1)
    o = [0.0] * P.N
    for js in by_face.values():
        for r, j in enumerate(sorted(js, key=lambda j: h[j])):
            o[j] = sign.get(j, 1) * unit * 3 ** r + rng.uniform(-unit / 20, unit / 20)
    return o, unit

# ---------------------------------------------------------------- the curve

def st(t):
    if t <= 0: return 0.0
    if t >= 1: return 1.0
    a, b = math.exp(-1 / t), math.exp(-1 / (1 - t))
    return a / (a + b)

class Bumps:
    """Bb, Ab of CutCurve in the variable x/delta near the ends"""
    def __init__(self, delta, eps, steps=48):
        self.d, self.eps = delta, eps
        # I(r) = int_0^r st(4 s) ds, r in [0,1] ; beta = st(4x/delta) near 0
        fine = 20
        acc, tab = 0.0, [0.0]
        for i in range(steps):
            for k in range(fine):
                r = (i + (k + 0.5) / fine) / steps
                acc += st(4 * r) / (steps * fine)
            tab.append(acc)
        self.steps, self.tab = steps, tab
        self.miss = 1.0 - tab[-1]           # delta * miss = what the end lacks
        self.Ib = 1 - 2 * delta * self.miss
    def psi(self, t): return t * st(2 - 2 * t)
    def dpsi(self, t):
        h = 1e-6
        return (self.psi(t + h) - self.psi(t - h)) / (2 * h)
    def samples(self):
        """(x, Bb, Ab, beta, Ab') for x in [0, delta]"""
        d = self.d
        for i in range(self.steps + 1):
            r = i / self.steps
            yield (d * r, d * self.tab[i] / self.Ib, self.eps * d * self.psi(r), st(4 * r),
                   self.eps * self.dpsi(r))

def turn(w, z):
    return cmath.phase(z * w.conjugate()) / math.pi

class Curve:
    def __init__(self, P, o, bumps):
        self.P, self.o, self.bumps = P, o, bumps
        N, p = P.N, P.pieces
        self.F = [mid(P, p[j]) + o[j] * tau(P.cout[p[j]]) for j in range(N)]
        self.vt = []
        for j in range(N):
            s = P.cout[p[j]]
            if P.cin[p[(j + 1) % N]] == opp(s):
                self.vt.append(u(s))
            else:
                def mu(z):
                    d = z - self.F[j]
                    return (d * tau(s).conjugate()).real / (d * (-u(s)).conjugate()).real
                sense = 1 if mu(self.F[j - 1]) <= mu(self.F[(j + 1) % N]) else -1
                self.vt.append(sense * tau(s))
        self.D = [self.F[j] - self.F[j - 1] for j in range(N)]
        self.phi, self.err = [], []
        for j in range(N):
            q = p[j]
            phi = qdir(opp(P.cin[q]), P.cout[q]) / 4
            self.phi.append(phi)
            self.err.append(turn(cmath.exp(1j * math.pi * phi), self.D[j]))
            assert abs(self.err[j]) < 1 / 16

    def end(self, j, at_one):
        """polyline of the end region of piece j, ordered by x: (x, point, derivative)"""
        P0, P1, v0, v1, D = self.F[j - 1], self.F[j], self.vt[j - 1], self.vt[j], self.D[j]
        I = self.bumps.Ib
        out = []
        for x, B, A, beta, dA in self.bumps.samples():
            if at_one:
                # relative to P1
                out.append((1 - x, -D * B - v1 * A, D * (beta / I) + v1 * dA))
            else:
                out.append((x, D * B + v0 * A, D * (beta / I) + v0 * dA))
        if at_one:
            out.reverse()
        return out

    def height(self, j, deriv, sg, c):
        """hR (sg=1) or hL (sg=-1)"""
        M, phi = self.P.M[self.P.pieces[j]], self.phi[j]
        a = phi + self.err[j] + turn(self.D[j], deriv)
        return sg * a + math.ceil(c + M / 4 - sg * phi)

    def doubles(self):
        """all double points: ((j, x, deriv), (k, y, deriv), where)"""
        P, N = self.P, self.P.N
        out = []
        by_site = {}
        for j in range(N):
            by_site.setdefault(P.site[P.pieces[j]], []).append(j)
        d = self.bumps.d
        for js in by_site.values():
            for a in range(len(js)):
                for b in range(a + 1, len(js)):
                    j, k = js[a], js[b]
                    r = seg_cross(self.F[j - 1], self.F[j], self.F[k - 1], self.F[k])
                    if r == 'overlap':
                        # only possible if N = 2: both pieces use the same two face points
                        assert N == 2, ('overlap', j, k)
                        out.append(((j, 0.5, self.D[j]), (k, 0.5, self.D[k]), 'overlap'))
                        continue
                    if r is None:
                        continue
                    t, v = r
                    if min(t, 1 - t, v, 1 - v) > 4 * d:
                        out.append(((j, t, self.D[j]), (k, v, self.D[k]), 'middle'))
                    else:
                        shared = (k - j) % N in (1, N - 1)
                        assert shared, ('a chord passes through a face point it does not use', j, k, t, v)
        # consecutive pieces near their common face point (they may lie in different cubes)
        for j in range(N):
            k = (j + 1) % N
            A = self.end(j, True)
            B = self.end(k, False)
            for i in range(len(A) - 1):
                for l in range(len(B) - 1):
                    r = seg_cross(A[i][1], A[i + 1][1], B[l][1], B[l + 1][1])
                    if r is None:
                        continue
                    if i == len(A) - 2 and l == 0:      # the joint itself
                        continue
                    if r == 'overlap':
                        raise AssertionError(('overlap at a joint', j))
                    t, v = r
                    x = A[i][0] + t * (A[i + 1][0] - A[i][0])
                    y = B[l][0] + v * (B[l + 1][0] - B[l][0])
                    out.append(((j, x, A[i][2] + t * (A[i + 1][2] - A[i][2])),
                                (k, y, B[l][2] + v * (B[l + 1][2] - B[l][2])), 'joint'))
        return out

    def joint_terms(self, i):
        """|kR(j+1) - kR j| + |kL(j+1) - kL j| for phase i (CutFront: nq, kR, kL), and the turn at each joint"""
        N, P, c = self.P.N, self.P, (2 * i + 1) / 8
        al = cmath.phase(self.vt[0]) / math.pi
        nq, prev = [], al
        for j in range(1, N + 2):
            q = j % N
            am = prev + turn(self.vt[(j - 1) % N], self.D[q])
            nq.append(round(4 * am))
            prev = am + turn(self.D[q], self.vt[q])
        M = [P.M[P.pieces[j % N]] for j in range(1, N + 2)]
        kR = [math.ceil(c + M[j] / 4 - nq[j] / 4) for j in range(N + 1)]
        kL = [-math.ceil(c + M[j] / 4 + nq[j] / 4) for j in range(N + 1)]
        return ([abs(kR[j + 1] - kR[j]) + abs(kL[j + 1] - kL[j]) for j in range(N)],
                [nq[j + 1] - nq[j] for j in range(N)])

# ---------------------------------------------------------------- the check

def check(cur, dbl, i):
    """sep for phase i; returns (|WR|, |WL|) or raises"""
    P = cur.P
    c = (2 * i + 1) / 8
    size = []
    for sg in (1, -1):
        data, W = [], set()
        for (j, x, dx), (k, y, dy), where in dbl:
            zx, zy = P.M[P.pieces[j]] / 2, P.M[P.pieces[k]] / 2
            hx, hy = cur.height(j, dx, sg, c), cur.height(k, dy, sg, c)
            a, b = (j, round(x, 12)), (k, round(y, 12))
            data.append((a, b, zx, zy, hx, hy, where))
            if not (zx - zy) * (hx - hy) > 0:
                if zx == zy:
                    raise AssertionError(('wrong and level', sg, i, j, k, where))
                assert where != 'overlap', ('wrong order along an overlap', sg, i)
                W.add(a if zx > zy else b)
        for a, b, zx, zy, hx, hy, where in data:
            la, lb = a in W, b in W
            ok = ((zx - zy) * (hx - hy) > 0 and not la and not lb) or \
                 (la and not lb and zy < zx and hy < hx + 1) or \
                 (lb and not la and zx < zy and hx < hy + 1)
            if not ok:
                raise AssertionError(('not Ok after lifting', sg, i, a, b, zx, zy, hx, hy, where))
        size.append(len(W))
    return size

def run(w, mode, rng, stats, eps=0.002):
    P = Poly(w)
    chains = P.chains()
    info = [constraints(P, st_) for st_ in chains]
    full, table, expect = [], [], Counter()
    for t, states in enumerate(chains):
        is_full = not P.behind(states[0]) and not P.ahead(states[-1])
        full.append(is_full)
        table.append(P.cost_data(states))
        if is_full:
            for sg in (1, -1):
                for n in range(1, 5):
                    if all(cell[(sg, n)] for cell in table[t]):
                        expect[n] += 1

    def choose(t, ns):
        faces, s0, s1 = info[t]
        if s0 == s1:
            return 0, True
        sg = -s1
        need = [n for n in ns if not all(cell[(sg, n)] for cell in table[t])]
        for k, cell in enumerate(table[t]):
            if not any(cell[(sg, n)] for n in need):
                return k, True
        return 0, False

    total, seen = 0, []
    o = None
    if mode == 'common':
        cross = []
        for t in range(len(chains)):
            k, ok = choose(t, [1, 2, 3, 4])
            if not ok:
                raise AssertionError(('no crossing cell serves all phases', chains[t], info[t][1:],
                                      [[n for n in range(1, 5) if cell[(-info[t][2], n)]] for cell in table[t]]))
            cross.append(k)
    for i in range(4):
        if mode == 'phase' or o is None:
            if mode == 'phase':
                cross = [choose(t, [i + 1])[0] for t in range(len(chains))]
            o, unit = offsets(P, chains, info, cross, rng)
            cur = Curve(P, o, Bumps(unit / 200, eps))
            dbl = cur.doubles()
        if mode == 'phase':
            if i == 0:
                first = cur
            (a, ta), (b, tb) = cur.joint_terms(i), first.joint_terms(i)
            stats['joint term differs between offsets'] += sum(1 for x, y in zip(a, b) if x != y)
            stats['joints whose turn differs between offsets'] += sum(1 for x, y in zip(ta, tb) if x != y)
        nR, nL = check(cur, dbl, i)
        total += nR + nL
        if nR + nL != expect[i + 1]:
            stats['count differs from cost (phase)'] += 1
        stats['double points (mid)'] += sum(1 for d in dbl if d[2] == 'middle')
        stats['overlapping piece pairs (N = 2)'] += sum(1 for d in dbl if d[2] == 'overlap')
        stats['double points (at joints)'] += sum(1 for d in dbl if d[2] == 'joint')
        stats['lifts'] += nR + nL
    cost4 = sum(expect.values())
    assert total <= cost4, ('count', total, cost4)
    # coverage
    stats['views'] += 1
    stats['cells'] += P.K
    stats['pieces'] += P.N
    stats['reversal cells'] += P.K - P.N
    for t, states in enumerate(chains):
        faces, s0, s1 = info[t]
        kind = 'full' if full[t] else 'free-ended'
        stats['chains ' + kind] += 1
        stats['chains with a crossing' if s0 != s1 else 'chains without crossing'] += 1
        stats['chains of length %s' % (len(states) if len(states) < 6 else '>=6')] += 1
        if any(not e for _, _, e in states):
            stats['chains with strands in opposite directions'] += 1
        if full[t] and any(all(c[(sg, n)] for c in table[t]) for sg in (1, -1) for n in range(1, 5)):
            stats['full chains with a wrong phase'] += 1

def test(polys, modes, seed=1):
    out = {}
    for mode in modes:
        rng = random.Random(seed)
        stats, fails = Counter(), []
        for name, w in polys:
            for A in range(3):
                wa = [rot(A, c) for c in w]
                try:
                    run(wa, mode, rng, stats)
                except AssertionError as ex:
                    fails.append((len(w), name, A, ''.join(LET[c] for c in wa), str(ex.args[0])[:400]))
        fails.sort()
        print('== mode', mode, ': polygons', len(polys), 'views passed', stats['views'], 'failed', len(fails))
        for k in sorted(stats):
            print('   %-45s %d' % (k, stats[k]))
        kinds = Counter(f[4].split(',')[0] for f in fails)
        for k, v in kinds.items():
            print('   failure kind', k, v)
            ex = [f for f in fails if f[4].split(',')[0] == k][0]
            print('      smallest: n=%d %s axis %d' % ex[:3])
            print('      word (after rotation)', ex[3])
            print('      ', ex[4])
        out[mode] = fails
    return out

# ---------------------------------------------------------------- polygons

def stored():
    out = []
    for line in open(DATA):
        name, _, word = line.split()
        w = [LET.index(c) for c in word]
        if valid(w):
            out.append((name, w))
    return out

def scaled_box(rng):
    a, b = rng.randint(1, 3), rng.randint(1, 3)
    base = [0] * a + [2] * b + [1] * a + [3] * b
    return [s for s in base for _ in range(2)]

def cable(rng):
    """two or three copies of one planar staircase at nearby levels, closed far away"""
    L = rng.randint(3, 10)
    path = []
    while len(path) < L:
        s = rng.choice([0, 0, 2, 2, 3])
        if path and s == opp(path[-1]):
            continue
        path += [s]
    path = [0, 0] + path + [0, 0]
    gap = rng.choice([1, 1, 2])
    dx = sum(VEC[s][0] for s in path); dy = sum(VEC[s][1] for s in path)
    far = 3 + rng.randint(0, 3)
    H = max(3, gap + 2)
    ys = [sum(VEC[s][1] for s in path[:i]) for i in range(len(path) + 1)]
    top = max(ys) + far
    w = list(path)                                              # level 0, from (0,0) to (dx,dy)
    w += [0] * 2 + [2] * (top - dy) + [4] * H                   # out, up
    w += [1] * (dx + 5) + [3] * top + [5] * (H - gap) + [0] * 3  # back over to the start, down to level `gap`
    w += path                                                   # level gap
    bot = -min(ys) + far
    w += [0] * 4 + [3] * (bot + dy) + [1] * (dx + 10)           # out and back round the other side
    w += [2] * bot + [5] * gap + [0] * 6
    return w

def mutate(w, rng, box, maxlen):
    n = len(w)
    r = rng.random()
    i = rng.randrange(n)
    w = w[i:] + w[:i]
    if r < 0.35:                                       # exchange two letters
        k = rng.randint(1, 3)
        w2 = w[:]
        if k + 1 > n: return None
        w2[0], w2[k] = w2[k], w2[0]
    elif r < 0.8 and n + 2 <= maxlen:                  # push a stretch sideways
        k = rng.randint(1, 4)
        b = rng.randrange(6)
        w2 = [b] + w[:k] + [opp(b)] + w[k:]
    else:                                              # remove a pair of opposite letters
        cand = [k for k in range(1, min(8, n)) if w[k] == opp(w[0])]
        if not cand: return None
        k = rng.choice(cand)
        w2 = w[1:k] + w[k + 1:]
    if not valid(w2):
        return None
    v, _ = vertices(w2)
    for ax in range(3):
        if max(p[ax] for p in v) - min(p[ax] for p in v) > box[ax]:
            return None
    return w2

def random_polys(count, seed, kind):
    rng = random.Random(seed)
    out = []
    while len(out) < count:
        if kind == 'cable':
            w = cable(rng)
            if not valid(w):
                continue
            box = (60, 60, rng.choice([4, 6]))
            steps, maxlen = rng.randint(0, 600), len(w) + 60
        else:
            w = scaled_box(rng)
            box = rng.choice([(4, 4, 4), (5, 5, 5), (6, 6, 3), (3, 3, 8), (8, 8, 2), (10, 4, 4)])
            v, _ = vertices(w)
            box = tuple(max(box[a], max(p[a] for p in v) - min(p[a] for p in v)) for a in range(3))
            steps, maxlen = rng.randint(200, 6000), rng.choice([40, 80, 140, 220])
        for _ in range(steps):
            w2 = mutate(w, rng, box, maxlen)
            if w2:
                w = w2
        out.append(('%s%d' % (kind, len(out)), w))
    return out

if __name__ == '__main__':
    if sys.argv[1] == 'stored':
        polys = stored()
    else:
        polys = random_polys(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4] if len(sys.argv) > 4 else 'dense')
    modes = os.environ.get('MODES', 'phase,common').split(',')
    test(polys, modes)
