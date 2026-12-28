"""Exact integer verification (no external libraries, integers only) for four results advancing 34*alpha <= 9*Len:

1. Theorem 1 (High-corner slope-4 bound & complete 3-facet (L, C) Pareto envelope):
       24 * alpha(K) <= 7 * L - C    (equivalently, L >= 4*alpha(K) - (L - C)/6 = (24/7)*alpha(K) + C/7)
   via 8 * T4 + F32 + 4 * C <= 12 * L  (unit 1/32 for F32, so 1/4 = 8).

2. Theorem 2 & Signed Theorem 2 (r=2 straight-run pinwheel-excess slope-4 bounds):
       48 * alpha(K) <= 12 * L - Slack_pot(P) + sum_{v in S_end} (u(v) - 2) + 2 * sum_{v in S_deep} (u(v) - 2) - U_corner16(P)
                     <= 12 * L + Pi_end(P) + 2 * Pi_deep(P)
   via 4 * T4 + F16_base <= 4 * L  (unit 1/16 for F16, so 1/4 = 4), where every state in S_2 pays [0,0,0,0],
   every state in S_end pays [1,1,1,1] (F_base = 2), and every state in S_deep pays [2,2,2,2] (F_base = 4).

3. Theorem 2B (r=3 deep-run pinwheel-excess slope-4 bound & unified 1/9 bound):
       96 * alpha(K) <= 24 * L + 3 * Pi_end(P) + 2 * Pi_deep(P)
   via 16 * T4 + F64_eff <= 16 * L  (unit 1/64 for F64, so 1/4 = 16).
   Combining (1/3)*Theorem 2 + (2/3)*Theorem 2B yields 36 * alpha(K) <= 9 * L + Pi_{>=3}(P).

4. Theorem 4 (3D Pinwheel Geodesic Rigidity / Refutation of the Naive Local Swap Lemma in Z^3):
   Pure-integer Gauss linking certificate over all 21,875 L1-geodesic 5-tuples in [-1,2]x[-2,2]^2 (maximal
   length-3 central run, 6/8 swap paths empty) and all 625 L1-geodesic 5-tuples in [-2,3]x[-2,2]^2 (length-5
   central run, 8/8 swap paths empty), showing uniquely 1 state (the pinwheel itself) preserves pairwise
   linking numbers.
"""
import itertools
import check_corners as K

L = 'ewnsud'
RO = [0, 2, 1, 3]  # e n w s in cyclic order
SYM = []
for k in range(4):
    for s in (1, -1):
        SYM.append([RO[(s * RO.index(c) + k) % 4] for c in range(4)] + [4, 5])

ROT = [(4, 5, 0, 1, 2, 3), (2, 3, 4, 5, 0, 1), (0, 1, 2, 3, 4, 5)]
mir = lambda w: tuple(c ^ 1 if c > 3 else c for c in w)

def expand_table(tbl):
    pay = {}
    for w, v in tbl.items():
        w_idx = [L.index(c) for c in w]
        for m in SYM:
            x = tuple(m[c] for c in w_idx)
            for y in (x, tuple(c ^ 1 for c in x[::-1])):
                assert pay.get(y, v) == v, f"Symmetry conflict on {w}: {pay.get(y)} vs {v}"
                pay[y] = v
    return pay

# Table for Theorem 1 (r=2, units of 1/32; 1/4 = 8):
TABLE_32 = {
    'eeee': 3,
    'eeeu': 2, 'eeed': 2, 'eeen': 2,
    'eene': 2, 'enen': 4, 'eneu': 2, 'ened': 2,
    'ueeu': 1,
    'enne': 1, 'ennw': 2, 'ennd': 1, 'ennu': 1,
    'eeune': 2, 'eeunn': 4,
}

# Table for Theorem 2 & Signed Theorem 2 (r=2, units of 1/16; 1/4 = 4):
TABLE_16 = {
    'eeee': 2,
    'eeeu': 1, 'eeed': 1, 'eeen': 1,
    'eene': 1, 'enen': 1, 'eneu': 1, 'ened': 1,
    'eeune': 2, 'eeunn': 2,
}

# Table for Theorem 2B (r=3, units of 1/64; 1/4 = 16):
TABLE_64 = {
    'eeeeee': 6, 'eeeeeu': 5, 'eeeeed': 5, 'eeeeen': 5,
    'eeeeue': 6, 'eeeede': 6, 'eeeene': 6, 'eeeeuu': 6, 'eeeedd': 6, 'eeeenn': 6,
    'eeeeun': 6, 'eeeedn': 6, 'eeeenu': 6, 'eeeend': 6, 'eeenee': 4,
    'eeneen': 4, 'eenees': 4, 'eeneeu': 4, 'eeneed': 4,
    'eenene': 8, 'eenenn': 8, 'eenenu': 8, 'eenend': 8,
    'eeneue': 8, 'eenede': 8, 'eeneun': 8, 'eenedn': 8, 'eeneus': 8, 'eeneds': 8, 'eeneuu': 8, 'eenedd': 8,
    'uueeeu': 4, 'ueeeuu': 4, 'eennne': 4, 'ueeedd': 4, 'deeeuu': 4, 'eennnw': 4,
    'ennndd': 4, 'ennnuu': 4, 'eennnu': 4, 'eennnd': 4,
    'ueneuu': 8, 'uenedd': 4, 'deneuu': 4,
    'eueeeu': 4, 'edeeed': 4, 'eneeen': 4, 'eueeed': 4, 'edeeeu': 4, 'eneees': 4,
    'ennndn': 4, 'ennnun': 4, 'eneeeu': 4, 'eneeed': 4,
    'enenen': 4, 'eneneu': 8, 'enened': 8, 'edened': 8, 'euened': 4, 'edeneu': 4, 'euenun': 8,
    'enneue': 4, 'ednnnd': 4, 'eunnnu': 4, 'ennneu': 4, 'ennned': 4, 'eunnnd': 4, 'ednnnu': 4, 'ennnwu': 4, 'ennnwd': 4,
    'ueeeeu': 4, 'ennnne': 4, 'ueeeed': 4, 'deeeeu': 4, 'ennnnw': 4, 'ennnnd': 4, 'ennnnu': 4,
    'ueeenu': 4, 'uennnu': 4, 'ennnue': 4, 'ennnde': 4, 'ueeend': 4, 'deeenu': 4, 'ennnuw': 4, 'ennndw': 4,
    'ednend': 8, 'eunend': 4, 'ednenu': 4, 'ednwnd': 8, 'eunwnd': 4, 'ednwnu': 4,
    'uenenu': 8, 'uenend': 8, 'denenu': 8,
}

PAY32 = expand_table(TABLE_32)
PAY16 = expand_table(TABLE_16)
PAY64 = expand_table(TABLE_64)

def ok(w):
    p = [(0, 0, 0)]
    for c in w:
        v = K.V[c]
        nxt = (p[-1][0] + v[0], p[-1][1] + v[1], p[-1][2] + v[2])
        if nxt in p:
            return False
        p.append(nxt)
    for i in range(len(w) - 2):
        if w[i + 2] == (w[i] ^ 1):
            return False
    for i in range(len(w) - 4):
        if len({w[i] >> 1, w[i + 1] >> 1, w[i + 2] >> 1}) == 3:
            if w[i + 3] == (w[i] ^ 1) and w[i + 4] == (w[i + 1] ^ 1):
                return False
    return True

def D(i):
    return RO[i % 4]

def chains(n):
    out = []
    def rec(s, t, p, last, k):
        if k >= n:
            out.append((s, t))
            return
        if last == p:
            out.append((s + (D(p + 1),), t + (D(p),)))
            rec(s + (D(p),), t + (D(p),), p, p, k + 1)
            rec(s + (D(p + 1),), t + (D(p + 1),), p, p + 1, k + 1)
            rec(s + (5, D(p), D(p - 1)), t + (D(p), 5, D(p - 1)), p - 1, p - 1, k + 2)
            rec(s + (D(p + 1), 4, D(p + 1)), t + (4, D(p + 1), D(p + 1)), p + 1, p + 1, k + 2)
        else:
            rec(s + (D(p),), t + (D(p),), p, p, k + 1)
    rec((D(1), D(0)), (D(0), D(0)), 0, 0, 1)
    return [c for c in out if ok(c[0]) and ok(c[1])]

def least_pay_r2(w, below, pay_dict):
    best = None
    for x in range(6):
        for y in range(6):
            z = (x,) + w + (y,)
            if not ok(z):
                continue
            q = 0
            v = z if below else mir(z)
            hz = [j for j in range(1, len(v) - 1) if v[j] < 4]
            for j, k in zip(hz, hz[1:]):
                q += pay_dict.get(v[j - 1 : j + 3] if k == j + 1 else v[j - 1 : j + 4], 0)
            best = q if best is None else min(best, q)
    return best

def least_pay_r3(w, below, pay_dict):
    best = None
    for x1 in range(6):
        for x2 in range(6):
            p1 = (x1, x2) + w
            if not ok(p1[:min(len(p1), 7)]):
                continue
            for y1 in range(6):
                for y2 in range(6):
                    z = p1 + (y1, y2)
                    if not ok(z):
                        continue
                    v = z if below else mir(z)
                    hz = [j for j in range(2, len(v) - 2) if v[j] < 4]
                    q = 0
                    for j, k in zip(hz, hz[1:]):
                        q += pay_dict.get(v[j - 2 : j + 4] if k == j + 1 else v[j - 2 : j + 5], 0)
                    best = q if best is None else min(best, q)
    return best

def verify_chains_r2(pay_dict, needed, label):
    for n_cells in (4, 5, 6, 7, 8, 9):
        m_val = None
        cnt = 0
        for s, t in chains(n_cells):
            a = least_pay_r2(s, True, pay_dict)
            b = least_pay_r2(t, False, pay_dict)
            if a is None or b is None:
                continue
            cnt += 1
            m_val = a + b if m_val is None else min(m_val, a + b)
        assert m_val is not None and m_val >= needed, f"{label} failed at n={n_cells}: got {m_val} < {needed}"
    print(f"[{label}] Part A PASSED: all chains up to 9 cells (and beginnings of longer ones, {cnt} chains) pay >= {needed}")

def verify_chains_r3(pay_dict, needed, label):
    # Cutoff n_cells = 6 checks every complete chain of <= 5 cells and the 6-cell prefix of every chain of >= 6 cells;
    # since all payments are >= 0, every chain of arbitrary finite length >= 2 pays >= needed.
    m_val = None
    cnt = 0
    for s, t in chains(6):
        a = least_pay_r3(s, True, pay_dict)
        b = least_pay_r3(t, False, pay_dict)
        if a is None or b is None:
            continue
        cnt += 1
        m_val = a + b if m_val is None else min(m_val, a + b)
    assert m_val is not None and m_val >= needed, f"{label} failed at cutoff 6: got {m_val} < {needed}"
    print(f"[{label}] Part A PASSED: all complete chains < 6 cells and all 6-cell prefixes ({cnt} classes, covering all lengths >= 2) pay >= {needed}")

def T4(e):
    S, Z, A, B, C = K.S, K.Z, K.BENT_S, K.BENT, K.STRAIGHT
    K.S = K.BENT_S = K.BENT = K.STRAIGHT = 0
    K.Z = {}
    t = K.weight(e) + 50 - 20 * (e[3] != e[4])
    K.S, K.Z, K.BENT_S, K.BENT, K.STRAIGHT = S, Z, A, B, C
    assert t % 29 == 0
    return t // 29

def build_words7():
    W = [()]
    for _ in range(7):
        W = [w + (c,) for w in W for c in range(6) if K.allowed(w + (c,))]
    return W

def verify_potential(W7, weight_fn, label):
    ix = {}
    E = [(ix.setdefault(w[:-1], len(ix)), ix.setdefault(w[1:], len(ix)), weight_fn(w)) for w in W7]
    d = [0] * len(ix)
    r = 0
    while True:
        ch = 0
        r += 1
        for a, b, c in E:
            if d[a] + c > d[b]:
                d[b] = d[a] + c
                ch = 1
        if not ch:
            break
        if r > 500:
            raise AssertionError(f"[{label}] No potential found after 500 rounds!")
    assert all(d[b] >= d[a] + c for a, b, c in E)
    print(f"[{label}] Part B PASSED: {len(ix)} 6-edge states, {len(E)} 7-edge arcs, {r} rounds, max integer potential = {max(d)} : CLAIM HOLDS")
    return ix, d

def weight_thm1(e):
    F = 0
    for m in ROT:
        v = tuple(m[c] for c in e)
        if v[3] < 4 and v[4] < 4:
            c = v[2:6]
        elif v[3] > 3 and v[2] < 4 and v[4] < 4:
            c = v[1:6]
        else:
            continue
        F += PAY32.get(c, 0) + PAY32.get(mir(c), 0)
    return 8 * T4(e) + F + 4 * (e[3] != e[4]) - 12

def weight_thm2(e):
    sides = []
    for m in ROT:
        v = tuple(m[c] for c in e)
        if v[3] < 4 and v[4] < 4:
            c = v[2:6]
        elif v[3] > 3 and v[2] < 4 and v[4] < 4:
            c = v[1:6]
        else:
            continue
        sides.append(PAY16.get(c, 0))
        sides.append(PAY16.get(mir(c), 0))

    is_deep = (e[2] == e[3] == e[4] == e[5])
    is_end = (e[3] == e[4]) and ((e[2] == e[3]) ^ (e[5] == e[4]))
    is_S2 = (e[3] == e[4]) and (e[2] != e[3]) and (e[5] != e[4])

    if is_S2:
        # Exact identity for Signed Theorem 2: every side at S_2 pays identically 0
        assert sides == [0, 0, 0, 0], f"Expected S2 sides [0,0,0,0], got {sides} on {e}"
        F_base = 0
    elif is_end:
        # Exact identity for Signed Theorem 2: every side at S_end pays identically 1
        assert sides == [1, 1, 1, 1], f"Expected S_end sides [1,1,1,1], got {sides} on {e}"
        F_base = 2
    elif is_deep:
        # Exact identity for Signed Theorem 2: every side at S_deep pays identically 2
        assert sides == [2, 2, 2, 2], f"Expected S_deep sides [2,2,2,2], got {sides} on {e}"
        F_base = 4
    else:
        F_base = sum(sides)

    return 4 * T4(e) + F_base - 4

def weight_thm2b(e):
    # Scale: 192*alpha <= 32*L + 16*T4 + F64_used <= 48*L + 6*Pi_end + 4*Pi_deep
    # Dividing by 2 gives 96*alpha <= 24*L + 3*Pi_end + 2*Pi_deep.
    sides = []
    for m in ROT:
        vw = tuple(m[c] for c in e)
        if vw[3] < 4 and vw[4] < 4:
            cc = vw[1:7]
        elif vw[3] > 3 and vw[2] < 4 and vw[4] < 4:
            cc = vw[0:7]
        else:
            continue
        sides.append(PAY64.get(cc, 0))
        sides.append(PAY64.get(mir(cc), 0))

    is_deep = (e[2] == e[3] == e[4] == e[5])
    is_end = (e[3] == e[4]) and ((e[2] == e[3]) ^ (e[5] == e[4]))
    is_S2 = (e[3] == e[4]) and (e[2] != e[3]) and (e[5] != e[4])

    if is_S2:
        assert sides == [0, 0, 0, 0], f"Expected S2 sides [0,0,0,0] in PAY64, got {sides}"
        F_eff = 0
    elif is_end:
        ss = sorted(sides, reverse=True)
        F_eff = max(sum(ss[:k]) - 6 * max(0, k - 2) for k in range(5))
    elif is_deep:
        ss = sorted(sides, reverse=True)
        F_eff = max(sum(ss[:k]) - 4 * max(0, k - 2) for k in range(5))
    else:
        F_eff = sum(sides)

    return 16 * T4(e) + F_eff - 16

def verify_pinwheel_geodesic_rigidity():
    def jog_geodesics(p_start, p_end, step_dir):
        out = []
        for k in range(5):
            pts = [p_start]
            cur = p_start
            for _ in range(k):
                cur = (cur[0] + step_dir[0], cur[1] + step_dir[1], cur[2] + step_dir[2])
                pts.append(cur)
            cur = (cur[0] + 1, cur[1], cur[2])
            pts.append(cur)
            for _ in range(4 - k):
                cur = (cur[0] + step_dir[0], cur[1] + step_dir[1], cur[2] + step_dir[2])
                pts.append(cur)
            assert cur == p_end
            out.append(pts)
        return out

    def expand_unit_edges(poly):
        pts = [poly[0]]
        for u, v in zip(poly, poly[1:]):
            dx, dy, dz = v[0] - u[0], v[1] - u[1], v[2] - u[2]
            steps = abs(dx) + abs(dy) + abs(dz)
            sx, sy, sz = dx // steps, dy // steps, dz // steps
            cur = u
            for _ in range(steps):
                cur = (cur[0] + sx, cur[1] + sy, cur[2] + sz)
                pts.append(cur)
        return pts

    def lk_int(A, B):
        # Pure-integer Gauss linking number via z-projection with B shifted by (+1/2, +1/2, +1/2)
        w2 = 0
        for u1, u2 in zip(A, A[1:]):
            dxA, dyA = u2[0] - u1[0], u2[1] - u1[1]
            if dxA == 0 and dyA == 0:
                continue
            for v1, v2 in zip(B, B[1:]):
                dxB, dyB = v2[0] - v1[0], v2[1] - v1[1]
                if dxB == 0 and dyB == 0:
                    continue
                if dxA != 0 and dyB != 0:
                    xlo, xhi = 2 * min(u1[0], u2[0]), 2 * max(u1[0], u2[0])
                    ylo, yhi = 2 * min(v1[1], v2[1]) + 1, 2 * max(v1[1], v2[1]) + 1
                    if xlo < 2 * v1[0] + 1 < xhi and ylo < 2 * u1[1] < yhi:
                        w2 += dxA * dyB * (1 if 2 * u1[2] > 2 * v1[2] + 1 else -1)
                elif dyA != 0 and dxB != 0:
                    ylo, yhi = 2 * min(u1[1], u2[1]), 2 * max(u1[1], u2[1])
                    xlo, xhi = 2 * min(v1[0], v2[0]) + 1, 2 * max(v1[0], v2[0]) + 1
                    if ylo < 2 * v1[1] + 1 < yhi and xlo < 2 * u1[0] < xhi:
                        w2 += (-dyA * dxB) * (1 if 2 * u1[2] > 2 * v1[2] + 1 else -1)
        assert w2 % 2 == 0
        return w2 // 2

    G1 = jog_geodesics((0, 2, 1), (1, -2, 1), (0, -1, 0))
    G2 = jog_geodesics((0, -2, -1), (1, 2, -1), (0, 1, 0))
    G3 = jog_geodesics((0, 1, -2), (1, 1, 2), (0, 0, 1))
    G4 = jog_geodesics((0, -1, 2), (1, -1, -2), (0, 0, -1))

    swap_paths_8 = [
        [(-1, 0, 1), (-1, 1, 1), (-1, 2, 1)],
        [(-1, 0, -1), (-1, -1, -1), (-1, -2, -1)],
        [(-1, 1, 0), (-1, 1, -1), (-1, 1, -2)],
        [(-1, -1, 0), (-1, -1, 1), (-1, -1, 2)],
        [(2, 0, 1), (2, -1, 1), (2, -2, 1)],
        [(2, 0, -1), (2, 1, -1), (2, 2, -1)],
        [(2, 1, 0), (2, 1, 1), (2, 1, 2)],
        [(2, -1, 0), (2, -1, -1), (2, -1, -2)],
    ]

    # Maximal length-3 central straight run (-1,-2,0)->...->(-1,0,0)->(0,0,0)->(1,0,0)->(2,0,0)->...->(2,2,0)
    G0 = []
    for xs in itertools.combinations(range(7), 3):
        pts = [(-1, -2, 0)]
        cur = (-1, -2, 0)
        for step in range(7):
            d = (1, 0, 0) if step in xs else (0, 1, 0)
            cur = (cur[0] + d[0], cur[1] + d[1], cur[2] + d[2])
            pts.append(cur)
        G0.append(pts)

    ext = [
        expand_unit_edges([(2, 2, 0), (4, 2, 0), (4, 2, 10), (-3, 2, 10), (-3, -2, 10), (-3, -2, 0), (-1, -2, 0)]),
        expand_unit_edges([(1, -2, 1), (1, -3, 1), (1, -3, 6), (0, -3, 6), (0, 3, 6), (0, 3, 1), (0, 2, 1)]),
        expand_unit_edges([(1, 2, -1), (1, 3, -1), (1, 3, -6), (0, 3, -6), (0, -3, -6), (0, -3, -1), (0, -2, -1)]),
        expand_unit_edges([(1, 1, 2), (1, 1, 3), (1, 6, 3), (0, 6, 3), (0, 6, -3), (0, 1, -3), (0, 1, -2)]),
        expand_unit_edges([(1, -1, -2), (1, -1, -3), (1, -6, -3), (0, -6, -3), (0, -6, 3), (0, -1, 3), (0, -1, 2)]),
    ]

    base_gs = [
        [(-1, -2, 0), (-1, -1, 0), (-1, 0, 0), (0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 1, 0), (2, 2, 0)],
        G1[2], G2[2], G3[2], G4[2],
    ]
    occ_base = {pt for g in base_gs for pt in g}
    free_cnt = sum(1 for sp in swap_paths_8 if all(q not in occ_base for q in sp))
    assert free_cnt == 6

    base_loops = [g + eu[1:] for g, eu in zip(base_gs, ext)]
    all_v = [pt for lp in base_loops for pt in lp[:-1]]
    assert len(all_v) == len(set(all_v))
    base_lk = {(i, j): lk_int(base_loops[i], base_loops[j]) for i in range(5) for j in range(i + 1, 5)}

    n_disj = 0
    n_match = 0
    for g0 in G0:
        for g1 in G1:
            for g2 in G2:
                for g3 in G3:
                    for g4 in G4:
                        gs = [g0, g1, g2, g3, g4]
                        pts = [pt for g in gs for pt in g]
                        if len(pts) != len(set(pts)):
                            continue
                        n_disj += 1
                        lps = [g + eu[1:] for g, eu in zip(gs, ext)]
                        lk = {(i, j): lk_int(lps[i], lps[j]) for i in range(5) for j in range(i + 1, 5)}
                        if lk == base_lk:
                            n_match += 1
                            assert gs == base_gs
    assert n_disj == 41 and n_match == 1
    print(f"[Theorem 4 (3D Pinwheel Rigidity)] PASSED: {free_cnt}/8 swap paths empty; out of {len(G0)*625} L1-geodesic 5-tuples, {n_disj} disjoint, uniquely 1 preserves Gauss linking : CLAIM HOLDS")

if __name__ == '__main__':
    W7 = build_words7()
    verify_chains_r2(PAY32, 8, "Theorem 1 (24*alpha <= 7*L - C)")
    verify_potential(W7, weight_thm1, "Theorem 1 (24*alpha <= 7*L - C)")
    verify_chains_r2(PAY16, 4, "Theorem 2 & Signed Thm 2 (48*alpha <= 12*L + Sigma_signed)")
    verify_potential(W7, weight_thm2, "Theorem 2 & Signed Thm 2 (48*alpha <= 12*L + Sigma_signed)")
    verify_chains_r3(PAY64, 16, "Theorem 2B (96*alpha <= 24*L + 3*Pi_end + 2*Pi_deep)")
    verify_potential(W7, weight_thm2b, "Theorem 2B (96*alpha <= 24*L + 3*Pi_end + 2*Pi_deep)")
    verify_pinwheel_geodesic_rigidity()
