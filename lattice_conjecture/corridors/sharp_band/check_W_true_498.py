import sys
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

D = dict(e=(0,1), w=(0,-1), n=(1,1), s=(1,-1), u=(2,1), d=(2,-1))
INV = {'e':'w','w':'e','n':'s','s':'n','u':'d','d':'u'}

def sticks_with_jogs(w, ax, sgnU=None):
    """
    Exact sharp-front stick sequence on view ax, INCLUDING the zero-length perpendicular
    jog stick at every 180-degree reversal!
    In SharpFront.lean / arc_index_bound.tex:
    - Each chain of horizontal edges without reversal/turn becomes sticks:
      actually each horizontal maximal run between vertical runs/corners is a stick S_j.
    - If S_j and S_{j+1} have the SAME type t and OPPOSITE direction s != s':
      there is a vertical stick at their shared (x_rev, y_rev) from z_j to z_{j+1} (z_j != z_{j+1}),
      and we insert a perpendicular jog stick J of type (1 - t) at point (x_rev, y_rev)
      and z_jog = 0.5 * (z_j + z_{j+1})!
      Because the vertical stick occupies (x_rev, y_rev) for all integer levels in [min(z), max(z)],
      any parallel stick of type t passing through (x_rev, y_rev) has z < min(z_j, z_{j+1})
      or z > max(z_j, z_{j+1}), so ordering against z_jog = 0.5*(z_j + z_{j+1}) is 100% IDENTICAL
      to ordering against the entire open interval (min(z), max(z))!
      And the two turns are tau_1 = 0.5 * u_sign and tau_2 = 0.5 * u_sign (where u_sign in {+1, -1})!
    """
    st = [D[c] for c in w]; n = len(st)
    h, k = [(1,2),(2,0),(0,1)][ax]
    r = next((i for i in range(n) if st[i][0] != st[i-1][0]), None)
    if r is None: return None, None
    st = st[r:] + st[:r]
    p = [0,0,0]; raw = []; brk = True
    for i, (a, s) in enumerate(st):
        q = p[:]; q[a] += s
        if a != ax:
            t = 0 if a == h else 1
            if raw and not brk and raw[-1]['t'] == t:
                assert raw[-1]['s'] == s, "180 spur without vertical edge!"
                raw[-1]['q'] = q
            else:
                raw.append(dict(t=t, s=s, p=p[:], q=q[:], z=float(p[ax]), is_jog=False))
            brk = False
        else:
            brk = True
        p = q
    m0 = len(raw)
    if m0 < 2: return None, None
    for o in raw:
        c = h if o['t'] == 0 else k; e = k if o['t'] == 0 else h
        o['lo'], o['hi'] = sorted((o['p'][c], o['q'][c])); o['line'] = o['p'][e]

    # Insert jog sticks at reversals!
    S = []; tau = []; rev_indices = []
    for j in range(m0):
        a = raw[j]; b = raw[(j+1)%m0]
        S.append(a)
        if a['t'] == b['t']:
            if a['s'] == b['s']:
                tau.append(0.0)
            else:
                rev_indices.append(j)
                usg = 1.0 if (sgnU is None or sgnU.get(j, 1) > 0) else -1.0
                # Reversal occurs at endpoint a['q'] == b['p'] in (h, k) projection!
                assert a['q'][h] == b['p'][h] and a['q'][k] == b['p'][k], f"rev mismatch {a} {b}"
                jt = 1 - a['t']
                jc = h if jt == 0 else k; je = k if jt == 0 else h
                jog = dict(
                    t=jt, s=1, p=a['q'][:], q=a['q'][:],
                    z=0.5*(a['z'] + b['z']),
                    lo=a['q'][jc], hi=a['q'][jc], line=a['q'][je],
                    is_jog=True, parent_rev=j
                )
                tau.append(0.5 * usg)
                S.append(jog)
                tau.append(0.5 * usg)
        else:
            tau.append(0.5 * (a['s']*b['s'] if a['t'] == 0 else -a['s']*b['s']))
    return S, tau, rev_indices

def solve_S(S, tau):
    m = len(S)
    cons = set()
    for i in range(m):
        a = S[i]
        if a['t'] != 0: continue
        for j in range(m):
            b = S[j]
            if b['t'] != 1 or a['z'] == b['z']: continue
            # Exclude consecutive sticks in S (stick-to-adjacent-stick or stick-to-its-own-jog)!
            dj = (i - j) % m
            if dj in (1, m - 1): continue
            if a['lo'] <= b['line'] <= a['hi'] and b['lo'] <= a['line'] <= b['hi']:
                cons.add((i, j) if a['z'] < b['z'] else (j, i))
    off = [0.5 * o['t'] for o in S]
    tot = 0.0
    for sg in (1, -1):
        R, C, V, B = [], [], [], []; r = 0
        def add(cs, bv):
            nonlocal r
            for ci, vi in cs: R.append(r); C.append(ci); V.append(vi)
            B.append(bv); r += 1
        for j in range(m):
            kn = (j + 1) % m
            c0 = off[kn] - off[j] - sg * tau[j]
            add([(kn, 1.0), (j, -1.0), (m + j, -1.0)], -c0)
            add([(kn, -1.0), (j, 1.0), (m + j, -1.0)], c0)
        for (i, j) in cons:
            add([(i, 1.0), (j, -1.0)], off[j] - off[i] - 0.5)
        A = coo_matrix((V, (R, C)), shape=(r, 2 * m))
        res = linprog([0.0]*m + [0.5]*m, A_ub=A.tocsr(), b_ub=B,
                      bounds=[(None,None)]*m + [(0.0,None)]*m, method='highs-ds')
        assert res.status == 0
        tot += res.fun
    return tot

def W_true(w, ax):
    res0 = sticks_with_jogs(w, ax)
    if res0[0] is None: return None
    S, tau, U = res0
    sg = {j: 1 for j in U}
    best = solve_S(S, tau)
    imp = True
    while imp and U:
        imp = False
        for j in U:
            sg[j] *= -1
            S2, tau2, _ = sticks_with_jogs(w, ax, sg)
            c = solve_S(S2, tau2)
            if c < best - 1e-9:
                best = c; imp = True
            else:
                sg[j] *= -1
    return best

sys.path.insert(0, r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture\experiments\lattice_heights")
import W as Wmod

def load_polys(path):
    out = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith('#'): continue
            parts = line.split()
            # find word composed of ewnsud
            w = next((p for p in parts if len(p) >= 12 and set(p) <= set('ewnsud')), None)
            if w:
                out.append((parts[0], w))
    return out

if __name__ == '__main__':
  for label, pth in [
    ("polygons.txt", r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\arc_index\polygons.txt"),
    ("min_L_plus_C.txt", r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture\data\min_L_plus_C.txt"),
]:
    polys = load_polys(pth)
    max_sum_exc = -1e9; max_min_exc = -1e9; n_jog_diff = 0
    tight_sum = []; tight_min = []
    for name, w in polys:
        L = len(w)
        wt = [W_true(w, a) for a in range(3)]
        wo = [Wmod.W(w, a) for a in range(3)]
        if any(abs(wt[a] - wo[a]) > 1e-7 for a in range(3)):
            n_jog_diff += 1
        se = sum(wt) - (0.75 * L - 3.0)
        me = min(wt) - (0.25 * L - 1.0)
        if se > max_sum_exc: max_sum_exc = se
        if me > max_min_exc: max_min_exc = me
        if se >= -1.0 - 1e-7: tight_sum.append((name, L, [round(x,2) for x in wt], round(se,3)))
        if me >= -0.5 - 1e-7: tight_min.append((name, L, [round(x,2) for x in wt], round(me,3)))
    print(f"=== {label} ({len(polys)} knots) ===")
    print(f"  jog_diff count (W_true != W_old): {n_jog_diff}")
    print(f"  max (sum W_true - (3L/4 - 3)) = {max_sum_exc:.4f}")
    print(f"  max (min W_true - (L/4 - 1))  = {max_min_exc:.4f}")
    print(f"  near-tight sum (>= -1): {tight_sum[:10]}")
    print(f"  near-tight min (>= -0.5): {tight_min[:10]}")
