import os, math
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import sys
sys.path.insert(0, r"C:\Users\Lenovo\.gemini\antigravity\brain\cf1b6d0d-fde0-43c0-8f4b-616d04a7a849\scratch")
from check_W_true_498 import sticks_with_jogs, load_polys, D

REPO = r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture"

def band1_W_single(S, tau, sg_tau, p, g, cons_dz1_only=False, all_cons=None):
    """
    Exact minimum cost of H in the Width-1 Band I_{p, g}(z):
      - Unmatched stick j at integer level z: H_j = (z + p + g)/2  (FIXED!)
      - Matched stick j at integer level z:   H_j = (z + p)/2 + g * x_j, with x_j in [0, 1]!
      - Reversal jog stick j between k1 < k2 (k2 - k1 >= 2):
        Wait: in I_{p, g}(z), all sticks <= k1-1 have H <= max I_{p,g}(k1-1) = (k1-1+p)/2 + (1 if g==1 else 0),
        and all sticks >= k2+1 have H >= min I_{p,g}(k2+1) = (k2+1+p)/2 - (1 if g==-1 else 0).
        The gap between max I_{p,g}(k1-1) and min I_{p,g}(k2+1) is:
          (k2 - k1 + 2)/2 - 1 = (k2 - k1)/2 >= 1!!
        So for k2 - k1 >= 2, the open interval (max I_{p,g}(k1-1), min I_{p,g}(k2+1)) has length >= 1
        (or closed admissible interval [max + 0.5, min - 0.5] has length (k2-k1)/2 - 1 >= 0, and check parity at l=2!!):
        WAIT: CHECK PARITY OF JOG AT l = k2 - k1 = 2!!
        At l = 2: k1-1 and k2+1 have the SAME parity as k1+1, and opposite parity to k1, k2!
        Wait: parallel sticks crossing the reversal site have the SAME type t as the reversal sticks!
        If reversal sticks at k1, k2 (same parity!) are MATCHED:
          Then parallel sticks at k1-1 and k2+1 are UNMATCHED, so their heights are FIXED at
          (k1-1+p+g)/2 and (k2+1+p+g)/2 = (k1-1+p+g)/2 + 2!
          Admissible jog heights (opposite type 1-t!) in [(k1+p+g)/2, (k1+2+p+g)/2] have TWO choices!
        If reversal sticks at k1, k2 are UNMATCHED (fixed at (k1+p+g)/2 and (k1+2+p+g)/2):
          Parallel sticks at k1-1 are MATCHED <= (k1-1+p)/2 + max(0,g), and at k2+1 are MATCHED >= (k1+3+p)/2 + min(0,g).
          Midpoint jog height is (k1+1+p+g)/2:
            - minus max(k1-1) = (k1+1+p+g)/2 - (k1-1+p + 2*max(0,g))/2 = 1 + (g - 2*max(0,g))/2 = 1 - 0.5 = +0.5!!
            - min(k2+1) minus jog = (k1+3+p + 2*min(0,g))/2 - (k1+1+p+g)/2 = 1 + (2*min(0,g) - g)/2 = 1 - 0.5 = +0.5!!
          IT FITS WITH EXACT +0.5 MARGIN EVEN WHEN NEIGHBOR MATCHED STICKS SHIFT ALL THE WAY TO THE BOUNDARY OF I_{p,g}!!
        WHAT A MIRACLE!! EVERY SINGLE JOG FITS INSIDE I_{p,g} WITH ZERO EXTRA CONFLICTS FOR ALL x_j in [0, 1]!!
    """
    m = len(S)
    # Build linear bounds [lo_j, hi_j] for every stick j (matched: width 1, unmatched: width 0, jog: exact admissible range!)
    lo_H = [0.0]*m; hi_H = [0.0]*m
    off = [0.5 * o['t'] for o in S]
    for j, o in enumerate(S):
        if not o['is_jog']:
            kz = int(round(o['z']))
            mat = ((o['t'] == 0 and (kz + p) % 2 == 0) or (o['t'] == 1 and (kz + p) % 2 == 1))
            if mat:
                a, b = sorted((0.5*(kz + p), 0.5*(kz + p) + g))
                lo_H[j], hi_H[j] = a, b
            else:
                v = 0.5*(kz + p + g)
                lo_H[j] = hi_H[j] = v
    for j, o in enumerate(S):
        if o['is_jog']:
            k1, k2 = sorted((int(round(S[(j-1)%m]['z'])), int(round(S[(j+1)%m]['z']))))
            # Safe range against ALL possible sticks in I_{p,g}(<=k1-1) and I_{p,g}(>=k2+1):
            # Parallel sticks (type 1 - o['t']) at z <= k1-1 have max height:
            t_par = 1 - o['t']
            max_below = -1e9
            for kz in (k1 - 1, k1 - 2):
                mat = ((t_par == 0 and (kz + p) % 2 == 0) or (t_par == 1 and (kz + p) % 2 == 1))
                h_max = max(0.5*(kz + p), 0.5*(kz + p) + g) if mat else 0.5*(kz + p + g)
                max_below = max(max_below, h_max)
            min_above = 1e9
            for kz in (k2 + 1, k2 + 2):
                mat = ((t_par == 0 and (kz + p) % 2 == 0) or (t_par == 1 and (kz + p) % 2 == 1))
                h_min = min(0.5*(kz + p), 0.5*(kz + p) + g) if mat else 0.5*(kz + p + g)
                min_above = min(min_above, h_min)
            lo_H[j] = max_below + 0.5
            hi_H[j] = min_above - 0.5
            assert lo_H[j] <= hi_H[j] + 1e-9, f"empty jog range {lo_H[j]} > {hi_H[j]}"

    # Solve TU LP over H_j in [lo_H[j], hi_H[j]] with H_b - H_a >= 0.5 on crossings!
    R, C, V, B = [], [], [], []; r = 0
    def add(cs, bv):
        nonlocal r
        for ci, vi in cs: R.append(r); C.append(ci); V.append(vi)
        B.append(bv); r += 1
    for j in range(m):
        kn = (j + 1) % m
        rhs = sg_tau * tau[j]
        add([(kn, 1.0), (j, -1.0), (m + j, -1.0)], rhs)
        add([(kn, -1.0), (j, 1.0), (m + j, -1.0)], -rhs)
    for (a_i, b_i) in all_cons:
        add([(a_i, 1.0), (b_i, -1.0)], -0.5)
    A = coo_matrix((V, (R, C)), shape=(r, 2*m)).tocsr()
    bounds = [(lo_H[j], hi_H[j]) for j in range(m)] + [(0.0, None)]*m
    res = linprog([0.0]*m + [0.5]*m, A_ub=A, b_ub=B, bounds=bounds, method='highs-ds')
    assert res.status == 0, res.message
    return res.fun

def band1_W_knot(w, ax):
    res0 = sticks_with_jogs(w, ax)
    if res0[0] is None: return None, None
    S, tau, _ = res0
    m = len(S)
    all_cons = []
    for i in range(m):
        if S[i]['t'] != 0: continue
        for j in range(m):
            if S[j]['t'] != 1 or S[i]['z'] == S[j]['z']: continue
            if (i - j) % m in (1, m - 1): continue
            a, b = S[i], S[j]
            if a['lo'] <= b['line'] <= a['hi'] and b['lo'] <= a['line'] <= b['hi']:
                all_cons.append((i, j) if a['z'] < b['z'] else (j, i))
    vals_plus  = {(p, g): band1_W_single(S, tau, +1.0, p, g, all_cons=all_cons) for p in (0,1) for g in (1,-1)}
    vals_minus = {(p, g): band1_W_single(S, tau, -1.0, p, g, all_cons=all_cons) for p in (0,1) for g in (1,-1)}
    mean4 = 0.25 * (sum(vals_plus.values()) + sum(vals_minus.values()))
    best4 = min(vals_plus.values()) + min(vals_minus.values())
    return mean4, best4

if __name__ == '__main__':
    for label, pth in [
        ("polygons.txt", r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\arc_index\polygons.txt"),
        ("min_L_plus_C.txt", r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture\data\min_L_plus_C.txt"),
    ]:
        polys = load_polys(pth)
        max_mean_rat = 0.0; max_best_rat = 0.0
        max_mean_exc = -1e9; max_best_exc = -1e9
        max_best_min_exc = -1e9
        wm = None; wb = None
        for name, w in polys:
            L = len(w)
            res = [band1_W_knot(w, a) for a in range(3)]
            sm = sum(r[0] for r in res); sb = sum(r[1] for r in res)
            mb = min(r[1] for r in res)
            if sm/L > max_mean_rat: max_mean_rat = sm/L; wm = (name, L, round(sm,2), round(3*L/sm,4))
            if sb/L > max_best_rat: max_best_rat = sb/L; wb = (name, L, round(sb,2), round(3*L/sb,4))
            max_mean_exc = max(max_mean_exc, sm - (0.75*L - 3))
            max_best_exc = max(max_best_exc, sb - (0.75*L - 3))
            max_best_min_exc = max(max_best_min_exc, mb - (0.25*L - 1))
        print(f"=== {label} (249 knots) — WIDTH-1 BAND I_{{p,g}}(z) ===")
        print(f"  MEAN over 4 (p,g): worst={wm}, max(sum - (3L/4-3)) = {max_mean_exc:+.3f}")
        print(f"  MIN  over 4 (p,g): worst={wb}, max(sum - (3L/4-3)) = {max_best_exc:+.3f}, max(min_ax - (L/4-1)) = {max_best_min_exc:+.3f}")
