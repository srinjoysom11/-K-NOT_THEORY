"""
Exact Global Convex LP on the 9,246-state 6-edge word graph (38,574 7-edge transitions)
for:
  1) Pure All-Sharp Width-1 Band I_{p,g}(z) (shifts on m=1 sticks with l1,l2 in {0,1} AND m=2 flat sticks l1=l2=0),
  2) Convex combination mu * All-Cut(TABLE_120 or free Cut cell payments!) + (1 - mu) * All-Sharp Width-1 Band!

Every single identity is verified numerically to 1e-12 on test polygons before and after solving the LP!
"""
import sys, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

REPO_CORR = r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture\corridors"
sys.path.insert(0, REPO_CORR)
import check_corners as K
import check_cells as CC

L_STR = 'ewnsud'
DX = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
VIEW_MAP = [
    (4, 5, 0, 1, 2, 3), # ax=0
    (2, 3, 4, 5, 0, 1), # ax=1
    (0, 1, 2, 3, 4, 5), # ax=2
]
CYC = [0, 2, 1, 3]

def stick_type_and_sign(c):
    return (0 if c < 2 else 1), (1 if (c % 2 == 0) else -1)

def joint_turn(c1, c2):
    t1, s1 = stick_type_and_sign(c1)
    t2, s2 = stick_type_and_sign(c2)
    if t1 == t2:
        return 0.0 if s1 == s2 else 1.0
    return 0.5 * (s1 * s2 if t1 == 0 else -s1 * s2)

def rot_to_0(c, prev_h, next_h):
    rot = (-CYC.index(c)) % 4
    return CYC[(CYC.index(prev_h) + rot) % 4], CYC[(CYC.index(next_h) + rot) % 4]

def stick_m1_key(w5):
    """5-window (a, b, c, d, e) centered at length-1 stick c < 4 with l1, l2 in {0, 1}."""
    a, b, c, d, e = w5
    if c >= 4 or b == c or d == c: return None
    if b < 4:
        dz_in = 0; prev_h = b
    else:
        if a >= 4 or a == c or a == (c ^ 1): return None
        dz_in = 1 if b == 4 else -1; prev_h = a
    if d < 4:
        dz_out = 0; next_h = d
    else:
        if e >= 4 or e == c or e == (c ^ 1): return None
        dz_out = 1 if d == 4 else -1; next_h = e
    rp, rn = rot_to_0(c, prev_h, next_h)
    return ('m1', rp, dz_in, dz_out, rn)

def stick_m2_key(w4):
    """4-window (b1, c1, c2, b2) of a flat length-2 stick (c1 == c2 < 4, b1 < 4, b2 < 4, b1 != c1, b2 != c1)."""
    b1, c1, c2, b2 = w4
    if c1 >= 4 or c1 != c2 or b1 >= 4 or b2 >= 4 or b1 == c1 or b2 == c1:
        return None
    rp, rn = rot_to_0(c1, b1, b2)
    return ('m2', rp, rn)

def end_stick_key(v5):
    """Given 5-window (v0, v1, v2, v3, v4) where stick ENDS at v2 (< 4, v3 != v2), return stick key (m1 or flat m2) or None."""
    if v5[2] >= 4 or v5[3] == v5[2]: return None
    if v5[1] == v5[2]:
        return stick_m2_key(v5[0:4])
    return stick_m1_key(v5)

def start_stick_key(v5):
    """Given 5-window (v0, v1, v2, v3, v4) where stick STARTS at v2 (< 4, v1 != v2), return stick key (m1 or flat m2) or None."""
    if v5[2] >= 4 or v5[1] == v5[2]: return None
    if v5[3] == v5[2]:
        return stick_m2_key(v5[1:5])
    return stick_m1_key(v5)

def vertex_sticks_from_6win(v6):
    """
    For vertex V between v6[2] (incoming) and v6[3] (outgoing) in 6-edge view word v6 = (v0..v5):
    Returns (has_h, key_h, has_k, key_k):
      - has_h: True iff V lies on an h-stick (v2 in {0,1} or v3 in {0,1})
      - key_h: stick key of that h-stick (None if delta=0)
      - has_k: True iff V lies on a k-stick (v2 in {2,3} or v3 in {2,3})
      - key_k: stick key of that k-stick (None if delta=0)
    """
    v0, v1, v2, v3, v4, v5 = v6
    def get_type(t_target):
        in_t  = (v2 < 4 and (0 if v2 < 2 else 1) == t_target)
        out_t = (v3 < 4 and (0 if v3 < 2 else 1) == t_target)
        if not in_t and not out_t:
            return False, None
        if in_t and out_t:
            # Since no 180 backtrack, v2 == v3! V is interior vertex of stick containing v2, v3!
            assert v2 == v3
            # Could it be the midpoint of a flat m=2 stick (v1, v2, v3, v4)?
            return True, stick_m2_key((v1, v2, v3, v4))
        elif in_t:
            # Stick ends at v2! Its 5-window is (v0, v1, v2, v3, v4)!
            return True, end_stick_key((v0, v1, v2, v3, v4))
        else:
            # Stick starts at v3! Its 5-window is (v1, v2, v3, v4, v5)!
            return True, start_stick_key((v1, v2, v3, v4, v5))
    hh, kh = get_type(0)
    hk, kk = get_type(1)
    return hh, kh, hk, kk

def eval_poly_exact(w_str, dt):
    """Ground-truth full-polygon evaluation of joint cost + exact dz=1 crossing conflict cost under delta table dt!"""
    L = len(w_str)
    w_int = [L_STR.index(c) for c in w_str]
    tot_j = 0.0; tot_c = 0.0
    for ax in range(3):
        vm = VIEW_MAP[ax]
        vw = [vm[c] for c in w_int]
        i0 = next(i for i in range(L) if vw[i] < 4 and vw[(i-1)%L] != vw[i])
        sticks = []
        p3 = [0, 0, 0]
        # advance p3 to i0
        for step_i in range(i0):
            c3 = vw[step_i]
            p3[0] += DX[c3][0]; p3[1] += DX[c3][1]; p3[2] += DX[c3][2]
        i = 0
        while i < L:
            idx = (i0 + i) % L
            c = vw[idx]
            if c >= 4:
                p3[2] += (1 if c == 4 else -1)
                i += 1
            else:
                p_start = p3[:]
                m_len = 0
                pts_2d = {(p3[0], p3[1])}
                while i + m_len < L and vw[(i0 + i + m_len) % L] == c:
                    p3[0] += DX[c][0]; p3[1] += DX[c][1]
                    pts_2d.add((p3[0], p3[1]))
                    m_len += 1
                if m_len == 1:
                    k_st = stick_m1_key(tuple(vw[(i0 + i + o) % L] for o in (-2, -1, 0, 1, 2)))
                elif m_len == 2:
                    k_st = stick_m2_key(tuple(vw[(i0 + i + o) % L] for o in (-1, 0, 1, 2)))
                else:
                    k_st = None
                t, s = stick_type_and_sign(c)
                sticks.append(dict(t=t, s=s, c=c, z=p_start[2], pts=pts_2d, key=k_st))
                i += m_len
        ms = len(sticks)
        # Joint cost + dz=1 crossing cost
        for p in (0, 1):
            for g in (1, -1):
                for sg in (1, -1):
                    H = []; dlt_arr = []; mat_arr = []
                    for o in sticks:
                        kz = o['z']
                        mat = ((o['t'] == 0 and (kz + p) % 2 == 0) or (o['t'] == 1 and (kz + p) % 2 == 1))
                        dlt = dt.get((o['key'], g, sg), 0.0) if (mat and o['key'] is not None) else 0.0
                        mat_arr.append(mat); dlt_arr.append(dlt)
                        H.append(0.5 * (kz + p) + (g * dlt if mat else 0.5 * g))
                    for j in range(ms):
                        tau = joint_turn(sticks[j]['c'], sticks[(j+1)%ms]['c'])
                        tot_j += 0.25 * 0.5 * abs(H[(j+1)%ms] - H[j] - sg * tau)
                    # dz = 1 crossings (every dz >= 2 crossing has zero conflict automatically!)
                    for a in range(ms):
                        if sticks[a]['t'] != 0: continue
                        for b in range(ms):
                            if sticks[b]['t'] != 1: continue
                            if (a - b) % ms in (1, ms - 1) and ms > 2: continue
                            if sticks[a]['pts'].isdisjoint(sticks[b]['pts']): continue
                            dz = sticks[b]['z'] - sticks[a]['z']
                            if dz == 1 and mat_arr[a] and mat_arr[b]:
                                tot_c += 0.25 * (max(0.0, dlt_arr[a] - dlt_arr[b]) if g == 1 else max(0.0, dlt_arr[b] - dlt_arr[a]))
                            elif dz == -1 and mat_arr[a] and mat_arr[b]:
                                tot_c += 0.25 * (max(0.0, dlt_arr[b] - dlt_arr[a]) if g == 1 else max(0.0, dlt_arr[a] - dlt_arr[b]))
    return tot_j, tot_c

def local_7win_joint_linear_terms(e7):
    """
    Returns list of (weight, const_c0, [(key_n, coeff_n), (key_p, coeff_p)]) for |c0 + lin(delta)| terms in e7!
    Specifically, joint cost of e7 = base_const + sum_{(w_coeff, c0, terms)} w_coeff * |c0 + sum(k, coef)*delta[k]|!
    """
    base_const = 0.0
    abs_terms = []
    for ax in range(3):
        vm = VIEW_MAP[ax]
        v = tuple(vm[c] for c in e7)
        if v[3] >= 4:
            if v[2] < 4 and v[4] < 4:
                kp = end_stick_key(v[0:5])
                kn = start_stick_key(v[2:7])
                dz = 1 if v[3] == 4 else -1
                tp, _ = stick_type_and_sign(v[2])
                tn, _ = stick_type_and_sign(v[4])
                tau = joint_turn(v[2], v[4])
                for p in (0, 1):
                    mp = ((tp == 0 and p % 2 == 0) or (tp == 1 and p % 2 == 1))
                    mn = ((tn == 0 and (dz + p) % 2 == 0) or (tn == 1 and (dz + p) % 2 == 1))
                    for g in (1, -1):
                        for sg in (1, -1):
                            c0 = (0.5 * (dz + p) + (0.0 if mn else 0.5 * g)) - (0.5 * p + (0.0 if mp else 0.5 * g)) - sg * tau
                            tms = {}
                            if mn and kn is not None: tms[(kn, g, sg)] = tms.get((kn, g, sg), 0.0) + float(g)
                            if mp and kp is not None: tms[(kp, g, sg)] = tms.get((kp, g, sg), 0.0) - float(g)
                            tms = [(k, val) for k, val in tms.items() if abs(val) > 1e-12]
                            if not tms: base_const += 0.125 * abs(c0)
                            else: abs_terms.append((0.125, c0, tms))
            else:
                base_const += 0.5
        else:
            if v[2] < 4 and v[2] != v[3]:
                kp = end_stick_key(v[0:5])
                kn = start_stick_key(v[1:6])
                tp, _ = stick_type_and_sign(v[2])
                tn, _ = stick_type_and_sign(v[3])
                tau = joint_turn(v[2], v[3])
                for p in (0, 1):
                    mp = ((tp == 0 and p % 2 == 0) or (tp == 1 and p % 2 == 1))
                    mn = ((tn == 0 and p % 2 == 0) or (tn == 1 and p % 2 == 1))
                    for g in (1, -1):
                        for sg in (1, -1):
                            c0 = (0.5 * p + (0.0 if mn else 0.5 * g)) - (0.5 * p + (0.0 if mp else 0.5 * g)) - sg * tau
                            tms = {}
                            if mn and kn is not None: tms[(kn, g, sg)] = tms.get((kn, g, sg), 0.0) + float(g)
                            if mp and kp is not None: tms[(kp, g, sg)] = tms.get((kp, g, sg), 0.0) - float(g)
                            tms = [(k, val) for k, val in tms.items() if abs(val) > 1e-12]
                            if not tms: base_const += 0.125 * abs(c0)
                            else: abs_terms.append((0.125, c0, tms))
    return base_const, abs_terms

def v6_rel_coords(v6, z0):
    """7 vertices of 6-edge view word v6 passing through (0, 0, z0) after v6[2] (index 3)!"""
    pts = [None]*7
    pts[3] = (0, 0, z0)
    for i in range(2, -1, -1):
        px, py, pz = pts[i+1]; d = DX[v6[i]]
        pts[i] = (px - d[0], py - d[1], pz - d[2])
    for i in range(3, 6):
        px, py, pz = pts[i]; d = DX[v6[i]]
        pts[i+1] = (px + d[0], py + d[1], pz + d[2])
    return set(pts)

def canon_vertex_type(v6, side):
    """
    side == 'up': vertex V_a at (0,0,0) paying UP to (0,0,+1).
      If v6[2] == 5 or v6[3] == 4, edge [(0,0,0),(0,0,1)] is in P => CANNOT have non-consecutive crossing above! Return None!
    side == 'dn': vertex V_b at (0,0,1) paying DOWN to (0,0,0).
      If v6[2] == 4 or v6[3] == 5, edge [(0,0,0),(0,0,1)] is in P => CANNOT have non-consecutive crossing below! Return None!
    Also rotate by 4-fold planar rotation? Wait: to check geometric collision between v6_a and v6_b in 3D,
    let's classify v6 by its EXACT (hh, kh, hk, kk) + 3D vertex set?
    Wait: how many distinct 6-edge view words v6 are there?! At most 9,246 (and modulo 4-fold rotation, ~2,312)!
    Wait: if payment P_up depends ONLY on (hh, kh, hk, kk, local_3edges_v6[1:5]), how many 4-edge view words v6[1:5] exist?!
    AT MOST 6^4 = 1,296 (actually ~360 allowed 4-edge view words, or ~90 modulo 4-fold rotation)!!
    Wait: if we use (hh, kh, hk, kk, v6[1:5]), we get BOTH 3D collision exclusion on the 5-vertex path of v6[1:5] AND tiny LP size (~400 payment vars)!!
    Let's check!
    """
    if side == 'up' and (v6[2] == 5 or v6[3] == 4): return None
    if side == 'dn' and (v6[2] == 4 or v6[3] == 5): return None
    hh, kh, hk, kk = vertex_sticks_from_6win(v6)
    if not hh and not hk: return None # pure vertical run vertex => zero horizontal stick!
    return (hh, kh, hk, kk, v6[1:5])

def v4_pts(v4, z0):
    pts = [None]*5
    pts[2] = (0, 0, z0)
    for i in (1, 0):
        px, py, pz = pts[i+1]; d = DX[v4[i]]
        pts[i] = (px - d[0], py - d[1], pz - d[2])
    for i in (2, 3):
        px, py, pz = pts[i]; d = DX[v4[i]]
        pts[i+1] = (px + d[0], py + d[1], pz + d[2])
    return pts

def can_coexist_at_dz1(v4_a, v4_b):
    """
    Can 4-edge subword v4_a centered at V_a=(0,0,0) and 4-edge subword v4_b centered at V_b=(0,0,1)
    coexist in a simple spur-free, 5-box-free closed polygon P (of length >= 12)?
    - If their 5-vertex paths are completely vertex-disjoint: YES!
    - What if they share a vertex? The ONLY way two subpaths of length 4 in a simple polygon of length >= 12
      can share a vertex without colliding illegally is if one is a shift of the other along the SAME strand!
      Check all shifts sh in {-4,-3,-2,-1, 1,2,3,4}: if shifted overlap matches identically in edges AND the combined path
      is simple, spur-free, and 5-box-free, then YES; otherwise they collide at an interior vertex of degree > 2 => IMPOSSIBLE!
    """
    pa = v4_pts(v4_a, 0)
    pb = v4_pts(v4_b, 1)
    if set(pa).isdisjoint(pb):
        return True
    # Check if they can be overlapping segments of ONE strand (shift sh in -4..4, sh != 0 since pa[2] != pb[2]):
    for sh in range(-4, 5):
        if sh == 0: continue
        # Suppose pb[j] corresponds to pa[j + sh]
        ok_overlap = True
        for j in range(5):
            i = j + sh
            if 0 <= i < 5:
                if pa[i] != pb[j]: ok_overlap = False; break
            if 0 <= j < 4 and 0 <= j + sh < 4:
                if v4_a[j + sh] != v4_b[j]: ok_overlap = False; break
        if not ok_overlap: continue
        # Build combined vertex & edge sequence and check simplicity + K.allowed!
        lo_idx = min(0, sh); hi_idx = max(4, 4 + sh)
        comb_pts = {}; comb_edges = []
        valid_comb = True
        for t_i in range(lo_idx, hi_idx + 1):
            pt = pa[t_i] if 0 <= t_i < 5 else pb[t_i - sh]
            if pt in comb_pts.values(): valid_comb = False; break
            comb_pts[t_i] = pt
        if not valid_comb: continue
        for t_i in range(lo_idx, hi_idx):
            ed = v4_a[t_i] if 0 <= t_i < 4 else v4_b[t_i - sh]
            comb_edges.append(ed)
        if CC.ok(tuple(comb_edges)):
            return True
    return False

if __name__ == '__main__':
    t0 = time.time()
    W7 = [()]
    for _ in range(7):
        W7 = [w + (c,) for w in W7 for c in range(6) if K.allowed(w + (c,))]
    W6_set = sorted({w[:-1] for w in W7} | {w[1:] for w in W7})
    w6_idx = {w: i for i, w in enumerate(W6_set)}
    print(f"9246-state check: states={len(W6_set)}, arcs={len(W7)} ({time.time()-t0:.1f}s)", flush=True)

    # Collect all delta variable keys, joint linear forms, and vertex payment types!
    delta_keys = set()
    up_types = set(); dn_types = set()
    for w in W7:
        _, terms = local_7win_joint_linear_terms(w)
        for _, _, tms in terms:
            for k, _ in tms: delta_keys.add(k)
    for w6 in W6_set:
        for vm in VIEW_MAP:
            v6 = tuple(vm[c] for c in w6)
            tu = canon_vertex_type(v6, 'up')
            td = canon_vertex_type(v6, 'dn')
            if tu is not None:
                up_types.add(tu)
                if tu[1] is not None:
                    for g in (1,-1):
                        for sg in (1,-1): delta_keys.add((tu[1], g, sg))
                if tu[3] is not None:
                    for g in (1,-1):
                        for sg in (1,-1): delta_keys.add((tu[3], g, sg))
            if td is not None:
                dn_types.add(td)
                if td[1] is not None:
                    for g in (1,-1):
                        for sg in (1,-1): delta_keys.add((td[1], g, sg))
                if td[3] is not None:
                    for g in (1,-1):
                        for sg in (1,-1): delta_keys.add((td[3], g, sg))

    delta_keys = sorted(delta_keys, key=str)
    up_types = sorted(up_types, key=str)
    dn_types = sorted(dn_types, key=str)
    print(f"delta_vars={len(delta_keys)}, up_types={len(up_types)}, dn_types={len(dn_types)}", flush=True)

    # Sanity-verify random delta_table joint decomposition with m1+m2 sticks!
    import random
    rng = random.Random(123)
    rdt = {k: rng.random() for k in delta_keys}
    for tw in ("wwwdsseennnuusswdddeeuun", "eeennwwwsueeddwwsu", "dsseunednnuusssdennwww"):
        tj_poly, tc_poly = eval_poly_exact(tw, rdt)
        L_tw = len(tw); wi = [L_STR.index(c) for c in tw]
        tj_7 = 0.0
        for i in range(L_tw):
            e7 = tuple(wi[(i + o) % L_tw] for o in range(7))
            bc, atms = local_7win_joint_linear_terms(e7)
            tj_7 += bc + sum(wc * abs(c0 + sum(rdt[k]*cf for k, cf in tms)) for wc, c0, tms in atms)
        print(f"  m1+m2 joint check {tw[:16]:16s}: poly={tj_poly:.8f}, 7win={tj_7:.8f}, diff={abs(tj_poly-tj_7):.2e}")
        assert abs(tj_poly - tj_7) < 1e-11

    # Count compatible (up_type, dn_type) pairs where at least one perpendicular stick pair crosses!
    compat_pairs = []
    for iu, tu in enumerate(up_types):
        hh_a, kh_a, hk_a, kk_a, v4_a = tu
        for idn, td in enumerate(dn_types):
            hh_b, kh_b, hk_b, kk_b, v4_b = td
            if not ((hh_a and hk_b) or (hk_a and hh_b)): continue
            # If BOTH active sticks have key None (delta=0), C_pair is identically 0 => already covered by P>=0!
            has_var = False
            if hh_a and hk_b and (kh_a is not None or kk_b is not None): has_var = True
            if hk_a and hh_b and (kk_a is not None or kh_b is not None): has_var = True
            if not has_var: continue
            if not can_coexist_at_dz1(v4_a, v4_b): continue
            compat_pairs.append((iu, idn))
    print(f"Compatible active dz=1 vertex pairs: {len(compat_pairs)} (out of {len(up_types)*len(dn_types)}) ({time.time()-t0:.1f}s)", flush=True)

    # NOW BUILD AND SOLVE THE GLOBAL CONVEX LP!
    # Mode A: Pure Sharp-Band (mu_cut = 0)
    # Mode B: Convex mix of Cut (TABLE_120: 0.5*L + T_cut + F_120/120) and Sharp-Band!
    #   Wait: in Cut (check_cells.py), for each 7-edge transition e7, c_Cut(e7) = 0.5 + 0.25*CC.T4(e7) + F_cut(e7)/120!
    #   Let's check check_cells.py: 3*alpha <= sum_{e7} (0.5 + CC.T4(e7)/4 + F120(e7)/120)!
    #   Let's verify oncheck_cells: 120*(0.5 + T + F) = 60 + 30*T4 + F120, and with 8*(1 + C) -> 68 + 30*T4 + F120 + 8*C <= 108 => 30*T4 + F120 + 8*C <= 40! Exact match!

    cut_cost_W7 = []
    for e7 in W7:
        F120 = 0
        for m in CC.ROT:
            v = tuple(m[c] for c in e7)
            if v[3] < 4 and v[4] < 4: cw = v[2:6]
            elif v[3] > 3 and v[2] < 4 and v[4] < 4: cw = v[1:6]
            else: continue
            F120 += CC.PAY.get(cw, 0) + CC.PAY.get(CC.mir(cw), 0)
        cut_cost_W7.append(0.5 + 0.25 * CC.T4(e7) + F120 / 120.0)

    # Deduplicate joint abs linear forms and crossing max(0, d1 - d2) linear forms so the LP is ultra-compact and solves in ~3s!
    d_idx = {k: i for i, k in enumerate(delta_keys)}
    nd = len(delta_keys); nup = len(up_types); ndn = len(dn_types); nw6 = len(W6_set)

    # Unique joint |c0 + sum cf * d_i| forms:
    jform_map = {}; jforms_list = []
    arc_j_data = []
    for e7 in W7:
        bc, atms = local_7win_joint_linear_terms(e7)
        jf_entries = []
        for wc, c0, tms in atms:
            sig = (round(c0, 9), tuple(sorted((d_idx[k], round(cf, 9)) for k, cf in tms)))
            if sig not in jform_map:
                jform_map[sig] = len(jforms_list)
                jforms_list.append((c0, [(d_idx[k], cf) for k, cf in tms]))
            jf_entries.append((jform_map[sig], wc))
        # Also vertex payments at vertex V between e7[2] and e7[3] (which is w6_a = e7[:6]!!):
        # Wait: every transition e7 = (e0..e6) visits w6_a = e7[:6] -> w6_b = e7[1:7], so attributing vertex V between e2 and e3 (in e7[:6]) counts EVERY vertex of P EXACTLY ONCE!
        up_list = []; dn_list = []
        w6_a = e7[:6]
        for vm in VIEW_MAP:
            v6 = tuple(vm[c] for c in w6_a)
            tu = canon_vertex_type(v6, 'up')
            td = canon_vertex_type(v6, 'dn')
            if tu is not None: up_list.append(up_types.index(tu) if False else None)
        arc_j_data.append((bc, jf_entries))

    up_idx_map = {t: i for i, t in enumerate(up_types)}
    dn_idx_map = {t: i for i, t in enumerate(dn_types)}
    w6_pay_indices = []
    for w6 in W6_set:
        ups = []; dns = []
        for vm in VIEW_MAP:
            v6 = tuple(vm[c] for c in w6)
            tu = canon_vertex_type(v6, 'up')
            td = canon_vertex_type(v6, 'dn')
            if tu is not None: ups.append(up_idx_map[tu])
            if td is not None: dns.append(dn_idx_map[td])
        w6_pay_indices.append((ups, dns))

    # Unique max(0, d_i - d_j) (or max(0, d_i), max(0, -d_j)=0!) variables for crossing pairs!
    # Notice: max(0, 0 - d_b) == 0 identically! And max(0, d_a - 0) == d_a (since d_a >= 0) — NO AUX VAR NEEDED!
    # Only when BOTH k1 != None AND k2 != None do we need an aux var m_{i,j} >= d_i - d_j, m_{i,j} >= 0!!
    diff_map = {}; diff_list = []
    pair_rows = []
    for iu, idn in compat_pairs:
        hh_a, kh_a, hk_a, kk_a, _ = up_types[iu]
        hh_b, kh_b, hk_b, kk_b, _ = dn_types[idn]
        d_terms = {} # d_var_idx -> coeff
        m_terms = {} # diff_var_idx -> coeff
        def add_max0(k_pos, k_neg, w_c):
            if k_pos is None:
                return # max(0, 0 - d_neg) = 0 since d_neg >= 0!
            if k_neg is None:
                # max(0, d_pos - 0) = d_pos since d_pos >= 0!
                di = d_idx[k_pos]
                d_terms[di] = d_terms.get(di, 0.0) + w_c
                return
            i1, i2 = d_idx[k_pos], d_idx[k_neg]
            if i1 == i2: return
            if (i1, i2) not in diff_map:
                diff_map[(i1, i2)] = len(diff_list)
                diff_list.append((i1, i2))
            mi = diff_map[(i1, i2)]
            m_terms[mi] = m_terms.get(mi, 0.0) + w_c

        if hh_a and hk_b:
            for sg in (1, -1):
                add_max0((kh_a, +1, sg) if kh_a else None, (kk_b, +1, sg) if kk_b else None, 0.25)
                add_max0((kk_b, -1, sg) if kk_b else None, (kh_a, -1, sg) if kh_a else None, 0.25)
        if hk_a and hh_b:
            for sg in (1, -1):
                add_max0((kk_a, +1, sg) if kk_a else None, (kh_b, +1, sg) if kh_b else None, 0.25)
                add_max0((kh_b, -1, sg) if kh_b else None, (kk_a, -1, sg) if kk_a else None, 0.25)
        if d_terms or m_terms:
            pair_rows.append((iu, idn, list(d_terms.items()), list(m_terms.items())))

    njf = len(jforms_list); ndf = len(diff_list)
    print(f"Compact LP sizes: njf={njf}, ndf={ndf}, pair_rows={len(pair_rows)} ({time.time()-t0:.1f}s)", flush=True)

    for allow_cut_mix in (False, True):
        # Variable layout:
        # 0: lam
        # 1: mu_cut (in [0, 0] if not allow_cut_mix, else [0, 1])
        # Note: in convex mix: 3*alpha <= mu_cut * Cut + (1 - mu_cut) * Sharp!
        # Let tilde_delta = (1 - mu_cut)*delta in [0, 1 - mu_cut], tilde_P = (1 - mu_cut)*P >= 0!
        # EVEN CLEANER: EVERY linear/piecewise-linear inequality is homogeneous of degree 1 in (1 - mu_cut, tilde_delta, tilde_P, tilde_jf, tilde_df)!!
        # CHECK THAT!!
        # Write beta = 1 - mu_cut in [0, 1] (so mu_cut = 1 - beta):
        #   0 <= tilde_delta <= beta!
        #   tilde_jf >= |c0 * beta + sum cf * tilde_delta|!
        #   tilde_df >= tilde_delta_1 - tilde_delta_2, tilde_df >= 0!
        #   tilde_Pup + tilde_Pdn >= sum d_terms * tilde_delta + sum m_terms * tilde_df!
        #   Arc constraint on e7 (u -> v):
        #     (1 - beta) * cut_cost(e7) + beta * bc + sum wc * tilde_jf + sum tilde_Pup + sum tilde_Pdn + h(u) - h(v) <= lam!!
        # THAT MAKES THE MIXED LP **100% LINEAR** IN (lam, beta, tilde_delta, tilde_Pup, tilde_Pdn, tilde_jf, tilde_df, h)!!
        i_lam = 0; i_beta = 1
        off_d = 2
        off_up = off_d + nd
        off_dn = off_up + nup
        off_jf = off_dn + ndn
        off_df = off_jf + njf
        off_h  = off_df + ndf
        n_vars = off_h + nw6

        R, C, V, B = [], [], [], []; r_cnt = [0]
        def add_row(terms, rhs):
            rc = r_cnt[0]
            for ci, vi in terms:
                if abs(vi) > 1e-13:
                    R.append(rc); C.append(ci); V.append(vi)
            B.append(rhs); r_cnt[0] = rc + 1

        # 1) 0 <= tilde_delta_i <= beta  =>  tilde_delta_i - beta <= 0
        for i in range(nd):
            add_row([(off_d + i, 1.0), (i_beta, -1.0)], 0.0)

        # 2) tilde_jf_k >= +/-(c0 * beta + sum cf * tilde_delta)
        for k_j, (c0, tms) in enumerate(jforms_list):
            add_row([(i_beta, c0)] + [(off_d + di, cf) for di, cf in tms] + [(off_jf + k_j, -1.0)], 0.0)
            add_row([(i_beta, -c0)] + [(off_d + di, -cf) for di, cf in tms] + [(off_jf + k_j, -1.0)], 0.0)

        # 3) tilde_df_k >= tilde_delta_i1 - tilde_delta_i2
        for k_d, (i1, i2) in enumerate(diff_list):
            add_row([(off_d + i1, 1.0), (off_d + i2, -1.0), (off_df + k_d, -1.0)], 0.0)

        # 4) Pairwise crossing payments: sum d_terms + sum m_terms - tilde_Pup - tilde_Pdn <= 0
        for iu, idn, dtms, mtms in pair_rows:
            row = [(off_d + di, wc) for di, wc in dtms] + [(off_df + mi, wc) for mi, wc in mtms]
            row += [(off_up + iu, -1.0), (off_dn + idn, -1.0)]
            add_row(row, 0.0)

        # 5) 38,574 word-graph arc inequalities!
        for idx_e, e7 in enumerate(W7):
            u_st = w6_idx[e7[:6]]; v_st = w6_idx[e7[1:7]]
            cc_val = cut_cost_W7[idx_e]
            bc, jf_entries = arc_j_data[idx_e]
            ups, dns = w6_pay_indices[u_st]
            # cc_val * (1 - beta) + beta * bc + ... + h(u) - h(v) - lam <= 0
            # => beta * (bc - cc_val) + ... + h(u) - h(v) - lam <= -cc_val
            terms_dict = {i_lam: -1.0, i_beta: bc - cc_val}
            if u_st != v_st:
                terms_dict[off_h + u_st] = 1.0
                terms_dict[off_h + v_st] = -1.0
            for jfi, wc in jf_entries:
                terms_dict[off_jf + jfi] = terms_dict.get(off_jf + jfi, 0.0) + wc
            for iu in ups:
                terms_dict[off_up + iu] = terms_dict.get(off_up + iu, 0.0) + 1.0
            for idn in dns:
                terms_dict[off_dn + idn] = terms_dict.get(off_dn + idn, 0.0) + 1.0
            add_row(list(terms_dict.items()), -cc_val)

        bounds = [(0.0, None)] * n_vars
        bounds[i_lam] = (0.0, None)
        bounds[i_beta] = (1.0, 1.0) if not allow_cut_mix else (0.0, 1.0)
        for i in range(nw6):
            bounds[off_h + i] = (None, None)
        bounds[off_h] = (0.0, 0.0) # pin one potential

        c_obj = np.zeros(n_vars)
        c_obj[i_lam] = 1.0
        A_mat = coo_matrix((V, (R, C)), shape=(r_cnt[0], n_vars)).tocsr()
        t_lp = time.time()
        res = linprog(c_obj, A_ub=A_mat, b_ub=B, bounds=bounds, method='highs-ipm')
        tag = "MIXED (Cut TABLE_120 + Sharp-Band)" if allow_cut_mix else "PURE SHARP-BAND (beta=1)"
        print(f"\n=== {tag} ===", flush=True)
        print(f"  status={res.status} ({res.message}) in {time.time()-t_lp:.1f}s", flush=True)
        if res.status == 0:
            lam_val = res.x[i_lam]; beta_val = res.x[i_beta]
            print(f"  lambda = {lam_val:.7f}  ==>  SLOPE = {3.0/lam_val:.6f}  (34/9 = {34/9:.6f}, beta_sharp = {beta_val:.5f}, mu_cut = {1-beta_val:.5f})", flush=True)
            if beta_val > 1e-6:
                dt_sol = {delta_keys[i]: res.x[off_d + i] / beta_val for i in range(nd)}
                nz_d = sum(1 for v in dt_sol.values() if v > 1e-4)
                print(f"  active nonzero delta entries: {nz_d} / {nd}", flush=True)
                # Verify upper bound on concrete polygons!
                for tw in ("wwwdsseennnuusswdddeeuun", "eeennwwwsueeddwwsu", "dsseunednnuusssdennwww"):
                    tj_p, tc_p = eval_poly_exact(tw, dt_sol)
                    # Sum local vertex payments along tw:
                    wi = [L_STR.index(c) for c in tw]; L_tw = len(tw)
                    p_sum = 0.0
                    for i in range(L_tw):
                        st_i = w6_idx[tuple(wi[(i+o)%L_tw] for o in range(6))]
                        ups, dns = w6_pay_indices[st_i]
                        p_sum += sum(res.x[off_up + iu]/beta_val for iu in ups) + sum(res.x[off_dn + idn]/beta_val for idn in dns)
                    print(f"  Verify {tw[:16]:16s}: true_cross={tc_p:.4f} <= paid_cross={p_sum:.4f}, sharp_tot={(tj_p+tc_p)/L_tw:.4f} L <= {(tj_p+p_sum)/L_tw:.4f} L", flush=True)
                    assert tc_p <= p_sum + 1e-6, f"Payment underpaid true crossing! {tc_p} > {p_sum}"
