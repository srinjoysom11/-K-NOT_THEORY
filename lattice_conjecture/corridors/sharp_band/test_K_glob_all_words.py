from scipy.optimize import linprog
from scipy.sparse import coo_matrix

D = dict(e=(0,1), w=(0,-1), n=(1,1), s=(1,-1), u=(2,1), d=(2,-1))
INV = {'e':'w','w':'e','n':'s','s':'n','u':'d','d':'u'}
LT = 'ewnsud'

def has_spur_or_5box(w):
    L = len(w)
    for i in range(L):
        if w[(i+1)%L] == INV[w[i]]: return True
        if w[(i+2)%L] == INV[w[i]]: return True
        s5 = [w[(i+k)%L] for k in range(5)]
        if len({D[c][0] for c in s5[:3]}) == 3 and s5[3] == INV[s5[0]] and s5[4] == INV[s5[1]]:
            return True
    return False

def K_glob_primal(w, ax, fixed_bw=None):
    """
    Exact primal formulation of K_glob on closed word w and axis ax:
    Variables: bandwidth bw >= 0 (so level slope is mu = 0.5 + bw),
    and for each stick j at level z_j, local offset x_j in [0, bw] so H_j = (0.5 + bw)*z_j + x_j!
    (Wait: for reversal jogs between z_j and z_{j+1} with |z_{j+1}-z_j| >= 2,
     H_jog can sit freely anywhere in [(0.5+bw)*(min_z) + bw + 0.5, (0.5+bw)*(max_z) - 0.5],
     which ALWAYS contains the midpoint between H_j and H_{j+1}, so a reversal simply has
     turn tau = +-1 and cost 0.5 * |H_{j+1} - H_j - sg * tau| with |H_{j+1} - H_j| >= (0.5+bw)*2 - bw = 1 + bw >= 1!!
     CHECK THAT: |(0.5+bw)*z_{j+1} + x_{j+1} - ((0.5+bw)*z_j + x_j)| >= 2*(0.5+bw) - bw = 1 + bw >= 1 = |tau|!!
     THAT MEANS AT EVERY REVERSAL (|dz| >= 2), D^+ - tau >= 0 AND D^- + tau >= 0 (or both <= 0 when dz <= -2)
     AUTOMATICALLY FOR BOTH REVERSAL SIGNS, SO REVERSAL SIGNS CANCEL IDENTICALLY AND DO NOT EVEN NEED TO BE OPTIMIZED!!)
    WAIT A SECOND!! CHECK THAT ALGEBRA!!
    If dz >= 2:
      D^+ = (0.5 + bw)*dz + (x_{j+1}^+ - x_j^+) >= (0.5 + bw)*2 - bw = 1 + bw >= 1 >= |tau|!
      D^- = (0.5 + bw)*dz + (x_{j+1}^- - x_j^-) >= 1 + bw >= 1 >= |tau|!
    So 0.5*(|D^+ - tau| + |D^- + tau|) = 0.5*(D^+ - tau + D^- + tau) = 0.5*(D^+ + D^-)!!
    THE REVERSAL TURN tau = +-1 CANCELS OUT 100% IDENTICALLY FOR EVERY bw >= 0!!
    Let's verify this against the dual LP too!
    """
    st = [D[c] for c in w]; n = len(st)
    h, k = [(1,2),(2,0),(0,1)][ax]
    r = next((i for i in range(n) if st[i][0] != st[i-1][0]), None)
    if r is None:
        return 0.0
    st = st[r:] + st[:r]
    p = [0,0,0]; S = []; brk = True
    for i, (a, s) in enumerate(st):
        q = p[:]; q[a] += s
        if a != ax:
            t = 0 if a == h else 1
            if S and not brk and S[-1]['t'] == t:
                S[-1]['q'] = q
            else:
                S.append(dict(t=t, s=s, z=float(p[ax])))
            brk = False
        else:
            brk = True
        p = q
    # Check if closed in z! If w is a drifting periodic word (net dz != 0), we handle periodic drift cleanly!
    net_dz = p[ax]
    m = len(S)
    if m == 0: return 0.0
    tau = []; dz = []
    for j in range(m):
        a = S[j]; b = S[(j+1)%m]
        dz_j = (b['z'] + (net_dz if j + 1 == m else 0.0)) - a['z']
        dz.append(dz_j)
        if a['t'] == b['t']:
            tau.append(0.0 if a['s'] == b['s'] else 1.0)
        else:
            tau.append(0.5 * (a['s']*b['s'] if a['t'] == 0 else -a['s']*b['s']))

    # If net_dz != 0, we ALSO include the L1 exterior return drop -net_dz (which costs 0.5*(0.5+bw)*|net_dz| per sign sg)!
    tot = 0.0
    for sg in (1.0, -1.0):
        # Variables: x_0..x_{m-1} >= 0, bw >= 0 (index m), d_0..d_{m-1} >= 0 (indices m+1..2m)
        # x_j - bw <= 0
        # d_j >= (0.5 + bw)*dz_j + x_{j+1} - x_j - sg*tau_j  =>  bw*dz_j + x_{j+1} - x_j - d_j <= sg*tau_j - 0.5*dz_j
        # d_j >= -((0.5 + bw)*dz_j + x_{j+1} - x_j - sg*tau_j) => -bw*dz_j - x_{j+1} + x_j - d_j <= -sg*tau_j + 0.5*dz_j
        R, C, V, B = [], [], [], []; r_idx = 0
        def add(cs, bv):
            nonlocal r_idx
            for ci, vi in cs: R.append(r_idx); C.append(ci); V.append(vi)
            B.append(bv); r_idx += 1
        for j in range(m):
            add([(j, 1.0), (m, -1.0)], 0.0)
            kn = (j + 1) % m
            rhs = sg * tau[j] - 0.5 * dz[j]
            if kn != j:
                add([(m, dz[j]), (kn, 1.0), (j, -1.0), (m + 1 + j, -1.0)], rhs)
                add([(m, -dz[j]), (kn, -1.0), (j, 1.0), (m + 1 + j, -1.0)], -rhs)
            else:
                add([(m, dz[j]), (m + 1 + j, -1.0)], rhs)
                add([(m, -dz[j]), (m + 1 + j, -1.0)], -rhs)
        bw_bounds = (0.0, None) if fixed_bw is None else (fixed_bw, fixed_bw)
        # Exterior L1 return cost on this axis if net_dz != 0: 0.5 * (0.5 + bw) * |net_dz|
        c_obj = [0.0]*m + [0.5 * abs(net_dz)] + [0.5]*m
        A = coo_matrix((V, (R, C)), shape=(r_idx, 2*m + 1)).tocsr()
        res = linprog(c_obj, A_ub=A, b_ub=B, bounds=[(0.0, None)]*m + [bw_bounds] + [(0.0, None)]*m, method='highs-ds')
        assert res.status == 0
        tot += res.fun + 0.5 * 0.5 * abs(net_dz)
    return tot

def load_polys(path):
    out = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith('#'): continue
            parts = line.split()
            w = next((p for p in parts if len(p) >= 12 and set(p) <= set('ewnsud')), None)
            if w: out.append((parts[0], w))
    return out

if __name__ == '__main__':
    # 1. All 249 knots in polygons.txt and min_L_plus_C.txt!
    for label, pth in [
        ("polygons.txt", r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\arc_index\polygons.txt"),
        ("min_L_plus_C.txt", r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture\data\min_L_plus_C.txt"),
    ]:
        polys = load_polys(pth)
        max_rat = 0.0; max_exc_34 = -1e9; worst_r = None; worst_e = None
        for name, w in polys:
            L = len(w)
            ks = [K_glob_primal(w, a) for a in range(3)]
            s = sum(ks)
            if s / L > max_rat: max_rat = s / L; worst_r = (name, L, round(s,2), round(s/L,5), round(3/(s/L),4))
            if s - 0.75*L > max_exc_34: max_exc_34 = s - 0.75*L; worst_e = (name, L, round(s,2), round(s - 0.75*L, 3))
        print(f"=== {label} (249 knots) ===")
        print("  Worst ratio sum(K_glob)/L:", worst_r)
        print("  Worst excess sum(K_glob) - 3L/4:", worst_e)

    # 2. Test ALL canonical 3..9-edge periodic words (both zero-drift and drifting+L1-return, AND pure periodic without L1 return)!
    words = []
    def rec(w, hn, hu):
        if 3 <= len(w) <= 8:
            if not has_spur_or_5box(w):
                words.append(w)
        if len(w) == 8: return
        for c in LT:
            if c == INV[w[-1]] or (len(w) >= 2 and c == INV[w[-2]]): continue
            if not hn and c in 'nsud':
                if c == 'n': rec(w + c, True, False)
            elif hn and not hu and c in 'ud':
                if c == 'u': rec(w + c, True, True)
            else:
                rec(w + c, hn or (c in 'ns'), hu or (c in 'ud'))
    rec('e', False, False)
    print(f"Testing {len(words)} canonical 3..8-edge spur/5box-free words...")

    max_closed_w = 0.0; best_cw = None
    max_raw_w = 0.0; best_rw = None
    for w in words:
        # Closed with L1 return:
        dr = [sum(D[c][1] for c in w if D[c][0] == a) for a in range(3)]
        L_closed = len(w) + sum(abs(x) for x in dr)
        ks_c = [K_glob_primal(w, a) for a in range(3)]
        rc = sum(ks_c) / L_closed
        if rc > max_closed_w:
            max_closed_w = rc; best_cw = (round(rc, 5), round(3/rc, 4), w, len(w), L_closed, [round(x,3) for x in ks_c])
        # Also test UP w + DOWN inv(reverse(w)) (zero net drift, no straight return!):
        w_rev_dn = ''.join(INV[c] for c in w) # antiparallel word has exact opposite drift!
        if not has_spur_or_5box(w_rev_dn):
            # Average of K_glob on w (without return) and w_rev_dn? Wait: they share the SAME global bandwidth bw_ax on each axis!
            # Wait: on a single strand without return, what is the raw periodic cost per edge of w itself (ignoring return)?
            pass
    print("Worst closed (word + L1 return) K_glob ratio:", best_cw)

    # 3. NOW TEST THE WORST **ZERO-NET-DRIFT** SINGLE CLOSED WORDS (OR ARBITRARY COMBINATIONS OF WORDS SHARING ONE bw_ax PER AXIS)!
    # Wait: what is the worst periodic word w WITHOUT return (if return is done by an antiparallel copy of w, which has IDENTICAL K_glob cost for the SAME bw_ax!!)?!
    # CHECK THAT!! An antiparallel copy of w (`''.join(INV[c] for c in reversed(w))`) is just w traversed backwards, which has the **EXACT SAME** K_glob cost for any bandwidth bw_ax!!
    # SO IF YOU SPLICE M COPIES OF w GOING UP WITH M COPIES OF reversed-inv(w) GOING DOWN, ITS ASYMPTOTIC K_glob / L RATIO IS SIMPLY K_glob_no_return(w) / len(w)!!
    def K_glob_noreturn(w, ax):
        st = [D[c] for c in w]; n = len(st)
        h, k = [(1,2),(2,0),(0,1)][ax]
        r = next((i for i in range(n) if st[i][0] != st[i-1][0]), None)
        if r is None: return 0.5 * abs(sum(s for a,s in st if a == ax))
        st = st[r:] + st[:r]
        p = [0,0,0]; S = []; brk = True
        for i, (a, s) in enumerate(st):
            q = p[:]; q[a] += s
            if a != ax:
                t = 0 if a == h else 1
                if S and not brk and S[-1]['t'] == t: S[-1]['q'] = q
                else: S.append(dict(t=t, s=s, z=float(p[ax])))
                brk = False
            else: brk = True
            p = q
        net_dz = p[ax]; m = len(S)
        tau = []; dz = []
        for j in range(m):
            a = S[j]; b = S[(j+1)%m]
            dz.append((b['z'] + (net_dz if j+1==m else 0.0)) - a['z'])
            tau.append((0.0 if a['s']==b['s'] else 1.0) if a['t']==b['t'] else 0.5*(a['s']*b['s'] if a['t']==0 else -a['s']*b['s']))
        # Optimize ONE shared bw >= 0 across BOTH sg=+1 and sg=-1? No, H^+ has its own bw^+ and H^- has its own bw^-!
        # Wait: UP w and DOWN reversed-inv(w) DO share the same bw^+ (and reversing w negates tau and dz, which swaps sg=+1 and sg=-1? Wait: check!)
        # If you reverse a polygon P, H^+(rev P) = H^-(P)? Let's just test w*8 + splice + inv(rev(w))*8 directly in K_glob_primal!
        tot = 0.0
        for sg in (1.0, -1.0):
            R, C, V, B = [], [], [], []; r_idx = 0
            def add(cs, bv):
                nonlocal r_idx
                for ci, vi in cs: R.append(r_idx); C.append(ci); V.append(vi)
                B.append(bv); r_idx += 1
            for j in range(m):
                add([(j, 1.0), (m, -1.0)], 0.0)
                kn = (j + 1) % m
                rhs = sg * tau[j] - 0.5 * dz[j]
                if kn != j:
                    add([(m, dz[j]), (kn, 1.0), (j, -1.0), (m + 1 + j, -1.0)], rhs)
                    add([(m, -dz[j]), (kn, -1.0), (j, 1.0), (m + 1 + j, -1.0)], -rhs)
                else:
                    add([(m, dz[j]), (m + 1 + j, -1.0)], rhs)
                    add([(m, -dz[j]), (m + 1 + j, -1.0)], -rhs)
            A = coo_matrix((V, (R, C)), shape=(r_idx, 2*m + 1)).tocsr()
            res = linprog([0.0]*m + [0.0] + [0.5]*m, A_ub=A, b_ub=B, bounds=[(0.0, None)]*(2*m+1), method='highs-ds')
            tot += res.fun
        return tot

    for w in words:
        ks_r = [K_glob_noreturn(w, a) for a in range(3)]
        rr = sum(ks_r) / len(w)
        if rr > max_raw_w:
            max_raw_w = rr; best_rw = (round(rr, 5), round(3/rr, 4), w, len(w), [round(x,3) for x in ks_r])
    print("Worst raw periodic (antiparallel return, zero straight edges) K_glob ratio:", best_rw)
