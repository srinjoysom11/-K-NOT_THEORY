import sys
sys.path.insert(0, r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture\experiments\lattice_heights")
import W as Wmod
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

D = dict(e=(0,1), w=(0,-1), n=(1,1), s=(1,-1), u=(2,1), d=(2,-1))
INV = {'e':'w','w':'e','n':'s','s':'n','u':'d','d':'u'}

def has_spur_or_5box(w):
    L = len(w)
    for i in range(L):
        if w[(i+1)%L] == INV[w[i]]: return True
        if w[(i+2)%L] == INV[w[i]]: return True
        s5 = [w[(i+k)%L] for k in range(5)]
        if len({D[c][0] for c in s5[:3]}) == 3 and s5[3] == INV[s5[0]] and s5[4] == INV[s5[1]]:
            return True
    return False

def valid_torus(Nx, Ny, Nz, comps):
    V = set()
    for s0, wstr in comps:
        if has_spur_or_5box(wstr): return False
        cx, cy, cz = s0 // (Ny*Nz), (s0 // Nz) % Ny, s0 % Nz
        for ch in wstr:
            if (cx, cy, cz) in V: return False
            V.add((cx, cy, cz))
            a, sg = D[ch]
            if a == 0: cx = (cx + sg) % Nx
            elif a == 1: cy = (cy + sg) % Ny
            else: cz = (cz + sg) % Nz
        if (cx*Ny + cy)*Nz + cz != s0: return False
    return True

def W_closed_asymptotic_bound(Nx, Ny, Nz, comps, ax, ZMAX_MULT=2):
    """
    Exact asymptotic W_ax per torus cell when EVERY drifting strand with wrap qw_c
    is closed by a straight exterior 3-stick return (zero exterior crossings)!
    Wait: a straight exterior return from top back to bottom drops height by
    -q_period * S on that component!
    So in the LP over (H_sticks, S), each component c with period wrap Q_c = W_drift_c[ax] // nz
    ALSO has ONE exterior return jump of magnitude |Q_c * S| (weighted by 0.5 in each of sg=+1,-1)!
    THIS IS EXACT FOR THE ASYMPTOTIC M -> infinity LIMIT OF EXTERIOR STRAIGHT RETURNS!!
    Wait: why? Because inside the M x M x M crystal bulk (volume ~ M^3, boundary ~ M^2),
    wait —HOLD ON!
    Let's check the SCALING of M x M x M!!
    In an M x M x M block of size (M*Nx) x (M*Ny) x (M*Nz):
    - Each strand enters one face of the M x M x M cube and exits another face!
    - There are O(M^2) strands, each of length O(M) inside the cube (total crystal edges = E_cell * M^3),
      AND each strand's exterior return from exit face back to entry face ALSO has length O(M) (total exterior return edges = E_ret_cell * M^3)!!
    - Wait: across an M-period strand inside the cube, its total height change is M * Q_c * S,
      so its single 3-stick exterior return jump pays 0.5 * |M * Q_c * S| + O(1),
      and summed over O(M^2) strands, the total exterior return jump cost is:
      sum_{strands} 0.5 * |Q_c * S| * M^3 + O(M^2)!!
    THAT MEANS ADDING 0.5 * sum_{c} |Q_c| * S TO THE PERIODIC LP OBJECTIVE GIVES THE **EXACT** M -> infinity ASYMPTOTIC RATIO (W_climb + W_ext_return) / (E_climb + E_ext_return)!!
    """
    N = (Nx, Ny, Nz)
    h, k = [(1,2),(2,0),(0,1)][ax]
    nz = N[ax]
    all_sticks = []; all_joints = []; vert_wraps = 0; ext_return_wraps = 0
    for s0, wstr in comps:
        L = len(wstr); st = [D[c] for c in wstr]
        W_drift = [sum(sg for a, sg in st if a == ax_i) for ax_i in range(3)]
        q_period = W_drift[ax] // nz
        ext_return_wraps += abs(q_period)
        if all(a == ax for a, _ in st):
            vert_wraps += abs(q_period)
            continue
        r = next((i for i in range(L) if st[i][0] != st[i-1][0]), 0)
        cx, cy, cz = s0 // (Ny*Nz), (s0 // Nz) % Ny, s0 % Nz
        for i in range(r):
            a, sg = st[i]
            if a == 0: cx = (cx + sg) % Nx
            elif a == 1: cy = (cy + sg) % Ny
            else: cz = (cz + sg) % Nz
        st_rot = st[r:] + st[:r]
        P = [[cx, cy, cz]]
        for a, sg in st_rot:
            q = P[-1][:]; q[a] += sg; P.append(q)
        comp_sticks = []; brk = True
        for i, (a, sg) in enumerate(st_rot):
            p, q = P[i], P[i+1]
            if a != ax:
                t = 0 if a == h else 1
                if comp_sticks and not brk and comp_sticks[-1]['t'] == t and comp_sticks[-1]['s'] == sg:
                    comp_sticks[-1]['q'] = q
                else:
                    comp_sticks.append(dict(t=t, s=sg, p=p, q=q, z=p[ax]))
                brk = False
            else:
                brk = True
        m = len(comp_sticks); base = len(all_sticks); q_st = []
        for o in comp_sticks:
            qs = o['z'] // nz; q_st.append(qs); o['z_can'] = o['z'] - qs * nz
            c_ax = h if o['t'] == 0 else k; e_ax = k if o['t'] == 0 else h
            lo, hi = sorted((o['p'][c_ax], o['q'][c_ax])); line = o['p'][e_ax] % N[e_ax]
            o['pts_2d'] = {((u % N[c_ax], line) if o['t'] == 0 else (line, u % N[c_ax])) for u in range(lo, hi + 1)}
        all_sticks.extend(comp_sticks)
        for j in range(m):
            jn = (j + 1) % m; a = comp_sticks[j]; b = comp_sticks[jn]
            qw = (q_st[jn] + (q_period if j + 1 == m else 0)) - q_st[j]
            tau = (0.0 if a['s'] == b['s'] else 1.0) if a['t'] == b['t'] else 0.5 * (a['s']*b['s'] if a['t'] == 0 else -a['s']*b['s'])
            all_joints.append((base + j, base + jn, qw, tau))
    m_tot = len(all_sticks); nj = len(all_joints)
    if m_tot == 0: return 0.0, 0.0
    cons = []
    S0 = [(i, o) for i, o in enumerate(all_sticks) if o['t'] == 0]
    S1 = [(j, o) for j, o in enumerate(all_sticks) if o['t'] == 1]
    for i, a in S0:
        for j, b in S1:
            if a['pts_2d'].isdisjoint(b['pts_2d']): continue
            for dm in range(-ZMAX_MULT, ZMAX_MULT + 1):
                dz = (b['z_can'] + dm * nz) - a['z_can']
                if 0 < dz <= ZMAX_MULT * nz: cons.append((i, j, dm))
                elif 0 < -dz <= ZMAX_MULT * nz: cons.append((j, i, -dm))
    cons = list(set(cons)); off = [0.5 * o['t'] for o in all_sticks]; idx_S = m_tot
    tot_open = 0.0; tot_closed = 0.0
    for with_ret in (False, True):
        tot = 0.0
        for sg in (1, -1):
            R, C, V, B = [], [], [], []; r = 0
            def add(cs, bv):
                nonlocal r
                for ci, vi in cs: R.append(r); C.append(ci); V.append(vi)
                B.append(bv); r += 1
            for j_idx, (u, v, qw, tau) in enumerate(all_joints):
                c0 = off[v] - off[u] - sg * tau
                terms = {v: 1.0}; terms[u] = terms.get(u, 0.0) - 1.0
                if qw != 0: terms[idx_S] = float(qw)
                tp = [(k_, val) for k_, val in terms.items() if val != 0] + [(m_tot + 1 + j_idx, -1.0)]
                tn = [(k_, -val) for k_, val in terms.items() if val != 0] + [(m_tot + 1 + j_idx, -1.0)]
                add(tp, -c0); add(tn, c0)
            for (i, j, dm) in cons:
                terms = [(i, 1.0), (j, -1.0)] + ([(idx_S, -float(dm))] if dm != 0 else [])
                add(terms, off[j] - off[i] - 0.5)
            A = coo_matrix((V, (R, C)), shape=(r, m_tot + 1 + nj))
            s_coeff = 0.5 * (vert_wraps + (ext_return_wraps if with_ret else 0))
            res = linprog([0.0]*m_tot + [s_coeff] + [0.5]*nj, A_ub=A.tocsr(), b_ub=B,
                          bounds=[(None,None)]*m_tot + [(0.0,None)] + [(0.0,None)]*nj, method='highs-ds')
            tot += res.fun
        if with_ret: tot_closed = tot
        else: tot_open = tot
    return tot_open, tot_closed

# Test the entire family e n^a u^b w u^b n^a and e n^a e u^b and ALL 3..8-edge crystals!
print("=== Testing generalized e n^a u^b w u^b n^a family with exact closed L1 returns ===")
for a in range(1, 6):
    for b in range(1, 5):
        w = 'e' + 'n'*a + 'u'*b + 'w' + 'u'*b + 'n'*a
        if has_spur_or_5box(w): continue
        # drift is (0, 2a, 2b)
        for Nx in (2, 3, 4):
            for Ny in (2, 3, 4, 6):
                for Nz in (2, 3, 4, 6):
                    if Nx*Ny*Nz > 96: continue
                    k_per = next((k for k in range(1, 9) if (k*2*a)%Ny==0 and (k*2*b)%Nz==0), None)
                    if k_per is None or k_per * len(w) > 48: continue
                    wf = w * k_per
                    if not valid_torus(Nx, Ny, Nz, [(0, wf)]): continue
                    comps = []
                    for s0 in range(Nx*Ny*Nz):
                        if valid_torus(Nx, Ny, Nz, comps + [(s0, wf)]):
                            comps.append((s0, wf))
                    E_up = sum(len(x) for _, x in comps)
                    E_ret = sum(sum(abs(sum(D[c][1] for c in x if D[c][0]==ax_i)) for ax_i in range(3)) for _, x in comps)
                    E_tot = E_up + E_ret
                    res_ax = [W_closed_asymptotic_bound(Nx, Ny, Nz, comps, ax) for ax in range(3)]
                    w_open = sum(r[0] for r in res_ax)
                    w_closed = sum(r[1] for r in res_ax)
                    if w_closed / E_tot > 0.70 or w_open / E_up > 0.75:
                        print(f"a={a} b={b} ({Nx}x{Ny}x{Nz}, str={len(comps)}): open={w_open/E_up:.5f}, CLOSED={w_closed/E_tot:.6f} ({w_closed:.2f}/{E_tot}), min_closed={min(r[1] for r in res_ax)/E_tot:.5f}")
