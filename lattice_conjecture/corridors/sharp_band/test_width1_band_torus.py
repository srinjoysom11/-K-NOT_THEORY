import os, math
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

REPO = r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture"
D = dict(e=(0,1), w=(0,-1), n=(1,1), s=(1,-1), u=(2,1), d=(2,-1))

def band1_torus_ax(Nx, Ny, Nz, comps, ax):
    """Exact Width-1 Band I_{p,g}(z) optimum on 2Nx x 2Ny x 2Nz torus (fixed slope 1/2 per level!)."""
    MX, MY, MZ = 2*Nx, 2*Ny, 2*Nz
    N = (MX, MY, MZ)
    h, k = [(1,2),(2,0),(0,1)][ax]
    nz = N[ax]
    S_per = 0.5 * nz

    visited_starts = set(); lifted_comps = []
    for s0, wstr in comps:
        bx, by, bz = s0 // (Ny*Nz), (s0 // Nz) % Ny, s0 % Nz
        for ix in range(2):
            for iy in range(2):
                for iz in range(2):
                    st_pt = (bx + ix*Nx, by + iy*Ny, bz + iz*Nz)
                    if st_pt in visited_starts: continue
                    cx, cy, cz = st_pt; full_w = []
                    for _ in range(8):
                        visited_starts.add((cx, cy, cz))
                        full_w.append(wstr)
                        for ch in wstr:
                            a, sg = D[ch]
                            if a == 0: cx = (cx + sg) % MX
                            elif a == 1: cy = (cy + sg) % MY
                            else: cz = (cz + sg) % MZ
                        if (cx, cy, cz) == st_pt: break
                    lifted_comps.append((st_pt, ''.join(full_w)))

    all_S = []; all_J = []; pure_vert_cost = 0.0
    for st_pt, wstr in lifted_comps:
        L = len(wstr); st = [D[c] for c in wstr]
        if all(a == ax for a, _ in st):
            pure_vert_cost += 0.5 * L
            continue
        if len({a for a, _ in st}) == 1:
            a0, sg0 = st[0]; cx, cy, cz = st_pt; P = [[cx, cy, cz]]
            for a, sg in st:
                q = P[-1][:]; q[a] += sg; P.append(q)
            t = 0 if a0 == h else 1
            o = dict(t=t, s=sg0, p=P[0][:], q=P[-1][:], z=float(P[0][ax]), is_jog=False)
            qs = int(math.floor(o['z'] / nz)); o['z_can'] = o['z'] - qs * nz
            c_ax = h if t == 0 else k; e_ax = k if t == 0 else h
            lo, hi = sorted((o['p'][c_ax], o['q'][c_ax])); line = o['p'][e_ax] % N[e_ax]
            o['pts_2d'] = {((u % N[c_ax], line) if t == 0 else (line, u % N[c_ax])) for u in range(lo, hi + 1)}
            o['cid'] = len(all_S); o['local_j'] = 0; o['m_comp'] = 1
            all_S.append(o)
            continue
        r = next(i for i in range(L) if st[i][0] != st[i-1][0])
        cx, cy, cz = st_pt
        for i in range(r):
            a, sg = st[i]
            if a == 0: cx = (cx + sg) % MX
            elif a == 1: cy = (cy + sg) % MY
            else: cz = (cz + sg) % MZ
        st_rot = st[r:] + st[:r]
        P = [[cx, cy, cz]]
        for a, sg in st_rot:
            q = P[-1][:]; q[a] += sg; P.append(q)
        W_dr = [P[-1][i] - P[0][i] for i in range(3)]
        raw = []; brk = True
        for i, (a, sg) in enumerate(st_rot):
            p, q = P[i], P[i+1]
            if a != ax:
                t = 0 if a == h else 1
                if raw and not brk and raw[-1]['t'] == t and raw[-1]['s'] == sg:
                    raw[-1]['q'] = q[:]
                else:
                    raw.append(dict(t=t, s=sg, p=p[:], q=q[:], z=float(p[ax]), is_jog=False))
                brk = False
            else: brk = True
        m0 = len(raw); comp_S = []; comp_tau = []
        for j in range(m0):
            a = raw[j]; b = raw[(j+1)%m0]
            b_z = b['z'] + (W_dr[ax] if j+1 == m0 else 0.0)
            comp_S.append(a)
            if a['t'] == b['t']:
                if a['s'] == b['s']: comp_tau.append(0.0)
                else:
                    jt = 1 - a['t']
                    jog = dict(t=jt, s=1, p=a['q'][:], q=a['q'][:], z=0.5*(a['z'] + b_z), is_jog=True, k1=min(a['z'],b_z), k2=max(a['z'],b_z))
                    comp_tau.append(0.5); comp_S.append(jog); comp_tau.append(0.5)
            else:
                comp_tau.append(0.5 * (a['s']*b['s'] if a['t'] == 0 else -a['s']*b['s']))
        m = len(comp_S); base = len(all_S); q_st = []
        for idx_o, o in enumerate(comp_S):
            qs = int(math.floor(o['z'] / nz)); q_st.append(qs); o['z_can'] = o['z'] - qs * nz
            if o['is_jog']:
                o['k1_can'] = o['k1'] - qs * nz; o['k2_can'] = o['k2'] - qs * nz
            c_ax = h if o['t'] == 0 else k; e_ax = k if o['t'] == 0 else h
            lo, hi = sorted((o['p'][c_ax], o['q'][c_ax])); line = o['p'][e_ax] % N[e_ax]
            o['pts_2d'] = {((u % N[c_ax], line) if o['t'] == 0 else (line, u % N[c_ax])) for u in range(lo, hi + 1)}
            o['cid'] = base; o['local_j'] = idx_o; o['m_comp'] = m
        all_S.extend(comp_S)
        q_per = W_dr[ax] // nz
        for j in range(m):
            jn = (j + 1) % m
            qw = (q_st[jn] + (q_per if j + 1 == m else 0)) - q_st[j]
            all_J.append((base + j, base + jn, qw, comp_tau[j]))

    m_tot = len(all_S); nj = len(all_J)
    if m_tot == 0: return pure_vert_cost / 8.0, pure_vert_cost / 8.0
    # Note: ONLY dz = 1 crossings (and jog crossings if any) even matter in I_{p,g}(z), include all dz <= nz for 100% safety verification!
    cons = []
    S0 = [(i, o) for i, o in enumerate(all_S) if o['t'] == 0]
    S1 = [(j, o) for j, o in enumerate(all_S) if o['t'] == 1]
    for i, a in S0:
        for j, b in S1:
            if a['pts_2d'].isdisjoint(b['pts_2d']): continue
            for dm in (-1, 0, 1):
                if a['cid'] == b['cid'] and dm == 0 and a['m_comp'] > 2:
                    if (a['local_j'] - b['local_j']) % a['m_comp'] in (1, a['m_comp'] - 1): continue
                dz = (b['z_can'] + dm * nz) - a['z_can']
                if 0 < dz <= nz: cons.append((i, j, dm))
                elif 0 < -dz <= nz: cons.append((j, i, -dm))
    cons = list(set(cons))

    def solve_pg(sg_tau, p, g):
        lo_H = [0.0]*m_tot; hi_H = [0.0]*m_tot
        for j, o in enumerate(all_S):
            if not o['is_jog']:
                kz = int(round(o['z_can']))
                mat = ((o['t'] == 0 and (kz + p) % 2 == 0) or (o['t'] == 1 and (kz + p) % 2 == 1))
                if mat: lo_H[j], hi_H[j] = sorted((0.5*(kz + p), 0.5*(kz + p) + g))
                else:   lo_H[j] = hi_H[j] = 0.5*(kz + p + g)
            else:
                k1, k2 = int(round(o['k1_can'])), int(round(o['k2_can']))
                t_par = 1 - o['t']
                max_b = max((max(0.5*(kz+p), 0.5*(kz+p)+g) if ((t_par==0 and (kz+p)%2==0) or (t_par==1 and (kz+p)%2==1)) else 0.5*(kz+p+g)) for kz in (k1-1, k1-2))
                min_a = min((min(0.5*(kz+p), 0.5*(kz+p)+g) if ((t_par==0 and (kz+p)%2==0) or (t_par==1 and (kz+p)%2==1)) else 0.5*(kz+p+g)) for kz in (k2+1, k2+2))
                lo_H[j], hi_H[j] = max_b + 0.5, min_a - 0.5
        R, C, V, B = [], [], [], []; r = 0
        def add(cs, bv):
            nonlocal r
            for ci, vi in cs: R.append(r); C.append(ci); V.append(vi)
            B.append(bv); r += 1
        for j_idx, (u, v, qw, tau) in enumerate(all_J):
            rhs = sg_tau * tau - qw * S_per
            if u != v:
                add([(v, 1.0), (u, -1.0), (m_tot + j_idx, -1.0)], rhs)
                add([(v, -1.0), (u, 1.0), (m_tot + j_idx, -1.0)], -rhs)
            else:
                add([(m_tot + j_idx, -1.0)], -abs(rhs))
        for (a_i, b_i, dm) in cons:
            add([(a_i, 1.0), (b_i, -1.0)], dm * S_per - 0.5)
        A = coo_matrix((V, (R, C)), shape=(r, m_tot + nj)).tocsr()
        res = linprog([0.0]*m_tot + [0.5]*nj, A_ub=A, b_ub=B,
                      bounds=[(lo_H[i], hi_H[i]) for i in range(m_tot)] + [(0.0, None)]*nj, method='highs-ds')
        assert res.status == 0, res.message
        return res.fun

    vp = [solve_pg(+1.0, p, g) for p in (0,1) for g in (1,-1)]
    vm = [solve_pg(-1.0, p, g) for p in (0,1) for g in (1,-1)]
    mean4 = (pure_vert_cost + 0.25*(sum(vp) + sum(vm))) / 8.0
    best4 = (pure_vert_cost + min(vp) + min(vm)) / 8.0
    return mean4, best4

if __name__ == '__main__':
    cases = [
        ("Pinwheel A line 1 (E=44)", 4, 4, 4, [(0,"eeddwwwdde"),(1,"ennwnn"),(3,"esswss"),(4,"eddwdd"),(8,"eeddwwwdde"),(12,"euuwuu")]),
        ("Pinwheel A line 11 (E=44)", 4, 4, 4, [(0,"eeddwwwnneeeddwwwsse"),(1,"enuwusesuwun"),(4,"ednwndedswsd")]),
        ("J25 jammed (E=25)", 3, 3, 3, [(0,"uwwdswuuwsddssuwsddswu"),(3,"uuu")]),
        ("J34 jammed (E=34)", 4, 3, 3, [(0,"nnuneddndenuesseu"),(4,"wndnnwdsddswuuwsd")]),
        ("No-rev violator (E=11)", 2, 2, 3, [(0,"enddneuu"),(3,"uuu")]),
        ("eeuunn (E=18)", 3, 3, 3, [(0,"eeuunneeuunneeuunn")]),
    ]
    for name, Nx, Ny, Nz, comps in cases:
        E = sum(len(w) for _, w in comps)
        res = [band1_torus_ax(Nx, Ny, Nz, comps, a) for a in range(3)]
        sm = sum(r[0] for r in res); sb = sum(r[1] for r in res)
        print(f"{name:27s}: MEAN4={sm:5.2f} ({sm/E:.4f} E, sl={3*E/sm:.3f}) | BEST4={sb:5.2f} ({sb/E:.4f} E, sl={3*E/sb:.3f})")

    p204 = os.path.join(REPO, "corridors", "pinwheel", "violators_204.txt")
    max_m = 0.0; max_b = 0.0; n_over_m = 0; n_over_b = 0
    with open(p204) as f:
        for line in f:
            toks = line.split()
            if len(toks) < 5: continue
            Nx, Ny, Nz = map(int, toks[:3])
            comps = [(int(toks[i]), toks[i+1]) for i in range(3, len(toks), 2)]
            E = sum(len(w) for _, w in comps)
            res = [band1_torus_ax(Nx, Ny, Nz, comps, a) for a in range(3)]
            sm = sum(r[0] for r in res); sb = sum(r[1] for r in res)
            max_m = max(max_m, sm / E); max_b = max(max_b, sb / E)
            if sm / E > 0.75 + 1e-7: n_over_m += 1
            if sb / E > 0.75 + 1e-7: n_over_b += 1
    print(f"ALL 204 violators_204.txt: MEAN4 over_0.75={n_over_m} max={max_m:.5f} (sl={3/max_m:.4f}) | BEST4 over_0.75={n_over_b} max={max_b:.5f} (sl={3/max_b:.4f})")
