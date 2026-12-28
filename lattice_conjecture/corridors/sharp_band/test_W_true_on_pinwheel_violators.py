import os, glob, random, math, time
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

REPO = r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture"
D = dict(e=(0,1), w=(0,-1), n=(1,1), s=(1,-1), u=(2,1), d=(2,-1))
INV = {'e':'w','w':'e','n':'s','s':'n','u':'d','d':'u'}
LT = 'ewnsud'
DX = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]

# 1. Find all packing files in corridors/ (violators_204.txt, at_limit_25.txt, survivors.txt, stuck_45.txt, etc.)
packing_files = []
for root, dirs, files in os.walk(os.path.join(REPO, "corridors")):
    for fn in files:
        if any(k in fn for k in ("violator", "at_limit", "survivor", "stuck", "seed", "jam")):
            if fn.endswith(".txt"):
                packing_files.append(os.path.join(root, fn))
print("Found packing files:", [os.path.relpath(p, REPO) for p in packing_files])

def W_closed_torus_packing_with_jogs(Nx, Ny, Nz, comps, ax, ZMAX_MULT=2):
    """Exact periodic torus W_ax WITH reversal jog sticks AND net-flux exterior L1 return closure!"""
    N = (Nx, Ny, Nz)
    h, k = [(1,2),(2,0),(0,1)][ax]
    nz = N[ax]
    all_sticks = []; all_joints = []; vert_wraps = 0
    for s0, wstr in comps:
        L = len(wstr); st = [D[c] for c in wstr]
        if all(a == ax for a, _ in st):
            vert_wraps += abs(sum(sg for _, sg in st)) // nz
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
        W_drift = [P[-1][i] - P[0][i] for i in range(3)]
        raw = []; brk = True
        for i, (a, sg) in enumerate(st_rot):
            p, q = P[i], P[i+1]
            if a != ax:
                t = 0 if a == h else 1
                if raw and not brk and raw[-1]['t'] == t and raw[-1]['s'] == sg:
                    raw[-1]['q'] = q
                else:
                    raw.append(dict(t=t, s=sg, p=p[:], q=q[:], z=float(p[ax]), is_jog=False))
                brk = False
            else:
                brk = True
        m0 = len(raw)
        if m0 == 0: continue
        # Insert reversal jog sticks!
        comp_sticks = []; comp_taus = []
        for j in range(m0):
            a = raw[j]; b = raw[(j+1)%m0]
            b_p = [b['p'][i] + (W_drift[i] if j+1 == m0 else 0) for i in range(3)]
            b_z = b['z'] + (W_drift[ax] if j+1 == m0 else 0)
            comp_sticks.append(a)
            if a['t'] == b['t']:
                if a['s'] == b['s']:
                    comp_taus.append(0.0)
                else:
                    jt = 1 - a['t']
                    jog = dict(t=jt, s=1, p=a['q'][:], q=a['q'][:], z=0.5*(a['z'] + b_z), is_jog=True)
                    comp_taus.append(0.5)
                    comp_sticks.append(jog)
                    comp_taus.append(0.5)
            else:
                comp_taus.append(0.5 * (a['s']*b['s'] if a['t'] == 0 else -a['s']*b['s']))
        m = len(comp_sticks); base = len(all_sticks); q_st = []
        for idx_o, o in enumerate(comp_sticks):
            qs = int(math.floor(o['z'] / nz))
            q_st.append(qs); o['z_can'] = o['z'] - qs * nz
            c_ax = h if o['t'] == 0 else k; e_ax = k if o['t'] == 0 else h
            lo, hi = sorted((o['p'][c_ax], o['q'][c_ax])); line = o['p'][e_ax] % N[e_ax]
            o['pts_2d'] = {((u % N[c_ax], line) if o['t'] == 0 else (line, u % N[c_ax])) for u in range(lo, hi + 1)}
            o['cid'] = base; o['local_j'] = idx_o; o['m_comp'] = m
        all_sticks.extend(comp_sticks)
        q_period = W_drift[ax] // nz
        for j in range(m):
            jn = (j + 1) % m
            qw = (q_st[jn] + (q_period if j + 1 == m else 0)) - q_st[j]
            all_joints.append((base + j, base + jn, qw, comp_taus[j]))

    m_tot = len(all_sticks); nj = len(all_joints)
    if m_tot == 0: return 0.0
    cons = []
    S0 = [(i, o) for i, o in enumerate(all_sticks) if o['t'] == 0]
    S1 = [(j, o) for j, o in enumerate(all_sticks) if o['t'] == 1]
    for i, a in S0:
        for j, b in S1:
            if a['pts_2d'].isdisjoint(b['pts_2d']): continue
            for dm in range(-ZMAX_MULT, ZMAX_MULT + 1):
                # Exclude consecutive sticks on same component in same period wrap!
                if a['cid'] == b['cid'] and dm == 0 and a['m_comp'] > 2:
                    dj = (a['local_j'] - b['local_j']) % a['m_comp']
                    if dj in (1, a['m_comp'] - 1): continue
                dz = (b['z_can'] + dm * nz) - a['z_can']
                if 0 < dz <= ZMAX_MULT * nz: cons.append((i, j, dm))
                elif 0 < -dz <= ZMAX_MULT * nz: cons.append((j, i, -dm))
    cons = list(set(cons)); off = [0.5 * o['t'] for o in all_sticks]; idx_S = m_tot
    net_q_ax = abs(sum(sum(D[c][1] for c in wstr if D[c][0] == ax) // nz for _, wstr in comps))
    tot = 0.0
    for sg in (1.0, -1.0):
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
        A = coo_matrix((V, (R, C)), shape=(r, m_tot + 1 + nj)).tocsr()
        s_coeff = 0.5 * (vert_wraps + net_q_ax)
        res = linprog([0.0]*m_tot + [s_coeff] + [0.5]*nj, A_ub=A, b_ub=B,
                      bounds=[(None,None)]*m_tot + [(0.0,None)] + [(0.0,None)]*nj, method='highs-ds')
        assert res.status == 0
        tot += res.fun
    return tot

def parse_packing_line(line):
    toks = line.strip().split()
    if len(toks) < 5: return None
    try:
        Nx, Ny, Nz = int(toks[0]), int(toks[1]), int(toks[2])
    except ValueError:
        return None
    comps = []
    i = 3
    while i + 1 < len(toks):
        try:
            s0 = int(toks[i])
        except ValueError:
            break
        w = toks[i+1]
        if not set(w) <= set('ewnsud'): break
        comps.append((s0, w))
        i += 2
    return (Nx, Ny, Nz, comps) if comps else None

for pf in sorted(packing_files):
    rel = os.path.relpath(pf, REPO)
    with open(pf) as f:
        lines = f.readlines()
    if len(lines) > 1200:
        print(f"[{rel}] skipping large file ({len(lines)} lines)", flush=True)
        continue
    n_p = 0; max_sr_open = 0.0; max_sr_closed = 0.0; max_mr_closed = 0.0
    n_over_closed = 0; worst_line = None
    for line in lines:
            if len(line) > 800 or 'skew' in rel: continue
            parsed = parse_packing_line(line)
            if not parsed: continue
            Nx, Ny, Nz, comps = parsed
            if Nx * Ny * Nz > 512: continue
            E_up = sum(len(w) for _, w in comps)
            net_dr = [sum(sum(D[c][1] for c in w if D[c][0]==a) for _, w in comps) for a in range(3)]
            E_tot = E_up + sum(abs(x) for x in net_dr)
            ws = [W_closed_torus_packing_with_jogs(Nx, Ny, Nz, comps, a) for a in range(3)]
            sr_c = sum(ws) / E_tot
            mr_c = min(ws) / E_tot
            n_p += 1
            if sr_c > 0.75 + 1e-7:
                n_over_closed += 1
            if sr_c > max_sr_closed:
                max_sr_closed = sr_c; worst_line = (round(sr_c, 5), round(mr_c, 5), E_up, E_tot, [round(x,2) for x in ws], line.strip()[:70])
            if mr_c > max_mr_closed:
                max_mr_closed = mr_c
    if n_p > 0:
        print(f"[{rel}] ({n_p} packings): over_0.75={n_over_closed}, max_sumW/E_tot={max_sr_closed:.5f}, max_minW/E_tot={max_mr_closed:.5f}")
        if worst_line:
            print(f"   worst: {worst_line}")
