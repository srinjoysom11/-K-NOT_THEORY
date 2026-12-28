"""Cost of the 1176 crystals of file 20 for both curves: best heights of the all-cut curve (heights_kernel, build it as ./hk) and the all-sharp curve (linear program, no closing). Unit 3L/4. Output cr.txt: word, side, E, fill, C/E, cut, sharp, packing."""
import sys, re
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
    if m_tot == 0:
        # Pure vertical strand + pure vertical return: cost is 0.5*2*(vert_wraps + ext_return_wraps)*S_min = 0!
        return 0.0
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
    # Note: WHAT IF net flux across all strands in comps is ALREADY 0 (e.g. up + down strands in the torus)?
    # Then net_q = abs(sum(W_drift_c[ax] // nz for c in comps))!
    # Wait: if strands can connect to EACH OTHER at the boundary (an UP strand connects directly to a DOWN strand!),
    # then ONLY the UNBALANCED net flux |sum_c q_period_c| needs exterior return sticks!!
    # Let's use net_ext_wraps = abs(sum_c q_period_c) AND net_E_ret = sum_ax abs(sum_c W_drift_c[ax])!!
    # THAT COVERS **BOTH** ZERO-FLUX TORUS PACKINGS (net_E_ret = 0, net_ext_wraps = 0) AND NONZERO-FLUX CRYSTALS CLOSED OPTIMALLY!!
    net_q_ax = abs(sum(sum(D[c][1] for c in wstr if D[c][0] == ax) // nz for _, wstr in comps))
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
        s_coeff = 0.5 * vert_wraps
        res = linprog([0.0]*m_tot + [s_coeff] + [0.5]*nj, A_ub=A.tocsr(), b_ub=B,
                      bounds=[(None,None)]*m_tot + [(0.0,None)] + [(0.0,None)]*nj, method='highs-ds')
        tot += res.fun
    return tot

def raw(N,c):return sum(W_closed_asymptotic_bound(N,N,N,c,a) for a in range(3))
def check_word_inf(w):
    pts = [(0,0,0)]
    for ch in w * 4:
        a, sg = D[ch]; p = list(pts[-1]); p[a] += sg; pts.append(tuple(p))
    if pts[len(w)] == (0,0,0) or len(set(pts)) != len(pts) or has_spur_or_5box(w): return None
    return pts[len(w)]

words = []
def rec(w, hn, hu):
    if 3 <= len(w) <= 8:
        dr = check_word_inf(w)
        if dr is not None: words.append((w, dr))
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


if __name__=='__main__':
    import subprocess
    from multiprocessing import Pool
    CR=[]
    for w,dr in words:
        for N in (3,4):
            k=next((k for k in range(1,7) if all(k*d%N==0 for d in dr)),None)
            if k is None or k*len(w)>28:continue
            wf=w*k
            if not valid_torus(N,N,N,[(0,wf)]):continue
            comps=[]
            for s0 in range(N**3):
                if valid_torus(N,N,N,comps+[(s0,wf)]):comps.append((s0,wf))
            CR.append((w,N,comps))
    print(len(CR),'crystals',flush=True)
    L=[f"{N} {N} {N} 0 "+' '.join(f'{x}' if a==0 else f'{a} {x}' for a,x in c) for _,N,c in CR]
    L=[f"{N} {N} {N} "+' '.join(f'{a} {x}' for a,x in c) for _,N,c in CR]
    n=len(L);H=[]
    ps=[subprocess.Popen(['./hk','0.5','8','15000','1'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) for _ in range(4)]
    from threading import Thread
    R=[None]*4
    def go(k):R[k]=ps[k].communicate('\n'.join(L[k::4])+'\n')[0].strip().split('\n')
    T=[Thread(target=go,args=(k,)) for k in range(4)];[x.start() for x in T];[x.join() for x in T]
    cut={};bad=0
    for k in range(4):
        for i,r in zip(range(k,n,4),R[k]):
            try:cut[i]=float(r.split()[0])
            except:bad+=1
    if any(len(R[k])!=len(L[k::4]) for k in range(4)):print('LINE COUNT MISMATCH',[(len(R[k]),len(L[k::4])) for k in range(4)])
    print('cut failed',bad,flush=True)
    with Pool(4) as p:W=p.starmap(raw,[(N,c) for _,N,c in CR],chunksize=8)
    f=open('cr.txt','w')
    for i,(w,N,c) in enumerate(CR):
        E=sum(len(x) for _,x in c);C=sum(x[j]!=x[j-1] for _,x in c for j in range(len(x)))
        f.write(f"{w} {N} {E} {E/N**3:.3f} {C/E:.3f} {cut.get(i,-1):.4f} {W[i]/E/.75:.4f} {L[i]}\n")
