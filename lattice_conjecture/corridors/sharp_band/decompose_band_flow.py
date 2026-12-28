import sys
sys.path.insert(0, r"C:\Users\Lenovo\.gemini\antigravity\brain\cf1b6d0d-fde0-43c0-8f4b-616d04a7a849\scratch")
from check_W_true_498 import sticks_with_jogs, load_polys
from test_width1_band_theorem import band1_W_single

def decompose_band_maxflow(w):
    """
    For a polygon w, compute across all 3 axes, p in {0,1}, g in {+1,-1}, sg in {+1,-1}:
      1) Single-stick independent flip gain: sum_{j in M_p} max(0, cost(0) - cost(x_j=1 alone))?
         Wait: even better, compute the EXACT Picard s-t cut network (RawPositiveCapacity, SinkResisterCapacity, MaxFlowLoss, NetSave = 4*Save_band)!
    """
    L = len(w)
    C = sum(1 for i in range(L) if w[i] != w[(i+1)%L])
    N1 = sum(1 for i in range(L) if w[i] != w[(i-1)%L] and w[i] != w[(i+1)%L])
    raw_gain_tot = 0.0
    resister_cap_tot = 0.0
    true_4save = 0.0
    unblocked_1step_4save = 0.0
    extreme_plane_4save = 0.0

    for ax in range(3):
        S, tau, _ = sticks_with_jogs(w, ax)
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
        non_jog_zs = [int(round(o['z'])) for o in S if not o['is_jog']]
        z_min, z_max = min(non_jog_zs), max(non_jog_zs)

        for p in (0, 1):
            for g in (1, -1):
                # Baseline H0 cost for sg = +1, -1:
                H0 = [0.0]*m; is_mat = [False]*m
                for j, o in enumerate(S):
                    if not o['is_jog']:
                        kz = int(round(o['z']))
                        mat = ((o['t'] == 0 and (kz + p) % 2 == 0) or (o['t'] == 1 and (kz + p) % 2 == 1))
                        is_mat[j] = mat
                        H0[j] = 0.5*(kz + p) + (0.0 if mat else 0.5*g)
                for j, o in enumerate(S):
                    if o['is_jog']:
                        h1, h2 = sorted((H0[(j-1)%m], H0[(j+1)%m]))
                        k1, k2 = sorted((int(round(S[(j-1)%m]['z'])), int(round(S[(j+1)%m]['z']))))
                        if k2 - k1 == 2: H0[j] = h1 + 0.5
                        else:
                            m1 = 0.5*(k1 + p); cand = h1 + 0.5
                            while cand < m1 + 0.5 - 1e-9: cand += 1.0
                            H0[j] = cand

                # dz = 1 matched crossings in direction of blocking (if g=+1: j blocked by upper b; if g=-1: j blocked by lower a)
                blocked_by = [set() for _ in range(m)]
                for a_i, b_i in all_cons:
                    if is_mat[a_i] and is_mat[b_i] and abs((S[b_i]['z'] - S[a_i]['z']) - 1.0) < 1e-9:
                        if g == 1: blocked_by[a_i].add(b_i)
                        else:      blocked_by[b_i].add(a_i)

                for sg in (1.0, -1.0):
                    c_base = 0.5 * sum(abs(H0[(j+1)%m] - H0[j] - sg*tau[j]) for j in range(m))
                    c_opt  = band1_W_single(S, tau, sg, p, g, all_cons=all_cons)
                    true_4save += (c_base - c_opt)

                    # Compute solo flip delta_cost for each matched stick j:
                    for j in range(m):
                        if not is_mat[j]: continue
                        jp, jn = (j - 1) % m, (j + 1) % m
                        # Check if neither neighbor is jog that would block? No, jog range fits all x_j in [0,1]!
                        old_j = 0.5 * (abs(H0[j] - H0[jp] - sg*tau[jp]) + abs(H0[jn] - H0[j] - sg*tau[j]))
                        nv = H0[j] + g
                        new_j = 0.5 * (abs(nv - H0[jp] - sg*tau[jp]) + abs(H0[jn] - nv - sg*tau[j]))
                        gain = old_j - new_j
                        if gain > 1e-9:
                            raw_gain_tot += gain
                            if not blocked_by[j]:
                                unblocked_1step_4save += gain
                                kz = int(round(S[j]['z']))
                                if (g == 1 and kz == z_max) or (g == -1 and kz == z_min):
                                    extreme_plane_4save += gain
                        elif gain < -1e-9:
                            resister_cap_tot += -gain

    return dict(L=L, C=C, N1=N1, twoC_L=2*C-L, raw_gain=raw_gain_tot, resister=resister_cap_tot,
                flow_loss=raw_gain_tot - true_4save, true_4save=true_4save,
                unblocked_1step=unblocked_1step_4save, extreme_4save=extreme_plane_4save)

if __name__ == '__main__':
    polys = dict(load_polys(r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture\data\min_L_plus_C.txt"))
    samples = [
        ("L=12 unknot", "eeeenuwwwwsd"),
        ("L=14 unknot", "eeneeuswwnwwsd"),
        ("L=16 unknot", "eeennnwussddwwus"),
        ("L=22 unknot", "dsseunednnuusssdennwww"),
        ("3_1",         "wwwdsseennnuusswdddeeuun"),
        ("3_1 flipped", "wnuuessdeeuuwwwdseennddw"),
        ("4_1",         polys["4_1"]),
        ("5_1",         polys["5_1"]),
        ("8_19",        polys["8_19"]),
        ("9_1",         polys["9_1"]),
        ("9_31",        polys["9_31"]),
        ("9_40",        polys["9_40"]),
        ("10_64",       polys["10_64"]),
        ("10_77",       polys["10_77"]),
    ]
    print(f"{'Name':14s} {'2C-L':>5s} {'N1':>3s} | {'RawGain':>7s} {'FlowLoss':>8s} {'4*Save':>7s} | {'1StepSave':>9s} {'ExtrPlane':>9s} | {'4Save-(2C-L)':>12s}")
    for nm, w in samples:
        d = decompose_band_maxflow(w)
        print(f"{nm:14s} {d['twoC_L']:5d} {d['N1']:3d} | {d['raw_gain']:7.2f} {d['flow_loss']:8.2f} {d['true_4save']:7.2f} | {d['unblocked_1step']:9.2f} {d['extreme_4save']:9.2f} | {d['true_4save']-d['twoC_L']:+12.2f}")
