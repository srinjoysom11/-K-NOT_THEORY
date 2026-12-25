#!/usr/bin/env python3
"""Is there ONE offset vector `o` serving all four phases? Exhaustive search over the order of the joints on each
face (ties included) for one view. Conditions are relaxed (joint regions and coinciding joints are not checked),
so "no offset found" is a sound negative up to the finite set of magnitudes tried."""
import importlib.util, itertools, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('d', os.path.join(here, 'doubles_test.py'))
d = importlib.util.module_from_spec(sp); sp.loader.exec_module(d)

def mids(cur):
    P, out = cur.P, []
    for j in range(P.N):
        for k in range(j + 1, P.N):
            if P.site[P.pieces[j]] != P.site[P.pieces[k]]:
                continue
            r = d.seg_cross(cur.F[j - 1], cur.F[j], cur.F[k - 1], cur.F[k])
            if r is None or r == 'overlap':
                continue
            t, v = r
            if min(t, 1 - t) < 1e-6 or min(v, 1 - v) < 1e-6:
                continue
            out.append(((j, t, cur.D[j]), (k, v, cur.D[k])))
    return out

def ties_ok(cur):
    """joints that sit at the same point: every pair of points of the two joint intervals is a double point"""
    P, N = cur.P, cur.P.N
    for j in range(N):
        for k in range(j + 1, N):
            if abs(cur.F[j] - cur.F[k]) > 1e-12:
                continue
            for i in range(4):
                for sg in (1, -1):
                    ends = []
                    for q in (j, k):
                        # the two ends of the joint: end of piece q, start of piece q+1; h and z are linear between
                        ends.append([(P.M[P.pieces[q]], cur.height(q, cur.vt[q], sg, (2 * i + 1) / 8),
                                      P.zout[P.pieces[q]]),
                                     (P.M[P.pieces[(q + 1) % N]],
                                      cur.height((q + 1) % N, cur.vt[q], sg, (2 * i + 1) / 8),
                                      P.zin[P.pieces[(q + 1) % N]])])
                    for _, ha, za in ends[0]:
                        for _, hb, zb in ends[1]:
                            if not (za - zb) * (ha - hb) > 0:
                                return False
    return True

def lifts(cur, i):
    P, c, total = cur.P, (2 * i + 1) / 8, 0
    pts = mids(cur)
    for sg in (1, -1):
        W, data = set(), []
        for (j, x, dx), (k, y, dy) in pts:
            zx, zy = P.M[P.pieces[j]], P.M[P.pieces[k]]
            hx, hy = cur.height(j, dx, sg, c), cur.height(k, dy, sg, c)
            data.append(((j, round(x, 9)), (k, round(y, 9)), zx - zy, hx - hy))
            if not (zx - zy) * (hx - hy) > 0:
                if zx == zy:
                    return 10 ** 9
                W.add(data[-1][0] if zx > zy else data[-1][1])
        for a, b, dz, dh in data:
            la, lb = a in W, b in W
            if not ((dz * dh > 0 and not la and not lb) or (la and not lb and dz > 0 and -dh < 1)
                    or (lb and not la and dz < 0 and dh < 1)):
                return 10 ** 9
        total += len(W)
    return total

def search(w, seeds=2, verbose=True):
    P = d.Poly(w)
    cost4 = 0
    for states in P.chains():
        if P.behind(states[0]) or P.ahead(states[-1]):
            continue
        tab = P.cost_data(states)
        cost4 += sum(all(c[(sg, n)] for c in tab) for sg in (1, -1) for n in range(1, 5))
    faces = {}
    for j in range(P.N):
        m = d.mid(P, P.pieces[j])
        faces.setdefault((m.real, m.imag), []).append(j)
    multi = [js for js in faces.values() if len(js) > 1]
    choices = [list(itertools.product(range(-(len(js) // 2), len(js) // 2 + 1), repeat=len(js) - 1)) for js in multi]
    total = 1
    for c in choices:
        total *= len(c)
    print('cost4 =', cost4, ' faces with several joints:', len(multi), ' sign patterns:', total)
    best, bestpat = 10 ** 9, None
    for seed in range(seeds):
        rng = random.Random(seed)
        base = [rng.uniform(-.004, .004) for _ in range(P.N)]
        for pat in itertools.product(*choices):
            o = base[:]
            for js, p in zip(multi, pat):
                for j, v in zip(js[1:], p):
                    o[j] = base[js[0]] + v * .0015 * (1 + .1 * rng.random() if v else 0)
            cur = d.Curve(P, o, d.Bumps(1e-6, 0.002, steps=2))
            if not ties_ok(cur):
                continue
            tot = 0
            for i in range(4):
                tot += lifts(cur, i)
                if tot >= best:
                    break
            if tot < best:
                best, bestpat = tot, pat
    print('least number of lifts over four phases with one o:', best if best < 10 ** 9 else 'no admissible o')
    if verbose and bestpat is not None:
        print('pattern', [(js, p) for js, p in zip(multi, bestpat)])
    return best, cost4

if __name__ == '__main__':
    word = sys.argv[1] if len(sys.argv) > 1 else 'dnnwwwwsseeenuuwwdddennuusssee'
    search([d.LET.index(c) for c in word])
