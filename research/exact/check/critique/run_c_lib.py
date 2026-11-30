import random, sys, time, warnings
warnings.filterwarnings("ignore")
from latk import *

def W(s): return [LET.index(c) for c in s]

def fox_from_pd(PD, p=7):
    if not PD: return p
    # union-find over edge labels: over strand edges j,l same arc
    par = {}
    def f(x):
        par.setdefault(x, x)
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for X in PD:
        for e in X: f(e)
    for X in PD:
        a, b = f(X[1]), f(X[3])
        if a != b: par[a] = b
    roots = sorted({f(e) for X in PD for e in X})
    idx = {r: i for i, r in enumerate(roots)}
    rows = []
    for X in PD:
        row = [0]*len(roots)
        row[idx[f(X[1])]] += 2
        row[idx[f(X[0])]] -= 1
        row[idx[f(X[2])]] -= 1
        rows.append([x % p for x in row])
    return p ** (len(roots) - rank_mod(rows, p))

# word <-> vertex list moves (BFACF)
def verts(w): return vset(w)[:-1]
def word_of(vs):
    n = len(vs); out = []
    for i in range(n):
        a, b = vs[i], vs[(i+1) % n]
        d = (b[0]-a[0], b[1]-a[1], b[2]-a[2])
        out.append(UNIT.index(d))
    return out

def random_move(w, rng):
    vs = verts(w); n = len(vs); S = set(vs)
    t = rng.random()
    i = rng.randrange(n)
    if t < 0.5:  # flip
        a, b, c = vs[i-1], vs[i], vs[(i+1) % n]
        da = (b[0]-a[0], b[1]-a[1], b[2]-a[2]); db = (c[0]-b[0], c[1]-b[1], c[2]-b[2])
        if axis(UNIT.index(da)) == axis(UNIT.index(db)): return None
        v2 = (a[0]+db[0], a[1]+db[1], a[2]+db[2])
        if v2 in S: return None
        nv = vs[:]; nv[i] = v2
        return word_of(nv)
    if t < 0.8 and n < 60:  # +2
        a, b = vs[i], vs[(i+1) % n]
        d = (b[0]-a[0], b[1]-a[1], b[2]-a[2]); ax = axis(UNIT.index(d))
        e = UNIT[rng.choice([k for k in range(6) if axis(k) != ax])]
        a2 = (a[0]+e[0], a[1]+e[1], a[2]+e[2]); b2 = (b[0]+e[0], b[1]+e[1], b[2]+e[2])
        if a2 in S or b2 in S: return None
        nv = vs[:i+1] + [a2, b2] + vs[i+1:]
        return word_of(nv)
    # -2 : U-turn removal
    if n <= 6: return None
    for k in range(n):
        j = (i+k) % n
        w0, w1, w2 = w[j], w[(j+1) % n], w[(j+2) % n]
        if w2 == rev(w0) and axis(w1) != axis(w0):
            nv = [v for idx, v in enumerate(vs) if idx not in ((j+1) % n, (j+2) % n)]
            return word_of(nv)
    return None

def rotate_to_start(w):
    return w  # not needed

