import random, sys, time, warnings
warnings.filterwarnings("ignore")
from latk import *
import spherogram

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

DIRS = [(7,13,31),(-28,-45,32),(1,-19,40),(11,-37,12),(5,17,23),(-3,29,19),(1,-1,4),(2,3,5),(3,-5,7)]
starts = {
 'unknot': W("eunewdsd"[:0] or "enws"),
 'trefoil': W("eeeuuswwdnneeesswwnuwwdd"),
 '5_2': W("eeennuwwwwssseennwuueedddnnuuswsswdd"),
}
for k,v in starts.items(): assert is_polygon(v), k
rng = random.Random(12345)
tot = bad = 0; mism_dir = 0; mism_sph = 0; reg = 0; nonreg = 0; sph_checked = 0
t0 = time.time()
for name, w0 in starts.items():
    w = w0[:]
    seen = {}
    for step in range(60000):
        nw = random_move(w, rng)
        if nw is None: continue
        if not is_polygon(nw): 
            print("INVALID polygon after move", name); bad += 1; continue
        w = nw
        if step % 40 != 0: continue
        counts = []
        for D in rng.sample(DIRS, 4):
            cs = diagram(D, w)
            if cs is None: nonreg += 1; continue
            reg += 1
            counts.append((D, fox_count(cs), len(cs)))
        tot += 1
        vals = {c[1] for c in counts}
        if len(vals) > 1:
            mism_dir += 1; print("DIRECTION MISMATCH", name, ''.join(LET[a] for a in w), counts)
        if counts and sph_checked < 150 and counts[0][2] <= 26:
            D = counts[0][0]; cs = diagram(D, w)
            PD = pd_code(cs, len(w), D, w)
            try:
                L = spherogram.Link(PD)
                if len(L.link_components) != 1: print("components", len(L.link_components))
                L.simplify('global')
                PD2 = L.PD_code()
                f2 = fox_from_pd([list(x) for x in PD2])
                sph_checked += 1
                if f2 != counts[0][1]:
                    mism_sph += 1; print("SPHEROGRAM MISMATCH", name, counts[0], f2)
            except Exception as ex:
                print("spherogram error", ex)
    print(name, "done", time.time()-t0, flush=True)
print("polygons sampled", tot, "regular diagrams", reg, "irregular", nonreg, "dir mismatches", mism_dir, "spherogram checks", sph_checked, "sph mismatches", mism_sph, "invalid", bad)
