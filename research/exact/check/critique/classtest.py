import sys, itertools, time
from latk import *

def W(s): return [LET.index(c) for c in s]
def S(w): return ''.join(LET[a] for a in w)

def word_of(vs):
    n = len(vs); out = []
    for i in range(n):
        a, b = vs[i], vs[(i+1) % n]
        out.append(UNIT.index((b[0]-a[0], b[1]-a[1], b[2]-a[2])))
    return out

def key(p): return (p[2], p[1], p[0])

def canon(w):
    vs = vset(w)[:-1]; n = len(vs)
    i0 = min(range(n), key=lambda i: key(vs[i]))
    w2 = w[i0:] + w[:i0]
    if not (w2[0] < (w2[-1] ^ 1)):
        # reverse: rev(w_{n-1})...rev(w_0)
        w2 = [a ^ 1 for a in reversed(w2)]
    return tuple(w2)

def flips(w):
    vs = vset(list(w))[:-1]; n = len(vs); Sv = set(vs)
    res = []
    for i in range(n):
        a, b, c = vs[i-1], vs[i], vs[(i+1) % n]
        da = (b[0]-a[0], b[1]-a[1], b[2]-a[2]); db = (c[0]-b[0], c[1]-b[1], c[2]-b[2])
        if axis(UNIT.index(da)) == axis(UNIT.index(db)): continue
        v2 = (a[0]+db[0], a[1]+db[1], a[2]+db[2])
        if v2 in Sv: continue
        nv = vs[:]; nv[i] = v2
        res.append(canon(word_of(nv)))
    return res

def closure(w0):
    start = canon(w0); seen = {start}; stack = [start]
    while stack:
        w = stack.pop()
        for u in flips(w):
            if u not in seen:
                seen.add(u); stack.append(u)
    return seen

SYMS = []
for perm in itertools.permutations(range(3)):
    for signs in itertools.product([1, -1], repeat=3):
        m = {}
        for a in range(6):
            k, s = axis(a), (1 if a % 2 == 0 else -1)
            k2, s2 = perm[k], s * signs[k]
            m[a] = 2 * k2 + (0 if s2 == 1 else 1)
        SYMS.append((perm, m))

def counts(w):
    c = [0, 0, 0]
    for a in w: c[axis(a)] += 1
    return c  # cx, cy, cz

def psi(w):
    vs = vset(list(w))[:-1]
    zm = min(v[2] for v in vs); ym = min(v[1] for v in vs)
    return sum(v[2]-zm for v in vs), sum(v[1]-ym for v in vs)

# DMON checks from the paper's definitions
def dmon_all(w):
    w = list(w); n = len(w)
    vs = vset(w)
    if n < 4 or vs[-1] != (0,0,0) or len(set(vs[:-1])) != n: return 'D1/2'
    if any(not (key(v) > (0,0,0)) for v in vs[1:n]): return 'D3'
    if not (w[0] < (w[-1] ^ 1)): return 'D4'
    c = counts(w)
    if not (c[2] <= c[1] <= c[0]): return 'D5'
    V = set(vs[:n])
    for i in range(n):
        a = w[i]
        for k in range(1, n-1):
            s = w[(i+k) % n]
            if axis(s) == axis(a): break
            e = w[(i+k+1) % n]
            if e == (a ^ 1):
                ok = False
                for j in range(2, k+1):
                    p = vs[(i+j) % n]
                    q = (p[0]-UNIT[a][0], p[1]-UNIT[a][1], p[2]-UNIT[a][2])
                    if q in V: ok = True; break
                if not ok: return 'D6'
    for i in range(1, n):
        p, q = w[i-1], w[i]
        hp, hq = axis(p) != 2, axis(q) != 2
        pat = (p == 4 and hq) or (hp and q == 5) or (p == 2 and q in (0, 1)) or (p in (0, 1) and q == 3)
        if pat:
            t = (vs[i-1][0]+UNIT[q][0], vs[i-1][1]+UNIT[q][1], vs[i-1][2]+UNIT[q][2])
            if t not in V: return 'D7'
    return 'pass'

def run(name, s):
    t0 = time.time()
    w0 = W(s); assert is_polygon(w0)
    cl = closure(w0)
    c0 = counts(w0)
    allW = set()
    for P in cl:
        for perm, m in SYMS:
            w2 = [m[a] for a in P]
            c2 = counts(w2)
            if c2[2] <= c2[1] <= c2[0]:
                allW.add(canon(w2))
    best = min(psi(w) for w in allW)
    arg = [w for w in allW if psi(w) == best]
    res = [dmon_all(w) for w in arg]
    print(f"{name}: n={len(w0)} counts(x,y,z)={c0} flip-class={len(cl)} |W|={len(allW)} min(psiZ,psiY)={best} argmins={len(arg)} DMON results={set(res)}  ({time.time()-t0:.1f}s)", flush=True)
    return arg, res

if __name__ == '__main__':
    run('3_1', 'eeeuunwwdsseeennwwsuwwdd')
    run('4_1', 'eennuwwwsseeunnnddssueuuwwddds')
    run('5_1', 'eeeuunwwsswdwnneesseeennwwsuuwwddd')
    run('5_2', open('/home/user/-K-NOT_THEORY/research/exact/out/upper_5_2_len36.txt').read().split()[0])
