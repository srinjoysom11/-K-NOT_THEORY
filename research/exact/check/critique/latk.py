"""Independent port of the paper's diagram / Fox-colouring model (Len52/Diagram.lean) and helpers.
Letters: 0=e(+x) 1=w(-x) 2=n(+y) 3=s(-y) 4=u(+z) 5=d(-z)."""
import random
from fractions import Fraction

UNIT = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
LET = 'ewnsud'


def rev(a):
    return a ^ 1


def axis(a):
    return a >> 1


def vset(w):
    v = [(0, 0, 0)]
    for a in w:
        u = UNIT[a]
        p = v[-1]
        v.append((p[0] + u[0], p[1] + u[1], p[2] + u[2]))
    return v  # n+1 points, last = first if closed


def is_polygon(w):
    n = len(w)
    if n < 4:
        return False
    v = vset(w)
    return v[-1] == (0, 0, 0) and len(set(v[:-1])) == n


def proj(D, p):
    return (D[2] * p[0] - D[0] * p[2], D[2] * p[1] - D[1] * p[2])


def height(D, p):
    return D[0] * p[0] + D[1] * p[1] + D[2] * p[2]


def cross2(r, s):
    return r[0] * s[1] - r[1] * s[0]


def dot2(r, s):
    return r[0] * s[0] + r[1] * s[1]


def sub2(p, q):
    return (p[0] - q[0], p[1] - q[1])


def examine(i, j, p1, p2, q1, q2, h1, h2, g1, g2):
    r = sub2(p2, p1)
    s = sub2(q2, q1)
    qp = sub2(q1, p1)
    den0 = cross2(r, s)
    if den0 == 0:
        if cross2(qp, r) != 0:
            return ('none',)
        rr = dot2(r, r)
        t0 = dot2(qp, r)
        t1 = dot2(sub2(q2, p1), r)
        lo, hi = min(t0, t1), max(t0, t1)
        if hi < 0 or lo > rr:
            return ('none',)
        return ('bad',)
    sg = 1 if den0 > 0 else -1
    den = den0 * sg
    tn = cross2(qp, s) * sg
    un = cross2(qp, r) * sg
    if tn < 0 or tn > den or un < 0 or un > den:
        return ('none',)
    if tn == 0 or tn == den or un == 0 or un == den:
        return ('bad',)
    hi = h1 * den + tn * (h2 - h1)
    hj = g1 * den + un * (g2 - g1)
    X = p1[0] * den + tn * r[0]
    Y = p1[1] * den + tn * r[1]
    if hi == hj:
        return ('bad',)
    if hi < hj:
        return ('cross', (i, tn, den), (j, un, den), X, Y, den, 'iU')
    return ('cross', (j, un, den), (i, tn, den), X, Y, den, 'jU')


def diagram(D, w):
    """returns list of crossings (under, over, X, Y, den, over_dir_cross_under_sign) or None"""
    if D[0] == 0 or D[1] == 0 or D[2] == 0:
        return None
    vs = vset(w)[:-1]
    n = len(vs)
    ed = []
    for i in range(n):
        a, b = vs[i], vs[(i + 1) % n]
        ed.append((proj(D, a), proj(D, b), height(D, a), height(D, b)))
    for i in range(n):
        p1, p2, _, _ = ed[i]
        q1, q2, _, _ = ed[(i + 1) % n]
        r, s = sub2(p2, p1), sub2(q2, q1)
        if r == (0, 0) or (cross2(r, s) == 0 and dot2(r, s) <= 0):
            return None
    cs = []
    for i in range(n):
        for j in range(i + 1, n):
            if j == i + 1 or (i == 0 and j == n - 1):
                continue
            p1, p2, h1, h2 = ed[i]
            q1, q2, g1, g2 = ed[j]
            res = examine(i, j, p1, p2, q1, q2, h1, h2, g1, g2)
            if res[0] == 'none':
                continue
            if res[0] == 'bad':
                return None
            _, under, over, X, Y, den, which = res
            # sign of cross2(over dir, under dir)
            if which == 'iU':
                ud = sub2(p2, p1); od = sub2(q2, q1)
            else:
                ud = sub2(q2, q1); od = sub2(p2, p1)
            sgn = 1 if cross2(od, ud) > 0 else -1
            c = (under, over, X, Y, den, sgn)
            for d in cs:
                if c[2] * d[4] == d[2] * c[4] and c[3] * d[4] == d[3] * c[4]:
                    return None
            cs.append(c)
    return cs


def lt(p, q):
    return p[0] < q[0] or (p[0] == q[0] and p[1] * q[2] < q[1] * p[2])


def arcs_data(cs):
    """returns c, list of (in_arc, out_arc, over_arc) per crossing as in foxRows"""
    import functools
    us = sorted([c[0] for c in cs], key=functools.cmp_to_key(lambda p, q: -1 if lt(p, q) else (1 if lt(q, p) else 0)))
    c = len(cs)
    out = []
    for cr in cs:
        e = us.index(cr[0])
        k = sum(1 for q in us if lt(q, cr[1]))
        o = (k + c - 1) % c
        out.append(((e + c - 1) % c, e, o, cr))
    return c, out


def rank_mod(M, p):
    M = [row[:] for row in M]
    rk = 0
    ncol = len(M[0]) if M else 0
    for col in range(ncol):
        piv = None
        for r in range(rk, len(M)):
            if M[r][col] % p:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][col], -1, p)
        M[rk] = [(x * inv) % p for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][col] % p:
                f = M[r][col]
                M[r] = [(a - f * b) % p for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk


def fox_log7(cs, p=7):
    """number of p-colourings = p**(c - rank) ; returns (c, rank)"""
    c, data = arcs_data(cs)
    if c == 0:
        return 0, 0
    rows = []
    for (a_in, a_out, o, _) in data:
        row = [0] * c
        row[o] += 2
        row[a_in] -= 1
        row[a_out] -= 1
        rows.append([x % p for x in row])
    return c, rank_mod(rows, p)


def fox_count(cs, p=7):
    c, rk = fox_log7(cs, p)
    if c == 0:
        return p
    return p ** (c - rk)


def pd_code(cs, n, D, w):
    """PD code (paper's convention): edges numbered along the walk, edge 1 begins at first passage after v0"""
    # passages: (position key, crossing idx, 'U'/'O')
    import functools
    pas = []
    for idx, cr in enumerate(cs):
        pas.append((cr[0], idx, 'U'))
        pas.append((cr[1], idx, 'O'))
    pas.sort(key=functools.cmp_to_key(lambda a, b: -1 if lt(a[0], b[0]) else (1 if lt(b[0], a[0]) else 0)))
    m = len(pas)  # 2c
    lab_in = {}
    lab_out = {}
    for t, (pos, idx, kind) in enumerate(pas):
        lab_in[(idx, kind)] = t if t >= 1 else m
        lab_out[(idx, kind)] = t + 1
    X = []
    for idx, cr in enumerate(cs):
        i = lab_in[(idx, 'U')]
        k = lab_out[(idx, 'U')]
        # over direction relative to under direction: sign = cross2(over, under) -> sgn
        sgn = cr[5]
        # cross2(over, under) > 0  <=> cross2(under, over) < 0 : over goes north->south in frame where under=+x
        if sgn > 0:
            # over x under > 0 means under x over <0: over goes from north to south: in=north=l, out=south=j
            j = lab_out[(idx, 'O')]
            l = lab_in[(idx, 'O')]
        else:
            j = lab_in[(idx, 'O')]
            l = lab_out[(idx, 'O')]
        X.append([i, j, k, l])
    return X
