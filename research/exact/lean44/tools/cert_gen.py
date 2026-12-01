#!/usr/bin/env python3
"""cert_gen.py -- witness generator for the Fox 7-colouring test of the 5_2 polygon.

For a lattice symmetry f (one of the 48 signed axis permutations of Lean42.Spec.IsSym) and a projection
direction D (Len52.Coloring.colorDirs), this script

  1. forms the image word w' = map f w52 (w52 = the 36-letter 5_2 polygon of Len52/Coloring.lean);
  2. computes the crossings of Len52.Diagram.diagram D w' with the same conventions as the Lean code
     (edge order, pair order of nonAdjPairs, over/under by height, crossing list order, the sorted
     under-passages, arcAt and the Fox rows of foxRows);
  3. computes the solution space of the Fox equations mod 7 (Gaussian elimination) and picks 8
     pairwise distinct arc colourings in it.

Output: a JSON record (stdout, or --out FILE), and with --lean a Lean data block that
lean44/Lean42/CertProto.lean can import as literals.  Lean checks the record: the kernel recomputes
diagram D w' and the Fox rows, so this script is untrusted.

Letters: 0=e(+x) 1=w(-x) 2=n(+y) 3=s(-y) 4=u(+z) 5=d(-z); rev d = d xor 1.

Usage:
  python3 cert_gen.py --sym 0 --dir 0                 # one case, JSON to stdout
  python3 cert_gen.py --sym 17 --dir 3 --lean         # also print Lean literals
  python3 cert_gen.py --all --summary                 # all 48 x 6 cases, timing and counts
"""
import argparse
import itertools
import json
import sys
import time
from fractions import Fraction

P = 7
W52 = "eeennuwwwwssseennwuueedddnnuuswsswdd"
LETTER = {"e": 0, "w": 1, "n": 2, "s": 3, "u": 4, "d": 5}
UNIT = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
COLOR_DIRS = [(7, 13, 31), (-28, -45, 32), (1, -19, 40), (11, -37, 12), (5, 17, 23), (-3, 29, 19)]
W52_LETTERS = [LETTER[c] for c in W52]


def rev(d):
    return d ^ 1


def symmetries():
    """The 48 lattice symmetries as tuples f with f[d] = image direction of d (IsSym f).

    A symmetry is a signed permutation of the three axes: axis k (directions 2k, 2k+1) goes to axis
    perm[k] with sign signs[k] (0 = plus, 1 = minus).  Index 0 is the identity.  Then f(rev d) = rev(f d)
    holds by construction, and symMat f sends the unit step of d to the unit step of f d."""
    out = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((0, 1), repeat=3):
            f = [0] * 6
            for k in range(3):
                img = 2 * perm[k] + signs[k]
                f[2 * k] = img
                f[2 * k + 1] = rev(img)
            out.append(tuple(f))
    return out


def is_sym(f):
    """check IsSym: maps {0..5} into itself, injective, commutes with rev"""
    inj = len(set(f)) == 6
    return inj and all(0 <= v < 6 for v in f) and all(f[rev(d)] == rev(f[d]) for d in range(6))


# ----- the diagram, ported from Len52/Diagram.lean -----

def verts(w):
    v = [(0, 0, 0)]
    for d in w:
        p = v[-1]
        u = UNIT[d]
        v.append((p[0] + u[0], p[1] + u[1], p[2] + u[2]))
    return v


def vset(w):
    return verts(w)[: len(w)]


def proj(D, v):
    return (D[2] * v[0] - D[0] * v[2], D[2] * v[1] - D[1] * v[2])


def height(D, v):
    return D[0] * v[0] + D[1] * v[1] + D[2] * v[2]


def cross2(r, s):
    return r[0] * s[1] - r[1] * s[0]


def dot2(r, s):
    return r[0] * s[0] + r[1] * s[1]


def sub2(p, q):
    return (p[0] - q[0], p[1] - q[1])


def examine(p1, p2, q1, q2, h1, h2, g1, g2, i, j):
    """port of Len52 `examine`: returns None (no meeting), 'bad', or (under, over, X, Y, den)
    where under/over are EPt triples (edge, num, den)"""
    r = sub2(p2, p1)
    s = sub2(q2, q1)
    qp = sub2(q1, p1)
    den0 = cross2(r, s)
    if den0 == 0:
        if cross2(qp, r) != 0:
            return None
        rr = dot2(r, r)
        t0 = dot2(qp, r)
        t1 = dot2(sub2(q2, p1), r)
        lo, hi = min(t0, t1), max(t0, t1)
        if hi < 0 or lo > rr:
            return None
        return "bad"
    sg = 1 if den0 > 0 else -1
    den = den0 * sg
    tn = cross2(qp, s) * sg
    un = cross2(qp, r) * sg
    if tn < 0 or tn > den or un < 0 or un > den:
        return None
    if tn == 0 or tn == den or un == 0 or un == den:
        return "bad"
    hi = h1 * den + tn * (h2 - h1)
    hj = g1 * den + un * (g2 - g1)
    X = p1[0] * den + tn * r[0]
    Y = p1[1] * den + tn * r[1]
    if hi == hj:
        return "bad"
    if hi < hj:
        return ((i, tn, den), (j, un, den), X, Y, den)  # edge i is under
    return ((j, un, den), (i, tn, den), X, Y, den)      # edge j is under


def diagram(D, w):
    """port of Len52 `diagram`: list of crossings (dicts), or None if the projection is not regular"""
    if D[0] == 0 or D[1] == 0 or D[2] == 0:
        return None
    vs = vset(w)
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
        for j in range(n):
            # nonAdjPairs: i < j, j != i+1, not (i = 0 and j = n-1)
            if not (i < j and j != i + 1 and not (i == 0 and j == n - 1)):
                continue
            p1, p2, h1, h2 = ed[i]
            q1, q2, g1, g2 = ed[j]
            res = examine(p1, p2, q1, q2, h1, h2, g1, g2, i, j)
            if res is None:
                continue
            if res == "bad":
                return None
            under, over, X, Y, den = res
            c = {"under": under, "over": over, "X": X, "Y": Y, "den": den}
            if any(c["X"] * d["den"] == d["X"] * c["den"] and c["Y"] * d["den"] == d["Y"] * c["den"]
                   for d in cs):
                return None
            cs.append(c)
    return cs


def ept_lt(p, q):
    """EPt.lt: strict order of positions along the walk"""
    return p[0] < q[0] or (p[0] == q[0] and p[1] * q[2] < q[1] * p[2])


def under_sorted(cs):
    """sorted under-passages (the Lean `underSorted`; keys are distinct for a regular diagram)"""
    return sorted((c["under"] for c in cs), key=lambda p: (p[0], Fraction(p[1], p[2])))


def arc_at(us, p):
    """arc containing a point that is not an under-passage"""
    k = sum(1 for q in us if ept_lt(q, p))
    return (k + len(us) - 1) % len(us)


def fox_rows(cs):
    """Fox equations: row of crossing with under-passage e and over-arc o is 2 x_o - x_{e-1} - x_e"""
    us = under_sorted(cs)
    c = len(cs)
    rows = []
    for cr in cs:
        e = us.index(cr["under"])
        o = arc_at(us, cr["over"])
        row = [0] * c
        row[o] += 2
        row[(e + c - 1) % c] -= 1
        row[e] -= 1
        rows.append(row)
    return rows


# ----- linear algebra mod 7 -----

def nullspace_mod_p(R, c, p=P):
    """basis of {x in F_p^c : R x = 0}, by reduced row echelon form"""
    M = [[v % p for v in row] for row in R]
    pivots = []
    r = 0
    for col in range(c):
        piv = None
        for i in range(r, len(M)):
            if M[i][col] % p:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][col], p - 2, p)
        M[r] = [(v * inv) % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][col]:
                f = M[i][col]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        pivots.append(col)
        r += 1
    basis = []
    for fc in [col for col in range(c) if col not in pivots]:
        v = [0] * c
        v[fc] = 1
        for idx, pc in enumerate(pivots):
            v[pc] = (-M[idx][fc]) % p
        basis.append(v)
    return basis


def colourings_mod_p(R, c, count=8, p=P):
    """(nullity, 'count' pairwise distinct solutions, all solutions of R x = 0 mod p counted by p^nullity)"""
    basis = nullspace_mod_p(R, c, p)
    for v in basis:
        assert all(sum(a * b for a, b in zip(row, v)) % p == 0 for row in R)
    k = len(basis)
    sols = []
    if k >= 1:
        for coeffs in itertools.product(range(p), repeat=k):
            x = [0] * c
            for a, b in zip(coeffs, basis):
                for t in range(c):
                    x[t] = (x[t] + a * b[t]) % p
            sols.append(x)
            if len(sols) == count:
                break
    else:
        sols = [[0] * c]
    return k, sols


def run_case(sym_index, dir_index, f_list=None):
    f = symmetries()[sym_index]
    assert is_sym(f)
    D = COLOR_DIRS[dir_index]
    w = [f[d] for d in W52_LETTERS]
    t0 = time.time()
    cs = diagram(D, w)
    if cs is None:
        return {"sym": sym_index, "dir": dir_index, "error": "diagram is not regular"}
    R = fox_rows(cs)
    c = len(cs)
    k, sols = colourings_mod_p(R, c, 8)
    dt = time.time() - t0
    return {
        "sym_index": sym_index,
        "sym": list(f),
        "dir_index": dir_index,
        "D": list(D),
        "word_letters": w,
        "word": "".join("ewnsud"[d] for d in w),
        "crossings": c,
        "nullity": k,
        "total_colourings": P ** k,
        "witnesses": sols,
        "distinct_witnesses": len({tuple(x) for x in sols}),
        "seconds": round(dt, 4),
    }


def lean_block(rec):
    """Lean literals for the record (see CertProto.lean)"""
    def lst(x):
        return "[" + ", ".join(str(v) for v in x) + "]"
    D = rec["D"]
    lines = [
        f"def wordCase : List Nat := {lst(rec['word_letters'])}",
        f"def dirCase : V3 := ⟨{D[0]}, {D[1]}, {D[2]}⟩",
        "def witnessCase : List (List Nat) := [" + ", ".join(lst(x) for x in rec["witnesses"]) + "]",
    ]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sym", type=int, default=0)
    ap.add_argument("--dir", type=int, default=0)
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--summary", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--out", type=str, default=None)
    a = ap.parse_args()
    if a.all:
        tot = 0.0
        counts = {}
        bad = []
        for s in range(48):
            for d in range(6):
                rec = run_case(s, d)
                if "error" in rec:
                    bad.append((s, d, rec["error"]))
                    continue
                tot += rec["seconds"]
                counts[rec["total_colourings"]] = counts.get(rec["total_colourings"], 0) + 1
                if rec["distinct_witnesses"] != 8:
                    bad.append((s, d, "fewer than 8 witnesses"))
        print(json.dumps({"cases": 288, "colouring_count_histogram": counts,
                          "python_seconds_total": round(tot, 2), "problems": bad}, indent=1))
        return
    rec = run_case(a.sym, a.dir)
    if a.out:
        with open(a.out, "w") as fh:
            json.dump(rec, fh, indent=1)
    if a.summary or a.lean:
        print(f"sym {a.sym} dir {a.dir}: word {rec.get('word')} crossings {rec.get('crossings')} "
              f"colourings {rec.get('total_colourings')} witnesses {rec.get('distinct_witnesses')}",
              file=sys.stderr)
    if a.lean:
        print(lean_block(rec))
    if not a.out and not a.lean:
        json.dump(rec, sys.stdout, indent=1)
        print()


if __name__ == "__main__":
    main()
