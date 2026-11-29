#!/usr/bin/env python3
"""Check annealed connected sums: closed self-avoiding polygon, and Alexander polynomial equal to the product of
the Alexander polynomials of the two summands (necessary only; the certificate is seed + annealing chain).
usage: verify_composites.py IN_SEEDS OUT_BATCH OUT.csv"""
import sys, os, csv
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'code')); sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'code'))
import spherogram, latticeknot as lk
from alexander import alexander
def mul(a, b):
    o = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): o[i+j] += x*y
    return o
def norm(p):
    p = list(p)
    if p and p[0] < 0: p = [-x for x in p]
    return p
rows = []
for line in open(sys.argv[2]):
    name, sl, bl, chain, word = line.split()
    a, b = name.split('#'); b = b.lstrip('-')
    pa = alexander(spherogram.Link(a).PD_code()); pb = alexander(spherogram.Link(b).PD_code())
    want = norm(mul(pa, pb))
    v = lk.word_to_vertices(word)
    ok_poly = lk.is_lattice_polygon([v])
    got = norm(alexander(lk.pd_code([v])))
    rows.append([name, int(sl), int(bl), ok_poly, got == want, chain, word])
rows.sort(key=lambda r: (r[2], r[0]))
with open(sys.argv[3], 'w', newline='') as f:
    w = csv.writer(f); w.writerow(['knot', 'seed_length', 'best_length', 'polygon_ok', 'alexander_ok', 'chain_round:seed', 'word']); w.writerows(rows)
for r in rows: print(r[:5])
