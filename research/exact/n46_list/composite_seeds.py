#!/usr/bin/env python3
"""Seeds for connected sums of two prime knots with at most 9 crossings in total
(A#B and A#mirror(B), A, B among the prime knots with at most 6 crossings, 3_1 with 3_1..6_3).
Writes one 'name word' line per sum. The seed is a connected sum by construction and BFACF moves
keep the knot type, so seed + annealing run is the certificate (SKILL rule 1).
usage: composite_seeds.py OUT.txt"""
import sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'code')); sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'code'))
import spherogram
import seeds as sd

PRIMES = {'3_1': 3, '4_1': 4, '5_1': 5, '5_2': 5, '6_1': 6, '6_2': 6, '6_3': 6}
names = list(PRIMES)
out = []
for i, a in enumerate(names):
    for b in names[i:]:
        if PRIMES[a] + PRIMES[b] > 9:
            continue
        for mir in (False, True):
            A = spherogram.Link(a)
            B = spherogram.Link(b)
            if mir:
                B = B.mirror()
            if a == b and not mir:
                tag = f'{a}#{b}'
            else:
                tag = f'{a}#{"-" if mir else ""}{b}'
            out.append((tag, sd.link_to_word(A.connected_sum(B))))
with open(sys.argv[1], 'w') as f:
    for t, w in out:
        f.write(f'{t} {w}\n')
print(len(out), 'seeds')
