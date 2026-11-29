#!/usr/bin/env python3
"""Independent re-check of the annealed words of all prime knots with a certified polygon of at most 48 edges
(research/out/calib_le10.csv, annealing of all 249 prime knots with at most 10 crossings).
For each word: closed self-avoiding polygon, length, SnapPy identification + Alexander polynomial
(torus knots: Alexander + knot Floer homology), via research/code/run_search.verify.
usage: verify_primes.py MAXLEN OUT.tsv"""
import csv, sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'code')); sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'code'))
import run_search as rs
import latticeknot as lk
maxlen = int(sys.argv[1])
rows = [r for r in csv.DictReader(open(os.path.join(HERE, '..', '..', 'out', 'calib_le10.csv'))) if int(r['best_length']) <= maxlen]
rows.sort(key=lambda r: (int(r['best_length']), r['knot']))
with open(sys.argv[2], 'w') as f:
    f.write('knot\tlength\tliterature\tcheck\tok\tword\n')
    for r in rows:
        w = r['word']
        n = len(w)
        ok, how = rs.verify(w, r['knot']) if n == int(r['best_length']) else (False, 'length mismatch')
        f.write(f"{r['knot']}\t{n}\t{r['literature_bound']}\t{how}\t{ok}\t{w}\n"); f.flush()
        print(r['knot'], n, r['literature_bound'], how, ok, flush=True)
