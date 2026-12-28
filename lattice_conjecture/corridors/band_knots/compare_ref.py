# Compare C++ exact integer costs (band_check output) with the Python reference (ref_band1_copy.py).
# usage: python3 compare_ref.py <band_check_output> <ref_json>
import sys, json
from fractions import Fraction
out_path, ref_path = sys.argv[1], sys.argv[2]
ref = json.load(open(ref_path))
rows = [l.split() for l in open(out_path) if l.strip()]
assert len(rows) == len(ref), (len(rows), len(ref))
bad = 0; maxdiff = 0.0
for row, (name, L, res) in zip(rows, ref):
    assert row[0] == name and int(row[1]) == L, (row[0], name)
    assert row[2] == '1', ('C++ not evaluable', name)
    C = list(map(int, row[3:]))
    for ax in range(3):
        c = C[ax*8:(ax+1)*8]           # order: sgi, par, gi
        mean = Fraction(sum(c), 16)
        cp = min(c[0:4]); cm = min(c[4:8])
        best = Fraction(cp + cm, 4)
        dm = abs(float(mean) - res[ax][0]); db = abs(float(best) - res[ax][1])
        maxdiff = max(maxdiff, dm, db)
        if dm > 1e-9 or db > 1e-9:
            bad += 1
            if bad <= 5: print('MISMATCH', name, ax, float(mean), res[ax][0], float(best), res[ax][1])
print(f'compared {len(ref)} polygons x 3 views; mismatches = {bad}; max abs diff = {maxdiff}')
