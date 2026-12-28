# Summarize breadth runs. usage: python3 analyze_breadth.py <outdir> <prefix>
import sys, glob, collections
d, pre = sys.argv[1], sys.argv[2]
runs = []
for f in glob.glob(f'{d}/{pre}*_runs.csv'):
    for l in open(f):
        p = l.strip().split(',')
        if len(p) < 10: continue
        runs.append(dict(name=p[0], L0=int(p[1]), seed=int(p[2]), admL=int(p[3]), admE=int(p[4]),
                         cap=int(p[5]), allE=int(p[6]), T1=int(p[7]), acc=int(p[8]), iters=int(p[9])))
print('runs', len(runs), 'distinct knots', len({r['name'] for r in runs}))
adm = [r for r in runs if r['admE'] > 0]
print('admissible runs with E16 > 0 (violations of T):', len(adm))
t1 = [r for r in runs if r['T1'] > 0]
print('one-view (T1) admissible E1 > 0 runs:', len(t1))
print('max admissible E16 over runs:', max(r['admE'] for r in runs), ' (excess = E16/16)')
print('max non-admissible E16 over runs:', max(r['allE'] for r in runs), '(out of scope: contains a forbidden pattern)')
print('max admissible T1 value (E1 in units of 1/4):', max(r['T1'] for r in runs))
best = {}
for r in runs:
    if r['name'] not in best or r['admE'] > best[r['name']]['admE']: best[r['name']] = r
print('knots with admissible excess > 0:', sum(1 for r in best.values() if r['admE'] > 0))
print('top 10 knots by max admissible E16:')
for r in sorted(best.values(), key=lambda r: -r['admE'])[:10]:
    print('  ', r['name'], 'L0', r['L0'], 'maxE16', r['admE'], 'L', r['admL'])
perlen = collections.defaultdict(lambda: -10**9)
for f in glob.glob(f'{d}/{pre}*_perlen.csv'):
    for l in open(f):
        n, L0, L, e = l.strip().split(',')
        perlen[int(L)] = max(perlen[int(L)], int(e))
print('per length: max admissible E16 (negative = below bound)')
print(' '.join(f'{L}:{perlen[L]}' for L in sorted(perlen)))
