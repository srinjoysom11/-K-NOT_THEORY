import sys, os, collections
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..")
sys.path.insert(0, R); sys.path.insert(0, os.path.join(R, 'check'))
import identify_rigorous as ir
from alexander import alexander
from witness40 import f_poly
g = collections.Counter(); ex = {}
for w in open(sys.argv[1]).read().split():
    n, pd = ir.best_diagram(w)
    a = tuple(ir.canonical(alexander(pd)))
    f = f_poly(pd)
    fs = ' '.join(f'{c:+d}A^{e}' for e, c in sorted(f.items()) if c)
    k = (n, a, fs); g[k] += 1; ex.setdefault(k, w)
for k, c in g.most_common():
    print(c, k[0], list(k[1]), k[2], ex[k], sep='\t')
