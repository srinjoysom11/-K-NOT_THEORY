# optimistic cap: payments at a straight joint (e[3]==e[4]) are scaled by k/4 (as if only k of its 4 sides are used, on average)
import sys,contextlib,io,numpy as np
import cell_lp as e1
from cell_lp import *
import sharp_lp_pairs as s5,sharp_lp as s4
from scipy.sparse import csr_matrix
K,r=int(sys.argv[1]),int(sys.argv[2]);mode=sys.argv[3]
e1.build=(lambda K,r:s5.build(K,r)) if mode=='pair' else (lambda K,r:s4.build(K,r,True)) if mode=='step1' else e1.build
KK=[4.];of=e1.feat
class W: pass
import scipy.sparse as sp
real=e1.csr_matrix
def cm(a,**k):
    M=real(a,**k)
    if W.first:
        W.first=False
        st=np.array([e[3]==e[4] for e in W.g.E]);M=sp.diags(np.where(st,KK[0]/4,1.)).dot(M).tocsr()
    return M
def feat(g,r):
    W.g=g;W.first=False;x=of(g,r);W.arm=True;return x
def build(K,r,b=e1.build):
    x=b(K,r);W.first=True;return x      # the next csr_matrix call builds P
e1.csr_matrix=cm;e1.feat=feat;e1.build=build
for k in map(float,sys.argv[4].split(',')):
    KK[0]=k;W.first=False;buf=io.StringIO()
    with contextlib.redirect_stdout(buf):x=e1.run(K,r)
    print(mode,'K',K,'r',r,'sides',k,[l for l in buf.getvalue().split('\n') if 'slope' in l or 'nfeas' in l or 'imit' in l],flush=True)
