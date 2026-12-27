"""max mean cycle over windows. args: R files... (value=max charge of the middle edge). canonical under cube symmetries and reversal"""
import sys,itertools,numpy as np
R=int(sys.argv[1]);W=2*R+1;V=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
G=[]
for p in itertools.permutations(range(3)):
    for s in itertools.product((1,-1),repeat=3):
        G.append([V.index(tuple(s[i]*v[p[i]] for i in range(3))) for v in V])
G=np.array(G);pw=6**np.arange(W)
D={}
rows=[];vals=[]
for f in sys.argv[2:]:
    for l in open(f):
        w,v=l.split();rows.append([ord(c)-48 for c in w]);vals.append(float(v))
A=np.array(rows);v=np.array(vals);codes=[]
for g in G:
    B=g[A];codes.append(B@pw);codes.append((B[:,::-1]^1)@pw)
val=np.full(6**W,-1.);
for c in codes:np.maximum.at(val,c,v)
n=6**(W-1);idx=np.nonzero(val>=0)[0];src=idx%n;dst=idx//6;c=val[idx]/.75
print('windows seen (all orientations)',len(idx),'raw',len(rows))
def test(lam):
    p=np.zeros(n)
    for it in range(400):
        q=p.copy();np.maximum.at(q,dst,p[src]+c-lam)
        if np.allclose(q,p,atol=1e-9):return False,p
        p=q
        if p.max()>60:return True,p
    return True,p
lo,hi=.5,3.
while hi-lo>1e-3:
    m=(lo+hi)/2;a,_=test(m)
    if a:lo=m
    else:hi=m
print('max mean ratio ~',round(hi,4))
lam=lo;p=np.zeros(n);pre=np.zeros(n,int)
for it in range(400):
    x=p[src]+c-lam;o=np.lexsort((x,dst));d=dst[o];last=np.r_[d[1:]!=d[:-1],True];d=d[last];e=o[last];b=x[e]>p[d]+1e-12;p[d[b]]=x[e][b];pre[d[b]]=e[b]
u=int(p.argmax());S=[]
for _ in range(60):e=pre[u];S.append((int(idx[e]//pw[R]%6),round(float(c[e]),3)));u=src[e]
S=S[::-1];print(''.join('ewnsud'[a] for a,_ in S));print([b for _,b in S][-24:])
