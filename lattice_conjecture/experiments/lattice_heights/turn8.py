import itertools,sys
import numpy as np
from fractions import Fraction as Fr
n=int(sys.argv[1]);LOAD=int(sys.argv[2]) if len(sys.argv)>2 else 6
ax=lambda c:c//2; sg=lambda c:-1 if c&1 else 1
def q(a,b,A): return 0 if a==b else (1 if ax(a)==(A+1)%3 else -1)*sg(a)*sg(b)
def rel(w,i,A,to):
    """angle (units 1/4) of the piece at vertex i (edges w[i-1],w[i]) relative to edge 'to' = 0: w[i-1], 1: w[i]"""
    p,a,b,r=w[i-2],w[i-1],w[i],w[i+1]
    if a!=b: return q(a,b,A)*(1 if to==0 else -1)
    if p!=a and r!=a and p==r and ax(p)!=A: return -q(p,a,A)      # isolated straight vertex in a staircase
    return 0
def T(w,i,A):
    a,b,c=w[i-1],w[i],w[i+1]
    if ax(b)!=A:
        if ax(a)==A or ax(c)==A:return 0
        return abs(rel(w,i+1,A,0)-rel(w,i,A,1))
    if ax(a)==A or ax(c)==A:return 0
    p,r=w[i-2],w[i+2]
    if ax(a)==ax(c) and a!=c:return 0
    t=(q(p,a,A) if ax(p)!=A else 0)+(q(c,r,A) if ax(r)!=A else 0)+2*q(a,c,A)
    return max(0,abs(t)-2)
def load(w,i):
    """corner vertex between w[i-1],w[i]: pays LOAD per side if the next corner along one side is an opposite turn in the same plane (or beyond the window)"""
    a,b=w[i-1],w[i]
    if a==b:return 0
    j=i+1
    while j<len(w) and w[j]==b:j+=1
    if j==len(w) or w[j]==a:return 2*LOAD
    j=i-2
    while j>=0 and w[j]==a:j-=1
    if j<0 or w[j]==b:return 2*LOAD
    return 0
def ok(w):
    if any(w[i]^1==w[i+1] for i in range(len(w)-1)) or any(w[i]^1==w[i+2] for i in range(len(w)-2)):return False
    p=[0,0,0];S={(0,0,0)}
    for c in w:
        p[ax(c)]+=sg(c);t=tuple(p)
        if t in S:return False
        S.add(t)
    return True
W=[w for w in itertools.product(range(6),repeat=n) if ok(w)] if n<7 else None
if W is None:
    W=[()]
    for _ in range(n):W=[w+(c,) for w in W for c in range(6) if ok(w+(c,))]
idx={w:i for i,w in enumerate(W)};m=(n+1)//2;U=[];V=[];C=[]
for w in W:
    for c in range(6):
        x=w+(c,)
        if x[1:] in idx and ok(x):U.append(idx[w]);V.append(idx[x[1:]]);C.append(12*sum(T(x,m,A) for A in range(3))+load(x,m))
u,v,c=map(np.array,(U,V,C));print('states',len(W),'steps',len(C),flush=True)
def cyc(lam):
    d=np.zeros(len(W));par=np.full(len(W),-1)
    for it in range(len(W)+5):
        val=d[u]+c-lam;nd=d.copy();np.maximum.at(nd,v,val);imp=nd>d+1e-9
        if not imp.any():return None
        h=np.where((val>=nd[v]-1e-9)&imp[v])[0];par[v[h]]=h;d=nd
        if it%15==14:
            for s in np.where(imp)[0][:80]:
                seen={};x=s;path=[]
                while par[x]>=0 and x not in seen:seen[x]=len(path);path.append(par[x]);x=u[par[x]]
                if x in seen:
                    P=path[seen[x]:][::-1];return Fr(int(sum(c[e] for e in P)),len(P)),''.join('ewnsud'[W[u[e]][m]] for e in P),[int(c[e]) for e in P]
def cert(P,Q):
    d=np.zeros(len(W),dtype=np.int64);cc=c.astype(np.int64)*Q-P
    for _ in range(len(W)+2):
        nd=d.copy();np.maximum.at(nd,v,d[u]+cc)
        if (nd==d).all():return bool((d[v]>=d[u]+cc).all())
        d=nd
    return False
lam=1.0;last=None
while True:
    r=cyc(lam)
    if r is None:break
    last=r;lam=float(r[0])+1e-7;print('  cycle mean',float(r[0])/48,r[1],r[2],flush=True)
b=last[0];tot=Fr(1,2)+b/48
print('load',LOAD,'max mean',float(b/48),'exact:',cert(b.numerator,b.denominator),'=> Len >=',3/tot,'a =',float(3/tot))
