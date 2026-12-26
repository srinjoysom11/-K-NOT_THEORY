# T = extra cost beyond E/2 on each axis after cutting corners. Exact max mean per edge over bi-infinite words.
import itertools, sys
from fractions import Fraction as F
ax=lambda c:c//2; sg=lambda c:-1 if c%2 else 1
def q(a,b,h):  # quarter turn sign a->b, right-handed (h,k)
    return (1 if ax(a)==h else -1)*sg(a)*sg(b)
def excess(w,i,A):
    """charge located at edge i of window w, axis A, in quarter half-turn units /4. Joints are charged to their first vertical edge or to the in-plane edge."""
    h=(A+1)%3; a,b,c=w[i-1],w[i],w[i+1]
    if ax(b)!=A:
        if ax(a)==A or ax(c)==A: return 0            # handled at vertical joints
        t=0                                             # in-plane edge: turn from vertex item to vertex item
        if a!=b: t+=q(a,b,h)
        if b!=c: t+=q(b,c,h)
        return abs(t)                                   # units of 1/4
    # vertical edge: only l=1 can give excess
    if ax(a)==A or ax(c)==A: return 0
    p,n=w[i-2],w[i+2]; t=0
    if ax(p)!=A and p!=a: t+=q(p,a,h)                   # item before is a diagonal at vertex (p,a)
    if ax(n)!=A and n!=c: t+=q(c,n,h)
    if ax(a)==ax(c):
        if a!=c: return 0
        r=[0]
    else: r=[2*q(a,c,h)]
    return max(0,min(abs(t+x) for x in r)-2)
def ok(w):
    if any(w[i]^1==w[i+1] for i in range(len(w)-1)): return False
    if any(w[i]^1==w[i+2] for i in range(len(w)-2)): return False   # -2 move: not shortest
    p=(0,0,0);S={p}
    for c in w:
        p=list(p);p[ax(c)]+=sg(c);p=tuple(p)
        if p in S:return False
        S.add(p)
    return True
SA,ZA=int(sys.argv[2]),12-int(sys.argv[2])   # split of a 1/4 (=12) conflict between straight and Z edge
SH=dict(S=int(sys.argv[2]),Z=12-int(sys.argv[2]),C=max(0,(12-2*int(sys.argv[2]))/2),U=0)
def load(w,i):
    a,b,c=w[i-1],w[i],w[i+1]; tot=0
    for A in range(3):
        if ax(b)==A or ax(a)==A or ax(c)==A: continue
        typ='S' if a==b==c else 'Z' if a==c else 'U' if a==c^1 else 'C' if (a==b or b==c) else 'Z' 
        if a!=b and b!=c and a!=c: typ='U'
        tot+=2*max(SH[typ],6 if typ=='Z' else 0)
    return tot
n=int(sys.argv[1])
W=[w for w in itertools.product(range(6),repeat=n) if ok(w)]; idx={w:i for i,w in enumerate(W)}
m=n//2; E=[]
for w in W:
    for c in range(6):
        x=w+(c,)
        if x[1:] in idx and ok(x): E.append((idx[w],idx[x[1:]],12*sum(excess(x,m,A) for A in range(3))+load(x,m)))
print('states',len(W),'edges',len(E))
# test: is max mean <= lam (units 1/4)? Bellman-Ford potentials
import numpy as np
u=np.array([e[0] for e in E]);v=np.array([e[1] for e in E]);c=np.array([e[2] for e in E],float)
def bounded(lam):
    d=np.zeros(len(W))
    for it in range(len(W)+5):
        nd=d.copy();np.maximum.at(nd,v,d[u]+c-lam)
        if np.allclose(nd,d):return True,nd.max()-0
        d=nd
        if d.max()>400:return False,None
    return None,None
def cyc(lam):
    d=np.zeros(len(W));par=np.full(len(W),-1)
    for it in range(len(W)+5):
        val=d[u]+c-lam; nd=d.copy(); np.maximum.at(nd,v,val)
        imp=nd>d+1e-9
        if not imp.any(): return None
        hit=np.where((val>=nd[v]-1e-9)&imp[v])[0]; par[v[hit]]=hit; d=nd
        if it%20==19:
            for s in np.where(imp)[0][:50]:
                seen={};x=s;path=[]
                while x>=0 and par[x]>=0 and x not in seen: seen[x]=len(path);path.append(par[x]);x=u[par[x]]
                if x in seen:
                    P=path[seen[x]:][::-1]; return sum(c[e] for e in P)/len(P),''.join('ewnsud'[W[u[e]][m]] for e in P),[float(c[e]) for e in P]

# exact: scale by 2, integer potentials; find least integer/rational lam=P/Q by cycle values
from fractions import Fraction as Fr
c2=np.array([round(2*x) for x in c],dtype=np.int64)
def feasible(P,Q):   # no cycle with mean > P/Q (units 1/96)
    d=np.zeros(len(W),dtype=np.int64); cc=c2*Q-P
    for it in range(len(W)+2):
        nd=d.copy();np.maximum.at(nd,v,d[u]+cc)
        if (nd==d).all():
            assert (d[v]>=d[u]+cc).all(); return True
        d=nd
    return False
lam=1.0
while True:
    r=cyc(lam)
    if r is None:break
    last=r;lam=r[0]+1e-7
f=Fr(sum(int(round(2*x)) for x in last[2]),len(last[2])) if False else None
best=Fr(last[0]).limit_denominator(60)*2
print('shares',SH,'max mean',float(best)/96,'exact certificate:',feasible(best.numerator,best.denominator),' 3a <=',Fr(1,2)+best/96,'L  => Len >=',3/(Fr(1,2)+best/96),'a =',float(3/(Fr(1,2)+best/96)),'worst',last[1])
