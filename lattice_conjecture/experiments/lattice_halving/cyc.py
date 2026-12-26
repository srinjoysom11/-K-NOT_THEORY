import itertools,sys
from fractions import Fraction as F
import numpy as np
V=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
ax=lambda c:c//2; sg=lambda c:-1 if c&1 else 1
DG=[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]
def turn(a,b,d):
    """projected turn a->b in units of 60 degrees (1/3 half turn), left positive, seen along d"""
    if a==b:return 0
    A,B=V[a],V[b]
    cr=(A[1]*B[2]-A[2]*B[1],A[2]*B[0]-A[0]*B[2],A[0]*B[1]-A[1]*B[0])
    s=1 if sum(x*y for x,y in zip(cr,d))>0 else -1
    sa=sum(x*y for x,y in zip(A,d));sb=sum(x*y for x,y in zip(B,d))
    return s*(2 if sa==sb else 1)
def edgecost(p,e,n):
    """sum over 4 diagonals of cost of edge e, units 1/6"""
    tot=0
    for d in DG:
        s=[sum(x*y for x,y in zip(V[c],d)) for c in(p,e,n)]
        ext=(s[0]!=s[1])+(s[1]!=s[2])
        lam=2-ext; t=abs(turn(p,e,d)+turn(e,n,d))   # half of each turn: unit 60deg/2 = 1/6 half turn
        tot+=max(lam,t)
    return tot
def ok(w):
    if any(w[i]^1==w[i+1] for i in range(len(w)-1)) or any(w[i]^1==w[i+2] for i in range(len(w)-2)):return False
    p=(0,0,0);S={p}
    for c in w:
        p=tuple(x+y for x,y in zip(p,V[c]))
        if p in S:return False
        S.add(p)
    return True
def maxmean(n,wd):   # weight wd (Fraction) for diagonals, 1-wd for axes; per-edge alpha bound
    W=[()]
    for _ in range(n):W=[w+(c,) for w in W for c in range(6) if ok(w+(c,))]
    ix={w:i for i,w in enumerate(W)};U=[];Z=[];C=[]
    den=24*wd.denominator
    for w in W:
        for c in range(6):
            x=w+(c,)
            if x[1:] in ix and ok(x):
                m=n//2
                diag=F(edgecost(*x[m-1:m+2]),24); axis=F(1,6)+(F(1,6) if x[m]!=x[m+1] else 0)
                q=(wd*diag+(1-wd)*axis)*den; assert q.denominator==1
                U.append(ix[w]);Z.append(ix[x[1:]]);C.append(int(q))
    u,v,c=map(lambda a:np.array(a,dtype=np.int64),(U,Z,C))
    def pos(P,Q):
        d=np.zeros(len(W),dtype=np.int64);par=np.full(len(W),-1);cc=c*Q-P
        for it in range(20*len(W)):
            val=d[u]+cc;nd=d.copy();np.maximum.at(nd,v,val);imp=nd>d
            if not imp.any():return None
            h=np.where((val==nd[v])&imp[v])[0];par[v[h]]=h;d=nd
            if it%10==9:
                for s in np.where(imp)[0][:40]:
                    seen={};x=s;path=[]
                    while par[x]>=0 and x not in seen:seen[x]=len(path);path.append(par[x]);x=u[par[x]]
                    if x in seen:
                        q=path[seen[x]:][::-1];return F(int(c[q].sum()),len(q)),''.join('ewnsud'[W[u[e]][0]] for e in q)
    r=(F(0),'');
    while True:
        z=pos(r[0].numerator,r[0].denominator)
        if z is None:break
        r=z
    return r[0]/den,r[1],len(W)
if __name__=='__main__':
    for n in (3,5):
        for wd in (F(1),F(3,4),F(1,2),F(1,4),F(1,8)):
            m,w,k=maxmean(n,wd);print('window',n,'diag weight',wd,'alpha <=',m,'L => Len >=',1/m,float(1/m),w[:30],flush=True)
