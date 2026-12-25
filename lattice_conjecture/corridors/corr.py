"""corridor curves: point on the common side of consecutive cells, offset in a grid; min-plus over a periodic word"""
from core import *
import math
def setgrid(k):
    global O;O=[j/(2*k) for j in range(-k,k+1)]      # offsets in [-1/2,1/2]
setgrid(2)
def rot(w,r):return w[r:]+w[:r]
def periodic_ok(w,rep=3):
    x=w*rep
    n=len(w)
    for m in range(3,8):
        for i in range(n):
            y=(w*(m//n+2))[i:i+m]
            if any(y[j]^1==y[j+1] for j in range(m-1)) or any(y[j]^1==y[j+2] for j in range(m-2)) or boxbad(y):return False
    p=(0,0,0);s={p}
    d=(0,0,0)
    for c in w:d=add(d,V[c])
    if d==(0,0,0):return False
    x=w*(4+12//n)
    for c in x:
        p=add(p,V[c])
        if p in s:return False
        s.add(p)
    return True
SY=[]
for pm in itertools.permutations(range(3)):
    for sg in itertools.product((0,1),repeat=3):SY.append([2*pm[c//2]+((c&1)^sg[c//2]) for c in range(6)])
def canon(w):
    n=len(w);r=w[::-1];r=tuple(c^1 for c in r);b=None
    for x in(w,r):
        for i in range(n):
            y=rot(x,i)
            m={};z=[]
            for c in y:
                a=c>>1
                if a not in m:m[a]=(len(m),c&1)
                z.append(2*m[a][0]+((c&1)^m[a][1]))
            z=tuple(z)
            if b is None or z<b:b=z
    return b
def cycwords(n):
    out=set()
    def go(w):
        if len(w)==n:
            c=canon(w)
            if c not in out and periodic_ok(c) and not any(n%d==0 and c==c[:d]*(n//d) for d in range(1,n)):out.add(c)
            return
        for c in range(6):
            if w and w[-1]^1==c:continue
            if len(w)>1 and w[-2]^1==c:continue
            y=w+(c,)
            if len(y)>1 and len(set(x>>1 for x in y))==1 or True:
                # canonical start: first axis 0 +, first new axis is 1 + ...
                seen=[]
                ok=True
                for q in y:
                    a=q>>1
                    if a not in seen:
                        if a!=len(seen) or q&1:ok=False;break
                        seen.append(a)
                if ok and not boxbad(y[-7:]):go(y)
    go(());return sorted(out)
def ang2(p):return math.atan2(p[1],p[0])/math.pi                          # half-turns, (-1,1]
def cdf(x,y):
    d=np.abs(x-y)%2;return np.minimum(d,2-d)
def pieces(w,A,chg=None):
    """matrices for each stage. returns min mean excess (T + charges) on axis A for periodic word w"""
    n=len(w);h=[((V[c][(A+1)%3]),(V[c][(A+2)%3])) for c in w]
    hz=[i for i in range(n) if h[i]!=(0,0)]
    if not hz:return 0.
    s=hz[0];w=rot(w,s);h=rot(h,s);hz=[i-s for i in hz];K=len(O);m=len(hz)
    # points: edge i, offset o : leaving point of cell before / entering cell after
    def pt(d,o,side):                                                     # side=+1: on side d of the cell (exit), -1: on side -d (entry)
        return (side*d[0]/2+(o if d[0]==0 else 0),side*d[1]/2+(o if d[1]==0 else 0))
    # piece between consecutive horizontal edges hz[j],hz[j+1]
    ps=[]
    for j in range(m):
        i=hz[j];i2=hz[(j+1)%m];l=(i2-i-1)%n if m>1 else n-1
        a,b=h[i],h[i2];ph=np.full((K,K),np.nan)
        for x in range(K):
            for y in range(K):
                p=pt(a,O[x],-1);q=pt(b,O[y],1)
                v=(q[0]-p[0],q[1]-p[1])
                if abs(v[0])+abs(v[1])>1e-9:ph[x,y]=ang2(v)
        c=np.zeros((K,K))
        if chg is not None:c=chg(a,b,l)
        ps.append((l,ph,c))
    # joints at edge hz[j+1]: between piece j and j+1 ; nan piece = no piece (then merge) : approximate by free turning, allowed only for l>=2
    def step(j):
        l1,p1,c1=ps[j];l2,p2,_=ps[(j+1)%m]
        ab=l1/4+l2/4
        M=np.zeros((K,K,K))
        for y in range(K):
            t=cdf(p1[:,y][:,None],p2[y,:][None,:]);e=np.maximum(0,t-ab);e=np.where(np.isnan(e),0,e);M[:,y,:]=e
        return M+c1[:,:,None]
    # state (o_j,o_{j+1}) -> (o_{j+1},o_{j+2})
    D=np.full((K*K,K,K),np.inf)
    for x in range(K):
        for y in range(K):D[x*K+y,x,y]=0
    for j in range(m):
        M=step(j);D=np.min(D[:,:,:,None]+M[None],axis=1)
    R=D.reshape(K*K,K*K)
    # min mean cycle over number of periods up to 3
    b=np.min(np.diag(R));Q=R
    for r in(2,3):
        Q=np.min(Q[:,:,None]+R[None],axis=1);b=min(b,np.min(np.diag(Q))/r)
    return b
def Tw(w,chg=None):return sum(pieces(w,A,chg) for A in range(3))/len(w)
