from fractions import Fraction as F
import itertools
from diag import B,L_,ax,sg
def T2(w,A):
    """turning per period of a periodic word when every maximal in-plane monotone run gets ONE direction (free in its quadrant; axis-parallel run: fixed).
    returns min over directions, grid 1/8, by cyclic DP; vertical joints cost max(l/2,|t|)-l/2, in-plane quadrant change |t|"""
    n=len(w);h=(A+1)%3
    vert=[ax(c)==A for c in w]
    if all(vert) or len(set(w))==1:return F(0)
    # runs: list of (set of letters, joint l before next)
    ang={}
    for c in range(6):
        if ax(c)!=A: ang[c]=(0 if sg(c)>0 else 4) if ax(c)==h else (2 if sg(c)>0 else 6)   # units 1/8 of a full turn=1/4 half-turn
    st=next((i for i in range(n) if vert[i-1] and not vert[i]),None)
    if st is None:
        st=next(i for i in range(n) if w[i]!=w[i-1])
    u=w[st:]+w[:st];runs=[];cur=[];i=0
    while i<n:
        if ax(u[i])==A:
            l=0
            while i<n and ax(u[i])==A:l+=1;i+=1
            runs.append((frozenset(cur),l));cur=[];continue
        if cur and ((u[i]^1) in cur):
            runs.append((frozenset(cur),0));cur=[]
        cur.append(u[i]);i+=1
    if cur: runs.append((frozenset(cur),0))
    def dirs(s):
        s=sorted(ang[c] for c in s)
        if len(s)==1:return [F(s[0])]
        a,b=s; a,b=(b,a+8) if b-a>4 else (a,b)
        return [F(a)+F(k,4)*(1 if True else 0) for k in range(1,8)]
    def cost(d,e,l):
        t=(e-d)%8; t=min(t,8-t)/4; 
        if l==1 and t==1:return F(0)
        return max(F(0),t-F(l,2)) if l else t
    best=None
    D=[dirs(s) for s,_ in runs]
    for d0 in D[0]:
        c={d0:F(0)}
        for k in range(len(runs)):
            l=runs[k][1];nx=D[(k+1)%len(runs)] if k+1<len(runs) else [d0]
            c={e:min(c[d]+cost(d,e,l) for d in c) for e in nx}
        v=c[d0]; best=v if best is None else min(best,v)
    return best
def embedded(w,R=6):
    p=[0,0,0];S=set()
    for _ in range(R):
        for c in w:
            p[ax(c)]+=sg(c);t=tuple(p)
            if t in S:return False
            S.add(t)
    return True
def noU(w):n=len(w);return all(w[(i+1)%n]!=w[i]^1 and w[(i+2)%n]!=w[i]^1 for i in range(n))
if __name__=='__main__':
    import sys
    w=[L_.index(c) for c in 'suuswdnndw'];print('coil embedded',embedded(w,10),'new T per edge',float(sum(T2(w,A) for A in range(3))/10))
    # closed polygon containing k coils
    top={}
    def rec(w,n):
        if len(w)==n:
            if noU(w) and embedded(w,2) and embedded(w):
                r=sum(T2(w,A) for A in range(3))/n
                top.setdefault(n,[]).append((r,''.join(L_[c] for c in w)))
            return
        for c in range(6):
            if w and (c==w[-1]^1 or (len(w)>1 and c==w[-2]^1)):continue
            if len(w)==1 and w[0]!=c and c not in(2,):continue
            rec(w+[c],n)
    for n in range(3,int(sys.argv[1])+1):
        rec([0],n);t=sorted(top.get(n,[]),reverse=True)[:2];print(n,len(top.get(n,[])),[(float(a),b) for a,b in t],flush=True)
