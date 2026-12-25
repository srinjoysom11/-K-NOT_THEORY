"""Finite computation for 34*alpha <= 9*Len (see ../11_CELL_PAYMENTS_34_9.md). Integers only, no libraries.
Part A: every chain of two strands is paid for: sum of the payments of its cells >= 30 (unit 1/120, so 30 = 1/4).
Part B: 30*T4 + F120 + 8*C <= 40*L for every closed polygon without a,b,-a and without a,b,c,-a,-b (three axes)."""
import sys,itertools
import check_corners as K
L='ewnsud'
# payment of a cell to the strand ABOVE it, by the two (H) or by the edges around a vertical edge (T: two on each side). Up to planar symmetry and reversal.
TABLE={'eeee':10,'ened':9,'eneu':9,'enen':9,'eene':9,'eeunn':9,'eeed':6,'eeeu':6,'eeen':6,'enne':4,'eend':2,'eenu':2,'eenn':2}
RO=[0,2,1,3]                                                      # e n w s in cyclic order
SYM=[]
for k in range(4):
    for s in(1,-1):SYM.append([RO[(s*RO.index(c)+k)%4] for c in range(4)]+[4,5])
PAY={}
for w,v in TABLE.items():
    w=[L.index(c) for c in w]
    for m in SYM:
        x=tuple(m[c] for c in w)
        for y in(x,tuple(c^1 for c in x[::-1])):
            assert PAY.get(y,v)==v;PAY[y]=v
mir=lambda w:tuple(c^1 if c>3 else c for c in w)
def boxfree(w):return K.allowed(w)
def ok(w):return all(boxfree(tuple(w[i:i+7])) for i in range(max(1,len(w)-6)))
# ---------- Part A
def D(i):return RO[i%4]
def chains(n):
    """s below t. First cell: s bent, t straight. Common directions stay in the interval of Lemma 4. Not finished after n cells: finished=False."""
    out=[]
    def rec(s,t,p,last,k):
        if k>=n:out.append((s,t));return
        if last==p:
            out.append((s+(D(p+1),),t+(D(p),)))
            rec(s+(D(p),),t+(D(p),),p,p,k+1);rec(s+(D(p+1),),t+(D(p+1),),p,p+1,k+1)
            rec(s+(5,D(p),D(p-1)),t+(D(p),5,D(p-1)),p-1,p-1,k+2)
            rec(s+(D(p+1),4,D(p+1)),t+(4,D(p+1),D(p+1)),p+1,p+1,k+2)
        else:rec(s+(D(p),),t+(D(p),),p,p,k+1)
    rec((D(1),D(0)),(D(0),D(0)),0,0,1)
    return [c for c in out if ok(c[0]) and ok(c[1])]
def least(w,below):
    """least total payment over all continuations by one edge at both ends"""
    b=None
    for x in range(6):
        for y in range(6):
            z=(x,)+w+(y,)
            if not ok(z):continue
            q=0;v=z if below else mir(z);hz=[j for j in range(1,len(v)-1) if v[j]<4]
            for j,k in zip(hz,hz[1:]):q+=PAY.get(v[j-1:j+3] if k==j+1 else v[j-1:j+4],0)
            b=q if b is None else min(b,q)
    return b
def partA(n):
    m=None;cnt=0
    for s,t in chains(n):
        a,b=least(s,True),least(t,False)
        if a is None or b is None:continue
        cnt+=1;m=a+b if m is None else min(m,a+b)
    print('chains with at most',n,'cells, and beginnings of longer ones:',cnt,', least payment',m,'(needed 30)');return m
# ---------- Part B
ROT=[(4,5,0,1,2,3),(2,3,4,5,0,1),(0,1,2,3,4,5)]
def weight(e):
    F=0
    for m in ROT:
        v=tuple(m[c] for c in e)
        if v[3]<4 and v[4]<4:c=v[2:6]
        elif v[3]>3 and v[2]<4 and v[4]<4:c=v[1:6]
        else:continue
        F+=PAY.get(c,0)+PAY.get(mir(c),0)
    return 30*T4(e)+F+8*(e[3]!=e[4])-40
def T4(e):
    """4 * turning excess; the same as in check_corners.py"""
    S,Z,A,B,C=K.S,K.Z,K.BENT_S,K.BENT,K.STRAIGHT
    K.S=K.BENT_S=K.BENT=K.STRAIGHT=0;K.Z={}
    t=K.weight(e)+50-20*(e[3]!=e[4]);K.S,K.Z,K.BENT_S,K.BENT,K.STRAIGHT=S,Z,A,B,C
    assert t%29==0;return t//29
def partB():
    W=[()]
    for n in range(7):W=[w+(c,) for w in W for c in range(6) if K.allowed(w+(c,))]
    ix={};E=[(ix.setdefault(w[:-1],len(ix)),ix.setdefault(w[1:],len(ix)),weight(w)) for w in W];d=[0]*len(ix);r=0
    while True:
        ch=0;r+=1
        for a,b,c in E:
            if d[a]+c>d[b]:d[b]=d[a]+c;ch=1
        if not ch:break
        if r>400:raise SystemExit('no potential found after 400 rounds: claim NOT shown')
    assert all(d[b]>=d[a]+c for a,b,c in E)
    print(len(ix),'words of 6 edges,',len(E),'words of 7 edges, rounds',r,', largest potential',max(d),': claim HOLDS')
if __name__=='__main__':
    assert max(partA(n) for n in(4,5,6,7,8,9))>=30
    partB()
