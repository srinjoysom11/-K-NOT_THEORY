"""Does a packing exist where all strands are images of (eeneeen)^inf and every straight run of 3 is crossed on its four sides (gap 1) by a jog of another strand?
Strand = (origin o, long axis vec a, side vec b): steps a a b a a a b. Sides: normal +-c (plane normal), +-b.
Rule in the normal view (from the blocking chain 30003/11011): run goes -b' ..., i.e. run ends and jog arms bend oppositely.  Rule in the b view: arms are along +-c, any sense."""
import sys,itertools
sys.setrecursionlimit(100000)
add=lambda p,q,k=1:(p[0]+k*q[0],p[1]+k*q[1],p[2]+k*q[2]);neg=lambda q:(-q[0],-q[1],-q[2])
AX=[(1,0,0),(0,1,0),(0,0,1)]
W='aabaaab';RAD=int(sys.argv[1]);LIM=int(sys.argv[2])
def strand(o,a,b,n=6):
    """canonical direction: list of sites with index"""
    S=[];p=o
    for k in range(-1,-7*n-1,-1):p=add(p,a if W[k%7]=='a' else b,-1);S.append((p,k%7))
    S=S[::-1];p=o
    for k in range(7*n):S.append((p,k%7));p=add(p,a if W[k%7]=='a' else b)
    return S
# sites with index i: step i leaves it. run of 3 = steps 3,4,5 from site idx3 ; jogs = step 2 (idx2->idx3) and step 6 (idx6->idx0)
occ={};strands=[];nodes=0;best=0
def norm(p):return max(map(abs,p))
def place(o,a,b):
    T=strand(o,a,b);new=[]
    for i,(p,k) in enumerate(T):
        if norm(p)>RAD+6:continue
        if p in occ:
            for q in new:del occ[q]
            return None
        occ[p]=(len(strands),k,a,b);new.append(p)
    strands.append((o,a,b));return new
def undo(new):
    strands.pop()
    for q in new:del occ[q]
cross=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def isjog(p,q):
    """is edge pq a jog of a placed strand; returns (a,b) with b=q-p direction as placed, else None / False if conflicting"""
    x,y=occ.get(p),occ.get(q)
    if x is None and y is None:return None
    if x is None or y is None or x[0]!=y[0]:return False
    d=add(q,p,-1)
    if x[1] in(2,6) and y[1]==(x[1]+1)%7 and x[3]==d:return x[2]
    if y[1] in(2,6) and x[1]==(y[1]+1)%7 and y[3]==neg(d):return neg(y[2])  # travel reversed: from p to q the arms go -a
    return False
def options(run):
    """yield unmet demand with candidate strands"""
    s,a,b=run;m=add(s,a);c=cross(a,b);out=[]
    for d,arms in((c,[b,neg(b)]),(neg(c),[b,neg(b)]),(b,[c,neg(c)]),(neg(b),[c,neg(c)])):
        # run bends: comes along b, leaves along b ; so jog crossing over it (edge along a) must have arms along ... opposite: -b
        p=add(m,d);q=add(p,a);j=isjog(p,q)
        if j is not None:
            if j is False or j not in arms:return None
            continue
        C=[]
        for r in arms:
            # jog p->q direction a with arms r : strand long axis r, side a, jog step 2 or 6 ; or the reverse strand (same set of sites has long axis -r, side -a, q->p) differs by run order
            for k in(2,6):
                # origin such that site idx k is p: subtract the steps 0..k-1
                o=p
                for t in range(k-1,-1,-1):o=add(o,r if W[t]=='a' else a,-1)
                C.append((o,r,a))
                o=q
                for t in range(k-1,-1,-1):o=add(o,neg(r) if W[t]=='a' else neg(a),-1)
                C.append((o,neg(r),neg(a)))
        out.append(C)
    return out
def runs():
    for i,(o,a,b) in enumerate(strands):
        for p,k in strand(o,a,b):
            if k==3 and norm(p)<=RAD:yield (p,a,b)
def solve():
    global nodes,best
    nodes+=1
    if nodes>LIM:raise TimeoutError
    if len(strands)>best:best=len(strands);print('strands',best,'nodes',nodes,flush=True)
    bestC=None
    for r in runs():
        O=options(r)
        if O is None:return False
        for C in O:
            G=[]
            for c in C:
                n=place(*c)
                if n is not None:undo(n);G.append(c)
            if not G:return False
            if bestC is None or len(G)<len(bestC):bestC=G
        if bestC and len(bestC)==1:break
    if bestC is None:return True
    for c in bestC:
        n=place(*c)
        if solve():return True
        undo(n)
    return False
place((0,0,0),AX[0],AX[1])
try:r=solve();print('RADIUS',RAD,'possible' if r else 'IMPOSSIBLE','nodes',nodes,'strands',len(strands))
except TimeoutError:print('limit',nodes,'best',best)
