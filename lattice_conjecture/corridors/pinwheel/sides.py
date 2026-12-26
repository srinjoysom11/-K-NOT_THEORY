# straight pieces a,a,a : on how many of the 4 sides does a jog b,a,c (b,c perpendicular to a) lie over the middle edge?
import sys,re
from collections import Counter
D=dict(e=(1,0,0),w=(-1,0,0),n=(0,1,0),s=(0,-1,0),u=(0,0,1),d=(0,0,-1))
neg=lambda a:tuple(-x for x in a)
def load(line):
    T=line.split()
    if 'torus' in T:i=T.index('torus')+1;x=float(T[T.index('X')+1])/float(T[T.index('E')+1])
    else:i=0;x=None
    N=tuple(map(int,T[i:i+3]));R=[int(k) if k.isdigit() else k for k in T[i+3:]];return N,list(zip(R[::2],R[1::2])),x
def ana(N,S):
    add=lambda p,q:tuple((a+b)%m for a,b,m in zip(p,q,N))
    E={}                                            # undirected middle edge (start, positive dir) -> (dir before, dir after)
    for s,w in S:
        p=(s//(N[1]*N[2]),s//N[2]%N[1],s%N[2]);L=[D[c] for c in w]
        for i,a in enumerate(L):
            b,c=L[i-1],L[(i+1)%len(L)];q=add(p,a)
            E[(p,a) if sum(a)>0 else (q,neg(a))]=(b,a,c);p=q
    H=Counter();axis=lambda a:[abs(x) for x in a]
    for (p,a),(b,x,c) in E.items():
        if not(b==x==c):continue
        k=0
        for d in D.values():
            if axis(d)==axis(a):continue
            t=E.get((add(p,d),a))
            if t and axis(t[0])!=axis(a) and axis(t[2])!=axis(a):k+=1
        H[k]+=1
    return H
for f in sys.argv[1:]:
    tot=Counter();m=0;full=[]
    for l in open(f):
        if l[0]=='#' or not l.strip():continue
        N,S,x=load(l);h=ana(N,S);tot+=h;m+=1
        if h[4]:full.append((x,h[4],l[:150].strip()))
    print(f,'packings',m,'| straight pieces by number of jogged sides',dict(sorted(tot.items())),'| packings with a full pinwheel',len(full))
    for z in sorted(full,key=lambda z:-(z[0] or 0))[:5]:print('   ',z)
