"""Can the ideal blocker (every strand is a..: straight runs 3,2 and jogs, i.e. word e,e,e,n,e,e,s) fill space with every contact used?
Local test in a box: sites have degree 0 or 2. Requirements are imposed on edges whose whole neighbourhood is in the box."""
import sys,itertools,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def run(R,mode,tl=100):
    n=[0];cl=[]
    def new():n[0]+=1;return n[0]
    N=range(-R,R+1);P=list(itertools.product(N,repeat=3));E={}
    U=[(1,0,0),(0,1,0),(0,0,1)];add=lambda p,q,s=1:tuple(a+s*b for a,b in zip(p,q))
    for p in P:
        for i in range(3):
            for q in(p,add(p,U[i],-1)):
                if (q,i) not in E:E[q,i]=new()
    def ev(p,d):                                                   # edge at p in signed direction d=(i,s)
        i,s=d;return E.get((p if s>0 else add(p,U[i],-1),i))
    D=[(i,s) for i in range(3) for s in(1,-1)];st=lambda p,d:add(p,U[d[0]],d[1]);op=lambda d:(d[0],-d[1])
    for p in P:
        v=[ev(p,d) for d in D]
        for t in itertools.combinations(v,3):cl.append([-x for x in t])
        for x in v:cl.append([-x]+[y for y in v if y!=x])
    def both(a,b):
        z=new();cl.extend([[-z,a],[-z,b],[z,-a,-b]]);return z
    S={};J={}
    inn=lambda p:max(map(abs,p))<=R
    for p in P:
        for i in range(3):
            q=add(p,U[i])
            if inn(q):
                S[p,i]=both(both(E[p,i],ev(p,(i,-1))),ev(q,(i,1)))    # middle edge of a,a,a
    for p in P:
        for i in range(3):
            q=add(p,U[i])
            if not inn(q):continue
            for j in range(3):
                if j==i:continue
                L=[both(both(E[p,i],ev(p,(j,-s))),ev(q,(j,s))) for s in(1,-1)]
                z=new();cl.extend([[-x,z] for x in L]+[[-z]+L]);J[p,i,j]=z   # a,b,a with b along i, a along j
                # no a,b,-a
                for s in(1,-1):cl.append([-E[p,i],-ev(p,(j,s)),-ev(q,(j,s))])
    c=(0,0,0)
    for (p,i),z in S.items():
        for j in range(3):
            if j==i:continue
            k=3-i-j                                                # neighbour across k, jogging along j
            for s in(1,-1):
                q=add(p,U[k],s)
                if (q,i,j) in J:cl.append([-z,J[q,i,j]])
                elif not inn(q):pass
    if mode>=1:
        for (p,i,j),z in J.items():
            k=3-i-j
            for s in(1,-1):
                q=add(p,U[k],s)
                if (q,i) in S:cl.append([-z,S[q,i]])
    if mode>=2:                                                  # each strand is a mix of runs of 2 and 3 with single jogs: no a,b,c corners, no staircases of runs 1 beyond jogs
        for (p,i,j),z in J.items():
            for s in(1,-1):
                q=add(p,U[i])
                a=ev(add(p,U[j],-s),(j,-s));b=ev(add(q,U[j],s),(j,s))
                if a and b:cl.append([-E[p,i],-ev(p,(j,-s)),-ev(q,(j,s)),a]);cl.append([-E[p,i],-ev(p,(j,-s)),-ev(q,(j,s)),b])
    cl.append([S[c,0]])
    s=Cadical153(bootstrap_with=cl);t=time.time();r=s.solve();print('R',R,'mode',mode,'vars',n[0],'clauses',len(cl),'possible' if r else 'IMPOSSIBLE','%.1fs'%(time.time()-t),flush=True)
for mode in(0,1,2):
    for R in(2,3,4):run(R,mode)
