from fcc import *
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import lil_matrix
def items():
    """all steps t (either side) that can be in wrong order with s=(0,0,0)->(2,0,0) seen along z ; value = expected bad crossings (both structures).
       straight-straight pairs: value halved (each of the two steps is charged half)."""
    s=(2,0,0);P=((0,0,0),s);res={}
    for r in itertools.product(range(-4,7),range(-4,5),range(-4,5)):
        if sum(r)%2:continue
        for t in STEPS+STR:
            if t[:2]==(0,0):continue
            q=add(r,t)
            if r>q:continue                      # unordered
            if set(P)&{r,q}:continue
            tc=add(r,(t[0]//2,t[1]//2,t[2]//2)) if t in STR else None
            if tc==(1,0,0):continue
            if not segint2((0,0),(2,0),r[:2],q[:2]):continue
            sg_=set()
            for i in range(0,25):
                x=(F(2*i,24),F(0));u=(x[0]-r[0])/t[0] if t[0] else (x[1]-r[1])/F(t[1])
                if 0<=u<=1 and r[0]+u*t[0]==x[0] and r[1]+u*t[1]==x[1]:
                    dz=r[2]+u*t[2];sg_.add((dz>0)-(dz<0))
            assert len(sg_)==1 and 0 not in sg_,(r,t,sg_)
            g=sg_.pop();dk=(r[2]+F(t[2],2))/2;val=F(0)
            for st in(1,-1):
                d=(st*ang(t[:2]))%4;N=16;cnt=0
                for j in range(N):
                    hs=F(2*j+1,2*N);y=hs+F(d,4)-dk;ht=y-math.floor(y)+dk
                    if g*(ht-hs)<0:cnt+=1
                    elif ht==hs:cnt+=F(1,2);assert d==0
                    assert g*(ht-hs)>-1
                val+=F(cnt)/N
            # collinear end-to-end contact only: no crossing after a small generic shift
            if t[1]==0:
                lo,hi=sorted((r[0],q[0]))
                if hi==0 or lo==2:continue
            if val:res[(r,q,tc)]=val/2 if tc else val
    return res
I=items();print(len(I),'possible bad steps; values',sorted(set(I.values())))
K=list(I);pts={}
for i,(r,q,c) in enumerate(K):
    pts.setdefault(r,[]).append(i);pts.setdefault(q,[]).append(i)
odd={}
for i,(r,q,c) in enumerate(K):
    if c:odd.setdefault(c,[]).append(i)
rows=[(v,2) for v in pts.values()]+[(v,1) for v in odd.values()]
M=lil_matrix((len(rows),len(K)));ub=[]
for a,(v,b) in enumerate(rows):
    for i in v:M[a,i]=1
    ub.append(b)
r=milp(-np.array([float(I[k]) for k in K]),constraints=LinearConstraint(M.tocsr(),-np.inf,ub),integrality=1,bounds=Bounds(0,1))
print('worst load of one straight step in one view',-r.fun,'dual bound',-r.mip_dual_bound)
for i in np.where(r.x>.5)[0]:print(K[i],I[K[i]])
