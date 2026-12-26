# exact list for the conditional bound: slope 4, two-sides rows + chain rows; try small denominators, integer potentials by Bellman-Ford
import sys,itertools,time,numpy as np
import cell_lp as e1
from cell_lp import *
from scipy.optimize import milp,LinearConstraint,Bounds
K,r,Q0=map(int,sys.argv[1:4]);t0=time.time();g=G(7);F=dict(np.load('feat.npz'));EI=[];I=[];J=[];q=0
for i,e in enumerate(g.E):
    c=[]
    for m in AX:
        v=tuple(m[k] for k in e)
        for x in(v,mir(v)):
            k=cellclass(x,r)
            if k is not None:c.append(cid(k))
    for z in(sorted({tuple(sorted(z)) for z in itertools.combinations(c,2)}) if e[3]==e[4] else [tuple(c)]):
        EI.append(i);I+=[q]*len(z);J+=z;q+=1
EI=np.array(EI);m=q;rows,ny=e1.build(K,r);rows=sorted(rows);nc=len(CL);n=len(g.W);rr=np.arange(m);u=np.array(g.u)[EI];v=np.array(g.v)[EI]
P=csr_matrix((np.ones(len(I)),(I,J)),shape=(m,nc))
A1=hstack([P/3,csr_matrix((m,ny)),coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[rr,rr],np.r_[u,v])),shape=(m,n))]);b1=.25-(.5+F['T'][EI])/3
ro=[];co=[];va=[];b2=[]
for a,(y,side,x) in enumerate(rows):
    for c in x:ro.append(a);co.append(c);va.append(-1.)
    ro.append(a);co.append(nc+y);va.append(1. if side==0 else -1.);b2.append(-.25 if side else 0.)
A2=csr_matrix((va,(ro,co)),shape=(len(rows),nc+ny+n));nv=nc+ny+n
ob=np.r_[np.ones(nc),np.zeros(ny+n)]
S=linprog(ob,A_ub=vstack([A1,A2]).tocsr(),b_ub=np.r_[b1,b2],bounds=[(0,None)]*(nc+ny)+[(None,None)]*n,method='highs-ds',options=dict(time_limit=90))
if S.x is None:print(S.message);sys.exit()
x=S.x
for D in(4,8,12,16,24,36,48,60,72,96,120,144,180,240,360,720):
    d=np.abs(x[:nc+ny]*D-np.round(x[:nc+ny]*D)).max()
    if d<1e-6:break
print('K',K,'r',r,'vertex solution, common denominator',D,'max rounding',d,'%.0fs'%(time.time()-t0))
f=np.round(x[:nc]*D).astype(np.int64);y=np.round(x[nc:nc+ny]*D).astype(np.int64)
# exact integers, scale 12 D : cost of an edge = (0.5+T)/3 + pay/3
T4=np.round(F['T']*4).astype(np.int64);assert np.abs(F['T']*4-T4).max()<1e-9
pay=np.asarray(csr_matrix((np.ones(len(I),np.int64),(I,J)),shape=(m,nc)).dot(f));w=D*(2+T4[EI])+4*pay-3*D   # <=0 on every cycle needed
bad=0
for (yy,side,cl) in rows:
    s=sum(int(f[c]) for c in cl);need=int(y[yy]) if side==0 else D/4-int(y[yy]);bad+=s<need
pot=np.zeros(n,np.int64)
for it in range(20000):
    new=pot.copy();np.maximum.at(new,v,pot[u]+w)
    if (new==pot).all():break
    pot=new
print('chain rows violated',bad,'of',len(rows),'| potentials exist (no positive cycle):',bool((new==pot).all()),'after',it,'rounds | %.0fs'%(time.time()-t0))
if len(sys.argv)>4:np.savez(sys.argv[4],f=f,y=y,D=D)
