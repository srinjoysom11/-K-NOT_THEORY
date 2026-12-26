# exact: at a straight joint any S of its 4 sides may be used; one row for each choice of S sides
import sys,itertools,time,numpy as np
import cell_lp as e1
from cell_lp import *
import sharp_lp_pairs as s5
def go(K,r,S,mode):
    t0=time.time();CL.clear();g=G(7);F=dict(np.load('feat.npz'));C=np.array([e[3]!=e[4] for e in g.E]);n=len(g.W)
    EI=[];I=[];J=[];q=0
    for i,e in enumerate(g.E):
        c=[]
        for m in AX:
            v=tuple(m[k] for k in e)
            for x in(v,mir(v)):
                k=cellclass(x,r)
                if k is not None:c.append(cid(k))
        if e[3]==e[4]:
            assert len(c)==4
            ch=sorted({tuple(sorted(z)) for z in itertools.combinations(c,S)})
        else:ch=[tuple(c)]
        for z in ch:
            EI.append(i);I+= [q]*len(z);J+=z;q+=1
    EI=np.array(EI);m=q;rows,ny=(s5.build(K,r) if mode=='pair' else e1.build(K,r));nc=len(CL)
    P=csr_matrix((np.ones(len(I)),(I,J)),shape=(m,nc));rr=np.arange(m);u=np.array(g.u)[EI];v=np.array(g.v)[EI]
    A1=hstack([csr_matrix(((.5+F['T'][EI])/3)[:,None]),csr_matrix(((1+C[EI])/6)[:,None]),P/3,csr_matrix((m,ny)),coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[rr,rr],np.r_[u,v])),shape=(m,n)),csr_matrix(-np.ones((m,1)))]).tocsr()
    nv=A1.shape[1];ro=[];co=[];va=[];rows=sorted(rows)
    for k,(y,side,x) in enumerate(rows):
        for c in x:ro.append(k);co.append(2+c);va.append(-1.)
        ro.append(k);co.append(2+nc+y);va.append(1. if side==0 else -1.)
        if side:ro.append(k);co.append(0);va.append(.25)
    A2=csr_matrix((va,(ro,co)),shape=(len(rows),nv));ob=np.zeros(nv);ob[-1]=1;e=np.zeros(nv);e[0]=e[1]=1
    Q=linprog(ob,A_ub=vstack([A1,A2]).tocsr(),b_ub=np.zeros(m+len(rows)),A_eq=csr_matrix(e),b_eq=[1],bounds=[(0,None)]*(nv-1)+[(None,None)],method='highs-ipm',options=dict(time_limit=100))
    print(mode,'K',K,'r',r,'any',S,'sides: slope',None if Q.x is None else round(1/Q.x[-1],5),'thm1 weight',None if Q.x is None else round(Q.x[1],4),'rows',m+len(rows),'%.0fs'%(time.time()-t0),flush=True)
if __name__=='__main__':
    for S in map(int,sys.argv[4]):go(int(sys.argv[1]),int(sys.argv[2]),S,sys.argv[3])
