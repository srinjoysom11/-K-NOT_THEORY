"""Mix of squeeze factors lambda in [1/2,3/4]. Column: lambda*L + T_lambda + payments; conflict unit 3/4-lambda."""
from cell_lp import *
import cell_lp as e1
from a6 import H2,dirn,cd
def Tlam(g,lams):
    out=np.zeros((len(lams),len(g.E)))
    for i,e in enumerate(g.E):
        for A in range(3):
            h=[H2(c,A) for c in e];hz=[p!=(0,0) for p in h]
            if hz[3] and hz[2] and hz[4]:out[:,i]+=cd(dirn(h[2],h[3]),dirn(h[3],h[4]))/4
            elif not hz[3] and hz[2] and hz[4]:
                pt=dirn(h[2],h[4])
                for x,y in((1,2),(5,4)):
                    if hz[x]:
                        t=cd(dirn(h[x],h[y]),pt)/4
                        for q,l in enumerate(lams):out[q,i]+=max(0,t-l/2)
    return out
def run(lams,K=6,r=2,quiet=0,n7=7):
    t0=time.time();g=G(n7);C=np.array([e[3]!=e[4] for e in g.E]);m=len(g.E);n=len(g.W);T=Tlam(g,lams)
    I,J=feat(g,r);rows,ny=build(K,r);rows=sorted(rows);nc=len(CL);P=csr_matrix((np.ones(len(I)),(I,J)),shape=(m,nc))/3
    rr=np.arange(m);k=len(lams);B=[];z=0;ro=[];co=[];va=[];q=0;off=k+1
    cols=[csr_matrix(np.array([(l+T[j])/3 for j,l in enumerate(lams)]).T),csr_matrix(((1+C)/6)[:,None])]
    for j,l in enumerate(lams):
        u=.75-l
        if u<1e-9:continue
        cols+=[P,csr_matrix((m,ny))]
        for y,side,x in rows:
            for c in x:ro.append(q);co.append(off+c);va.append(-1.)
            ro.append(q);co.append(off+nc+y);va.append(1. if side==0 else -1.)
            if side:ro.append(q);co.append(j);va.append(u)
            q+=1
        off+=nc+ny
    A1=hstack(cols+[coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[rr,rr],np.r_[g.u,g.v])),shape=(m,n)),csr_matrix(-np.ones((m,1)))]).tocsr();nv=A1.shape[1]
    A2=csr_matrix((va,(ro,co)),shape=(q,nv));ob=np.zeros(nv);ob[-1]=1;e=np.zeros(nv);e[:k+1]=1
    Q=linprog(ob,A_ub=vstack([A1,A2]).tocsr(),b_ub=np.zeros(m+q),A_eq=csr_matrix(e),b_eq=[1],bounds=[(0,None)]*(nv-1)+[(None,None)],method='highs-ipm',options=dict(time_limit=300))
    x=Q.x
    if x is None:print(Q.message);return
    e1.LAST=(g,Q,A1,A2,rows,m)
    print('lams',lams,'K',K,'r',r,'slope %.5f'%(1/x[-1]),'weights',dict(zip(list(lams)+['thm1'],x[:k+1].round(4))),'%.0fs'%(time.time()-t0),flush=True)
    return x
if __name__=='__main__':
    a=sys.argv[1]
    if a=='mix':run([.5,.55,.6,.65,.7,.75])
    else:run([float(a)])
