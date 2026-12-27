"""Finite cut rule: bounded running excess for every strand?
state = canonical word x of N letters; u(x)[p] = limit of (cost so far - rho*sites) at cut position p of x (3<=p<=N-3)
u(x)[p] = min( max over previous words y (x = shift of y) u(y)[p+1],  min over blocks a..p inside x of u(x)[a]+v(x,a,p)-rho(p-a) )
Start u=0, only raise. If it stays bounded, every strand has mean <= rho.
args N rho CAP rounds valuefile...   (value files of any word length <= N)"""
import sys,time,numpy as np
from strand_shapes import norm
C=3
def load(N,files,W):
    ix={w:i for i,w in enumerate(W)};n=len(W);v=np.full((n,N+1,N+1),np.inf)
    for f in files:
        D={}
        for l in open(f):
            if not l.endswith('\n'):continue
            t=l.split();D[t[0]]=np.array(t[1:],float)
        if not D:continue
        K=len(next(iter(D)));M=K-2*C;pr=[(a,m) for a in range(M) for m in range(1,M-a+1)]
        T=np.full((n,len(pr)),np.inf)
        for t in range(N-K+1):
            for i,w in enumerate(W):
                q=D.get(norm(w[t:t+K]) if t else w[:K]);T[i]=np.inf if q is None else q
            for k,(a,m) in enumerate(pr):v[:,t+C+a,t+C+a+m]=np.minimum(v[:,t+C+a,t+C+a+m],T[:,k])
    return ix,v
def preds(W,ix):
    n=len(W);P=[[] for _ in W]
    from collections import defaultdict
    suf=defaultdict(list) # canonical pattern of prefix -> words; successors: y[1:]+c
    S=[]
    for i,y in enumerate(W):
        for c in 'ewnsud':
            j=ix.get(norm(y[1:]+c))
            if j is not None:S.append((i,j))
    return np.array(sorted(set(S)))
def run(N,rho,cap,rounds,W,v,E,log=True):
    n=len(W);u=np.zeros((n,N+1));lo,hi=C,N-C
    o=np.argsort(E[:,1],kind='stable');src=E[o,0];dst=E[o,1];st=np.r_[0,np.flatnonzero(np.diff(dst))+1];ds=dst[st]
    for r in range(rounds):
        mx=np.maximum.reduceat(u[src],st,axis=0);t=np.full((n,N+1),np.inf)
        dead=np.ones(n,bool);dead[ds]=0
        t[ds,lo:hi]=mx[:,lo+1:hi+1];t[dead]=0
        for p in range(lo+1,hi+1):
            for a in range(lo,p):t[:,p]=np.minimum(t[:,p],t[:,a]+v[:,a,p]-rho*(p-a))
        w=np.minimum(np.maximum(u,np.where(np.isfinite(t),t,cap)),cap);w[:,:lo]=0;w[:,hi+1:]=0
        ch=np.abs(w-u).max();u=w
        if ch<1e-7:break
    return r,ch,u
if __name__=='__main__':
    N,rho,cap,R=int(sys.argv[1]),float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]);t0=time.time()
    W=open(f'words{N}').read().split();ix,v=load(N,sys.argv[5:],W);E=preds(W,ix);print('states',len(W),'edges',len(E),'%.0fs'%(time.time()-t0),flush=True)
    for rr in ([rho] if rho>0 else [2.0,1.8,1.6,1.4,1.3,1.2,1.15,1.1,18/17]):
        r,ch,u=run(N,rr,cap,R,W,v,E);b=(u>=cap-1e-9).any(1)
        print('rho %.4f rounds %d change %.2g max u %.3f words at cap %d  %.0fs'%(rr,r,ch,u.max(),b.sum(),time.time()-t0),flush=True)
        if b.any():open('bad%d'%N,'w').write('\n'.join(W[i] for i in np.flatnonzero(b))+'\n');break
