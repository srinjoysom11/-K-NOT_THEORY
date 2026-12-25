from dm import *
import dm
def main(W,its,seed=0):
    T0=time.time();K,C,nG=build()
    for w in W:                                             # register variables
        for z in(w,mirror(w)):
            for A in range(3):
                if all(c>>1==A for c in z):continue
                for par in(0,1):prep(z*2,A,par)
    nK=len(KEYS);rho=np.array([sum(w[i]!=w[i-1] for i in range(len(w)))/len(w) for w in W]);print('rows',len(K),'vars',nK,'pot',nG,'%.0fs'%(time.time()-T0),flush=True)
    rng=np.random.default_rng(seed);f=np.full((nD,nK),1/16)*(1+.3*rng.normal(size=(nD,nK)));best=9
    act=[np.zeros(len(K),bool) for _ in DS]
    for i in range(nD):act[i][rng.random(len(K))<.01]=True
    N1=nK+nG;cols=N1*nD+nD+2                                 # F_i, g_i, a_i, beta, t
    for it in range(its):
        ns=.6*max(0,1-it/(its*.75));NR=3 if ns>0 else 1;rs=[]
        for _ in range(NR):
            ff=np.maximum(0,f*(1+ns*rng.normal(size=f.shape))+.01*ns*rng.random(f.shape)) if ns>0 else np.maximum(0,f)
            with Pool(int(os.environ.get('NP','4')),initializer=setf,initargs=(ff,)) as p:q=p.map(wk,[(w,nK) for w in W],chunksize=1)
            rs.append([(tt-(cc*ff).sum(1),cc) for tt,cc in q])
        res=[(sum(rs[k][i][0] for k in range(NR))/NR,sum(rs[k][i][1] for k in range(NR))/NR) for i in range(len(W))]
        for inner in range(12):
            R=[];Co=[];X=[];b=[];r=0
            for i in range(nD):
                ix=np.where(act[i])[0];k=K[ix];m=len(ix);rr=r+np.arange(m);off=i*N1
                for c,s in((0,-1.),(1,-1.),(2,-1.),(3,1.)):
                    ok=k[:,c]>=0;R.append(rr[ok]);Co.append(off+(nK if c>=2 else 0)+k[ok,c]);X.append(np.full(ok.sum(),s))
                R.append(rr);Co.append(np.full(m,nD*N1+i));X.append(C[ix,i]);r+=m
            nr=r;b=np.zeros(nr+len(W))
            for q,(tot,cn) in enumerate(res):
                for i in range(nD):
                    nz=np.nonzero(cn[i])[0];R.append(np.full(len(nz),r));Co.append(i*N1+nz);X.append(cn[i][nz]/3)
                    R.append([r]);Co.append([nD*N1+i]);X.append([tot[i]/3])
                R.append([r,r]);Co.append([nD*N1+nD,cols-1]);X.append([(1+rho[q])/6,-1.]);r+=1
            Aub=coo_matrix((np.concatenate(X),(np.concatenate(R),np.concatenate(Co))),shape=(r,cols)).tocsr()
            Aeq=coo_matrix((np.ones(nD+1),(np.zeros(nD+1,int),nD*N1+np.arange(nD+1))),shape=(1,cols)).tocsr()
            bd=[]
            for i in range(nD):bd+=[(0,3)]*nK+[(-3,3)]*nG
            bd+=[(.5/nD*ns/.6,1)]*nD+[(0,float(os.environ.get('BMAX','1')))]+[(None,None)]
            obj=np.zeros(cols);obj[-1]=1;
            for i in range(nD):obj[i*N1:i*N1+nK]=1e-7
            Q=linprog(obj,A_ub=Aub,b_ub=np.zeros(r),A_eq=Aeq,b_eq=[1],bounds=bd,method='highs-ipm' if r>40000 else 'highs')
            if Q.x is None:print(Q.message);return
            z=Q.x;new=0
            for i in range(nD):
                F=np.append(z[i*N1:i*N1+nK],0);g=np.append(z[i*N1+nK:(i+1)*N1],0)
                sl=F[K[:,0]]+F[K[:,1]]+g[K[:,2]]-g[K[:,3]]-C[:,i]*z[nD*N1+i];vi=np.where((sl<-1e-6)&~act[i])[0]
                new+=len(vi)
                if len(vi)>4000:vi=vi[np.argsort(sl[vi])[:4000]]
                act[i][vi]=True
            if new==0:break
        a=z[nD*N1:nD*N1+nD];t=z[-1]
        for i in range(nD):
            if a[i]>1e-6:f[i]=z[i*N1:i*N1+nK]/a[i]
        lhs=Aub[nr:]@z;o=np.argsort(-lhs)[:5]
        print(it,'slope %.4f'%(1/t),'viol',new,'a',a.round(3),'b %.3f'%z[nD*N1+nD],[''.join('ewnsud'[c] for c in W[q]) for q in o],'rows',nr,'%.0fs'%(time.time()-T0),flush=True)
        if t<best:best=t;pickle.dump((f,a,t,KEYS,DS,GR),open(os.environ.get('OUT','dbest.pkl'),'wb'))
if __name__=='__main__':
    if 'WD' in os.environ:W=[tuple('ewnsud'.index(c) for c in s) for s in os.environ['WD'].split()]
    else:W=[w for n in range(1,int(sys.argv[2])+1) for w in (cycwords(n) if n>1 else [(0,)])]
    main(W,int(sys.argv[1]))
