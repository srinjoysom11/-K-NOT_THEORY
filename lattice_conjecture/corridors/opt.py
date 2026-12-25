from pr import *
import time,pickle,os
def main(N,its):
    T0=time.time()
    C,nG=build();nK=len(KEYS)
    W=[tuple('ewnsud'.index(c) for c in s) for s in os.environ['WD'].split()] if 'WD' in os.environ else [w for n in range(1,N+1) for w in (cycwords(n) if n>1 else [(0,)])];rho=np.array([sum(w[i]!=w[i-1] for i in range(len(w)))/len(w) for w in W])
    print('constraints',len(C),'chords',nK,'potentials',nG,'words',len(W),flush=True)
    # variables: f(nK)>=0, g(nG) free, a=1-beta, t
    R=[];Co=[];X=[]
    for r,(vs,gs,c) in enumerate(C):
        for v in vs:R.append(r);Co.append(v);X.append(-1.)
        for q,s in gs:R.append(r);Co.append(nK+q);X.append(-float(s))
        if c:R.append(r);Co.append(nK+nG);X.append(c)
    base=coo_matrix((X,(R,Co)),shape=(len(C),nK+nG+2)).tocsr()
    f=np.full(nK,1/16);best=9
    if 'R1' in os.environ:
        for k,v in KEYS.items():
            p,q=k[2],k[3];off=[abs(z[1]) if abs(z[0])>.499 else abs(z[0]) for z in(p,q)]
            if max(off)>.02:f[v]=.6
    from scipy.sparse import vstack,csr_matrix
    with Pool(int(os.environ.get('NP','4'))) as p:
        for it in range(its):
            ns=float(os.environ.get('NOISE','0'))*max(0,1-it/(its*.7));R0=np.random.default_rng(it)
            fs=[f] if ns<=0 else [np.maximum(0,f*(1+ns*R0.normal(size=nK))) for _ in range(3)]
            rr=p.map(wk,[(w,ff) for ff in fs for w in W],chunksize=4);res=[tuple(sum(rr[k*len(W)+i][j] for k in range(len(fs)))/len(fs) for j in range(3)) for i in range(len(W))]
            # a(1/2+T+cnt.f)/3+(1-a)(1+rho)/6 <= t   with F=a f
            rows=np.zeros((len(W),nK+nG+2));b=-(1+rho)/6
            for i,(tot,T,cnt) in enumerate(res):
                rows[i,:nK]=cnt[:nK]/3;rows[i,nK+nG]=(.5+T)/3-(1+rho[i])/6;rows[i,-1]=-1
            Q=linprog([1e-7]*nK+[0]*(nG+1)+[1],A_ub=vstack([base,csr_matrix(rows)]).tocsr(),b_ub=np.r_[np.zeros(len(C)),b],bounds=[(0,None)]*nK+[(None,None)]*nG+[(float(os.environ.get('AMIN','0.05')),1),(None,None)],method='highs')
            if it==its-1 and 'DUMP' in os.environ:
                KN=[None]*len(KEYS)
                for k,v in KEYS.items():KN[v]=k
                mu=-Q.ineqlin.marginals;cn=sum(mu[len(C)+i]*res[i][2] for i in range(len(W)));print('X contributions');FF=Q.x[:nK]/Q.x[nK+nG]
                for v in np.argsort(-cn*FF[:len(cn)])[:14]:print('  %.4f'%(cn[v]*FF[v]/mu[len(C):].sum()),'f %.4f'%FF[v],'cnt %.3f'%(cn[v]/mu[len(C):].sum()),KN[v])
                for r in np.argsort(-mu[:len(C)])[:16]:print('  mu %.4f'%mu[r],[KN[v] for v in C[r][0]],C[r][1],C[r][2])
            a=Q.x[nK+nG];f=Q.x[:nK]/a;t=Q.x[-1];wst=np.argsort(-(rows@Q.x+0-b))[:6]
            print(it,'slope %.4f'%(1/t),'a %.3f'%a,[''.join('ewnsud'[c] for c in W[i]) for i in wst],'T',[float(round(res[i][1],3)) for i in wst],'%.0fs'%(time.time()-T0),flush=True)
            t<best and (pickle.dump((f,a,t,KEYS),open(os.environ.get('OUT','best%d.pkl'%N),'wb')));best=min(best,t)
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]))
