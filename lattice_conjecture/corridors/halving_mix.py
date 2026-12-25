from a9 import *
g=G(7);m=len(g.E);n=len(g.W);F=dict(np.load('feat.npz'));TF=np.load('tf.npy');C=np.array([e[3]!=e[4] for e in g.E])
hk=lambda w:int(w[2]==w[3] and w[1]^1==w[4])
# halving: middle vertex at e[3]|e[4] would need edges e[1..6]; same vertex as the corner count C
Th=np.array([step_cost(e[1:7])/4 for e in g.E]);Sh=np.array([e[3]==e[4] for e in g.E]);Hh=np.array([hk(e[1:7]) for e in g.E])
half=(Th+Sh+Hh/4)/6;halffree=Th/6
def solve(extra,tp):
    cols=[(.5+F['T'])/3]+[2*F[k]/3 for k in('S','Z1','Z2','Z3')]+[TF[:,i]/3 for i in range(len(KS))]+[(1+C)/6]+extra
    nv=len(cols);r=np.arange(m);b0=5+len(KS);R=[]
    M=hstack([csr_matrix(np.array(cols).T),coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[r,r],np.r_[g.u,g.v])),shape=(m,n)),csr_matrix(-np.ones((m,1)))])
    def q(d):
        z=np.zeros(nv+n+1)
        for k,v in d.items():z[k]=v
        R.append(z)
    q({0:.25,1:-2,2:-1});q({0:.25,1:-3,3:-1});q({0:.25,1:-4,4:-1});q({0:.25,1:-5})
    if tp:
        for i,k in enumerate(KS):
            for j,l in enumerate(KS):
                if k[0]=='s' and l[0]=='t' and compat(k[1],k[2],l[1],l[2]):q({0:.25,5+i:-1,5+j:-1,1:-2.*(l[1]=='S')})
    e=np.zeros(nv+n+1);e[0]=1;e[b0:nv]=1;ob=np.zeros(nv+n+1);ob[-1]=1
    A=vstack([M,csr_matrix(np.array(R))]).tocsr()
    Q=linprog(ob,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=csr_matrix(e),b_eq=[1],bounds=[(0,None)]*(nv+n)+[(None,None)],method='highs');x=Q.x
    c=sum(a*b for a,b in zip(cols,x[:nv]));print(len(extra),'T-pay',tp,'slope %.5f'%(1/x[-1]),'weights: corridor %.4f theorem1 %.4f'%(x[0],x[b0]),'halving',x[b0+1:nv].round(4),best_cycle(g,c)[1],flush=True)
from multiprocessing import Process
P=[Process(target=solve,args=a) for a in(([half],1),([halffree],1),([half],0))]
[p.start() for p in P];[p.join() for p in P]
