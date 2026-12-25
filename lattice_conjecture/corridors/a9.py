from a6 import *
from scipy.sparse import hstack,vstack,csr_matrix
def sd(x,y):                                              # signed turn from x to y in quarter units, (-4,4]
    d=(y-x)%8;return d-8 if d>4 else d
# classes: s-type (straight half piece): a in {S,C,(V impossible)}, b in {C(-1/4),S(-1/2),V}; t-type (bent): a' in {S,C,V}, b' in {S(-1/2),C(-1/4)}
KS=[('s',a,b) for a in 'SC' for b in 'CSV']+[('t',a,b) for a in 'SCV' for b in 'SC']
def tfeat(e):
    out=[]
    for A in range(3):
        for o in(1,-1):
            x=e if o==1 else tuple(c^1 for c in e[::-1])
            h=[H2(c,A) for c in x];hz=[p!=(0,0) for p in h]
            if hz[3] or not(hz[2] and hz[4]):continue
            pt=dirn(h[2],h[4])
            if pt%2==0:                                                          # straight ; corner end after
                if not(hz[5] and h[5]!=h[4]):continue
                t=sd(pt,dirn(h[4],h[5]))
                if not hz[1]:continue                                            # a = vertical: impossible in a conflict
                ta=sd(dirn(h[1],h[2]),pt)
                if ta not in(0,t):continue
                if hz[6]:
                    tb=sd(dirn(h[4],h[5]),dirn(h[5],h[6]))
                    if tb not in(0,t):continue
                    b='C' if tb==0 else 'S'
                else:b='V'
                out.append(('s','S' if ta==0 else 'C',b))
            else:                                                                # bent: straight chord before (x[1],x[2])
                if not(hz[1] and h[1]==h[2]):continue
                p0=dirn(h[1],h[2]);t=sd(p0,pt)
                if not hz[5]:continue                                            # b' vertical impossible
                tb=sd(pt,dirn(h[4],h[5]))
                if tb not in(0,t):continue
                if hz[0]:
                    ta=sd(dirn(h[0],h[1]),p0)
                    if ta not in(0,t):continue
                    a='S' if ta==0 else 'C'
                else:a='V'
                out.append(('t',a,'C' if tb==0 else 'S'))
    return out
def compat(a,b,a2,b2):
    return a2 in {'S':'S','C':'SCV'}[a] and b2 in {'C':'SC','S':'S','V':'S'}[b]
def lpvars(g,F,TF,extra=None):
    """variables: w,S',Z1',Z2',Z3',f(KS)...,beta, potentials, t"""
    m=len(g.E);n=len(g.W);C=np.array([e[3]!=e[4] for e in g.E]);nv=5+len(KS)+1;r=np.arange(m)
    cols=[(.5+F['T'])/3]+[2*F[k]/3 for k in('S','Z1','Z2','Z3')]+[TF[:,i]/3 for i in range(len(KS))]+[(1+C)/6]
    M=hstack([csr_matrix(np.array(cols).T),coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[r,r],np.r_[g.u,g.v])),shape=(m,n)),csr_matrix(-np.ones((m,1)))]).tocsr()
    R=[]
    def q(d):
        z=np.zeros(nv+n+1)
        for k,v in d.items():z[k]=v
        R.append(z)
    q({0:.25,1:-2,2:-1});q({0:.25,1:-3,3:-1});q({0:.25,1:-4,4:-1});q({0:.25,1:-5})
    for i,k in enumerate(KS):
        for j,l in enumerate(KS):
            if k[0]=='s' and l[0]=='t' and compat(k[1],k[2],l[1],l[2]):q({0:.25,5+i:-1,5+j:-1,1:-2.*(l[1]=='S')})
    A=vstack([M,csr_matrix(np.array(R))]).tocsr();e=np.zeros(nv+n+1);e[0]=e[nv-1]=1;ob=np.zeros(nv+n+1);ob[-1]=1
    Q=linprog(ob,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=csr_matrix(e),b_eq=[1],bounds=[(0,None)]*(nv+n)+[(None,None)],method='highs');x=Q.x
    return x,sum(c*v for c,v in zip(cols,x[:nv]))
if __name__=='__main__':
    g=G(7);F=dict(np.load('feat.npz'));ix={k:i for i,k in enumerate(KS)};TF=np.zeros((len(g.E),len(KS)))
    for i,e in enumerate(g.E):
        for k in tfeat(e):TF[i,ix[k]]+=1
    np.save('tf.npy',TF);print('pattern counts',TF.sum(0))
    np.save('tf.npy',TF);x,c=lpvars(g,F,TF);w=x[0];print('slope',1/x[-1],'w',w,'S,Z',(x[1:5]/w).round(4),dict(zip([''.join(k) for k in KS],(x[5:5+len(KS)]/w).round(4))),'beta',x[5+len(KS)]);print(best_cycle(g,c))
    # what stands in the way: drop classes one at a time
    for nm,keep in(('no t-type S',lambda k:k!=('t','S','S') and k!=('t','S','C')),('none',lambda k:False)):
        T2=TF*np.array([keep(k) for k in KS]);x,c=lpvars(g,F,T2);print(nm,1/x[-1])
