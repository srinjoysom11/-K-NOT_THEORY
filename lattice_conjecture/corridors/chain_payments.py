from a9 import *
KI={k:i for i,k in enumerate(KS)}
HEAD=[(('S','S'),{'S':3}),(('C','S'),{'S':2}),(('C','C'),{'Z1':2})]          # (a,a') and what the head pays
TAIL=[(('C','S'),{}),(('S','S'),{'S':2}),(('C','C'),{'Z1':2})]                # (b,b')
MID=[(('V','S'),('C','V'),{}),(('S','S'),('S','S'),{'S':2})]+[((x,x),(y,y),{'Z1':2}) for x in 'SC' for y in 'SC' if x+y!='SS']   # (b,b') of one double, (a,a') of the next
def merge(*D):
    r={}
    for d in D:
        for k,v in d.items():r[k]=r.get(k,0)+v
    return r
def dbl(h,t):return {('s',h[0],t[0]):1,('t',h[1],t[1]):1}
def chains():
    out=[]
    for h,ph in HEAD:
        for t,pt in TAIL:
            out.append(merge(ph,pt,dbl(h,t)))
            for m in MID:out.append(merge(ph,pt,m[2],dbl(h,m[0]),dbl(m[1],t)))
            for m in MID:
                for q in MID:out.append(merge(ph,pt,m[2],q[2],dbl(h,m[0]),dbl(q[1],t)))
    u=[]
    for d in out:
        if d not in u:u.append(d)
    return u
def solve(g,F,TF,plain=(({'S':2,'Z1':1}),({'S':3,'Z2':1}),({'S':4,'Z3':1}),({'S':5})),tp=True):
    m=len(g.E);n=len(g.W);C=np.array([e[3]!=e[4] for e in g.E]);N=['w','S','Z1','Z2','Z3']+KS+['b'];ix={k:i for i,k in enumerate(N)};nv=len(N);r=np.arange(m)
    cols=[(.5+F['T'])/3]+[2*F[k]/3 for k in('S','Z1','Z2','Z3')]+[TF[:,i]/3 for i in range(len(KS))]+[(1+C)/6]
    M=hstack([csr_matrix(np.array(cols).T),coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[r,r],np.r_[g.u,g.v])),shape=(m,n)),csr_matrix(-np.ones((m,1)))])
    R=[]
    for d in list(plain)+(chains() if tp else []):
        z=np.zeros(nv+n+1);z[0]=.25
        for k,v in d.items():z[ix[k]]-=v
        R.append(z)
    e=np.zeros(nv+n+1);e[0]=e[nv-1]=1;ob=np.zeros(nv+n+1);ob[-1]=1;A=vstack([M,csr_matrix(np.array(R))]).tocsr()
    Q=linprog(ob,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=csr_matrix(e),b_eq=[1],bounds=[(0,None)]*(nv+n)+[(None,None)],method='highs');x=Q.x
    c=sum(a*b for a,b in zip(cols,x[:nv]))
    print('slope %.5f'%(1/x[-1]),{(k if type(k)==str else ''.join(k)):round(x[i]/(1 if k in('w','b') else x[0]),4) for k,i in ix.items() if x[i]>1e-7},best_cycle(g,c)[1],flush=True);return x
if __name__=='__main__':
    g=G(7);F=dict(np.load('feat.npz'));TF=np.load('tf.npy');print(len(chains()),'chain types');solve(g,F,TF);solve(g,F,TF,tp=False)
