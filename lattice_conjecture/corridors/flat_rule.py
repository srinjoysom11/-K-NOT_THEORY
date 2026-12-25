from a9 import *  # needs tf.npy, written by a9.py
import rules
g=G(7);m=len(g.E);n=len(g.W);F=dict(np.load('feat.npz'));TF=np.load('tf.npy');C=np.array([e[3]!=e[4] for e in g.E])
def f2(e):
    """rule 2: corners a,a,b,b cut from site to site"""
    r=dict(T=0.,S=0,SL=0,D=0,Z1=0,Z2=0,Z3=0)
    for A in range(3):
        h=[H2(c,A) for c in e];hz=[p!=(0,0) for p in h]
        corner=lambda j:hz[j] and hz[j+1] and h[j]!=h[j+1]
        lng=lambda j:1<=j<=4 and corner(j) and h[j-1]==h[j] and h[j+1]==h[j+2]
        isD=lambda j:h[j]==h[j+1] and hz[j] and lng(j-1) and lng(j+1) and dirn(h[j-1],h[j])==dirn(h[j+1],h[j+2])
        def pc(j):return dirn(h[j-1],h[j]) if isD(j) else dirn(h[j],h[j+1])
        if hz[3]:
            if hz[2] and hz[4]:r['T']+=cd(pc(2),pc(3))/4
            if h[3]==h[4]:
                if isD(3):r['D']+=1
                elif h[2]==h[3] or h[5]==h[4]:r['S']+=1
                else:r['SL']+=1
            if hz[2] and h[2]!=h[3]:
                k=1
                while 3+k<7 and h[3+k]==h[3]:k+=1
                if 3+k<7 and h[3+k]==h[2] and k<=3 and not(k==2 and isD(3)):r['Z%d'%k]+=1
        elif hz[2] and hz[4]:
            pt=dirn(h[2],h[4])
            for x,y in((1,2),(5,4)):
                if hz[x]:r['T']+=max(0,cd(dirn(h[x],h[y]),pt)/4-.25)
        if hz[3] and not hz[2] and not hz[4] and hz[1] and hz[5]:
            d=cd(dirn(h[1],h[3]),dirn(h[3],h[5]))/4;dl=1 if e[2]==e[4] else 0
            r['T']+=max(dl/2,d)-dl/2-(0 if dl else .5)
    return r
R=[f2(e) for e in g.E];F2={k:np.array([float(x[k]) for x in R]) for k in R[0]}
def solve(use1,use2,tp,lone=True):
    names=[];cols=[];row=[]
    def v(nm,c):names.append(nm);cols.append(np.asarray(c,float)/1.)
    v('b',(1+C)/6)
    if use1:
        v('w1',(.5+F['T'])/3)
        for k in('S','Z1','Z2','Z3'):v('1'+k,2*F[k]/3)
        if tp:
            for i,k in enumerate(KS):v('1'+''.join(k),TF[:,i]/3)
    if use2:
        v('w2',(.5+F2['T'])/3)
        for k in('S','SL','D','Z1','Z2','Z3'):v('2'+k,2*F2[k]/3)
        if tp:
            for i,k in enumerate(KS):v('2'+''.join(k),TF[:,i]/3)
    ix={a:i for i,a in enumerate(names)};nv=len(names);r=np.arange(m)
    def q(w,d):
        z=np.zeros(nv+n+1);z[ix[w]]=.25
        for k,c in d.items():z[ix[k]]-=c
        row.append(z)
    for p in(['1'] if use1 else [])+(['2'] if use2 else []):
        w='w'+p;q(w,{p+'S':2,p+'Z1':1});q(w,{p+'S':3,p+'Z2':1});q(w,{p+'S':4,p+'Z3':1});q(w,{p+'S':5})
        if p=='2':q(w,{'2S':1,'2D':1});q(w,{'2SL':1,'2D':1})
        if tp:
            for k in KS:
                for l in KS:
                    if k[0]=='s' and l[0]=='t' and compat(k[1],k[2],l[1],l[2]):
                        d={p+''.join(k):1,p+''.join(l):1}
                        if l[1]=='S':d[p+'S']=2
                        q(w,d)
    M=hstack([csr_matrix(np.array(cols).T),coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[r,r],np.r_[g.u,g.v])),shape=(m,n)),csr_matrix(-np.ones((m,1)))])
    e=np.zeros(nv+n+1)
    for k in('b','w1','w2'):
        if k in ix:e[ix[k]]=1
    ob=np.zeros(nv+n+1);ob[-1]=1;A=vstack([M,csr_matrix(np.array(row))]).tocsr()
    Q=linprog(ob,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=csr_matrix(e),b_eq=[1],bounds=[(0,None)]*(nv+n)+[(None,None)],method='highs')
    x=Q.x;c=sum(a*b for a,b in zip(cols,x[:nv]));mm,cy=best_cycle(g,c)
    print('rules',use1,use2,'T-payments',tp,'slope %.5f'%(1/x[-1]),{k:round(x[ix[k]],4) for k in names if x[ix[k]]>1e-6},cy,flush=True);return x,ix
if __name__=='__main__':
    for a in((0,1,0),(1,1,0),(1,1,1)):solve(*a)
