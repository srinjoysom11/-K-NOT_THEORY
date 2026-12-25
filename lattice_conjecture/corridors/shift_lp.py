import sys,subprocess,math,numpy as np,time
sys.path.insert(0,'.')
from cell_lp import *
def ofs(w,i,t1,t2):
    e=w[i];p=w[i-1];q=w[i+1];p2=w[i-2] if i>=2 else 9;q2=w[i+2] if i+2<len(w) else 9;o=[0.,0.]
    def side(pv,pv2,nx):
        if nx>3 or nx>>1==e>>1:return 0
        if pv==e:return t2
        if pv>3 and pv2<4:return t1
        return 0
    a=side(p,p2,q);b=side(q,q2,p)
    if q<4:o[0]+=a*V[q][0];o[1]+=a*V[q][1]
    if p<4:o[0]-=b*V[p][0];o[1]-=b*V[p][1]
    return o
def ch(w,i,j,t1,t2):
    a,b=ofs(w,i,t1,t2),ofs(w,j,t1,t2);p,q=V[w[i]],V[w[j]]
    return math.atan2(.5*q[1]+b[1]+.5*p[1]-a[1],.5*q[0]+b[0]+.5*p[0]-a[0])/math.pi
def td(x,y):
    d=abs(x-y)%2;return min(d,2-d)
def Tw(e,t1,t2):
    """turning excess of the joint at face e3 (horizontal in view)"""
    if e[3]>3:return 0.
    a=2 if e[2]<4 else 1 if e[1]<4 else None;b=4 if e[4]<4 else 5 if e[5]<4 else None
    if a is None and b is None:return 0.
    if a is None or b is None:                                 # a long run on one side: its chord joins midpoints, level difference >= 1
        i,j=(3,b) if a is None else (a,3);t=ch(e,i,j,t1,t2);ax={0:0,1:1,2:.5,3:-.5}[e[3]];worst=max(td(t,ax),td(t,ax+.25),td(t,ax-.25));return max(0,worst-.5)
    base=.25*(e[2]>3)+.25*(e[4]>3);return max(0,td(ch(e,a,3,t1,t2),ch(e,3,b,t1,t2))-base)
GG=None
def solve(t1,t2,n,show=0):
    global GG
    t0=time.time();out=subprocess.run(['./shift_gen',str(t1),str(t2),str(n)],capture_output=True,text=True).stdout.split('\n')
    if GG is None:
        g=G(7);C=np.array([e[3]!=e[4] for e in g.E]);GG=(g,C)
    g,C=GG;m=len(g.E);nn=len(g.W)
    cm={};S=set();P=[]
    for l in out:
        z=l.split()
        if not z:continue
        if z[0]=='C':cm[int(z[1])]=cid(tuple(int(c) for c in z[2]))
        elif z[0]=='S':S.add((int(z[1]),tuple(sorted(cm[int(c)] for c in z[2:]))))
        else:P.append((int(z[1]),int(z[2]),round(float(z[3]),4)))
    I,J=feat(g,2);nc=len(CL);T=np.array([sum(Tw(tuple(k[c] for c in e),t1,t2) for k in AX) for e in g.E])
    sg={s:i for i,s in enumerate(sorted({s for s,_ in S}))};ny=len(sg);R=[]
    lb=np.zeros(nc)
    for w,i in CL.items():
        if len(w)==4 and w[1]==w[2]:
            sl=max(abs(math.remainder(ch((a,)+w+(b,),2,3,t1,t2)-{0:0,1:1,2:.5,3:-.5}[w[1]],2)) for a in range(6) for b in range(6));lb[i]=sl
    A1=hstack([csr_matrix(((.5+T)/3)[:,None]),csr_matrix(((1+C)/6)[:,None]),csr_matrix((np.ones(len(I)),(I,J)),shape=(m,nc))/3,csr_matrix((m,ny)),coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[np.arange(m)]*0 if 0 else np.r_[np.arange(m),np.arange(m)],np.r_[g.u,g.v])),shape=(m,nn)) if 0 else coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[np.arange(m),np.arange(m)],np.r_[g.u,g.v])),shape=(m,nn)),csr_matrix(-np.ones((m,1)))]).tocsr();nv=A1.shape[1]
    ro=[];co=[];va=[];q=0
    for s,x in S:
        for c in x:ro.append(q);co.append(2+c);va.append(-1.)
        ro.append(q);co.append(2+nc+sg[s]);va.append(1.);q+=1
    for s,t,v in P:
        ro+=[q]*3;co+=[2+nc+sg[s],2+nc+sg[t],0];va+=[-1.,-1.,v];q+=1
    for i in range(nc):
        if lb[i]>1e-6:ro+=[q]*2;co+=[2+i,0];va+=[-1.,lb[i]];q+=1
    A2=csr_matrix((va,(ro,co)),shape=(q,nv));ob=np.zeros(nv);ob[-1]=1;eq=np.zeros(nv);eq[:2]=1
    Q=linprog(ob,A_ub=vstack([A1,A2]).tocsr(),b_ub=np.zeros(m+q),A_eq=csr_matrix(eq),b_eq=[1],bounds=[(0,None)]*(nv-1)+[(None,None)],method='highs-ipm');x=Q.x
    c=A1[:,:2+nc]@x[:2+nc];tf=np.zeros(nv);
    print('t1 %.3f t2 %.3f n %d slope %.5f thm1 %.3f pairs %d turning-only %.4f %s %.0fs'%(t1,t2,n,1/x[-1],x[1],len(P),3/(.5+best_cycle(g,T)[0]),best_cycle(g,c)[1][:24],time.time()-t0),flush=True);return x
if __name__=='__main__':
    n=int(sys.argv[1])
    from multiprocessing import Pool
    pts=[tuple(float(v) for v in a.split(',')) for a in sys.argv[2:]]
    with Pool(3) as p:p.starmap(solve,[(a,b,n) for a,b in pts],chunksize=1)
