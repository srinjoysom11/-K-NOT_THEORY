"""Two-strand payments plus an extra payment h of the strand u that forces a sharp corner to be cut.
Chains in which a corner is cut only because of a third strand u: f(s)+f(t)+H >= 1/4, H <= h(u) for every possible cell of u."""
import sharp_lp_pairs as s5,sys
from sharp_lp_pairs import *
def rowsets(K,r):
    out={};
    for ci,(s,t,en) in enumerate(chains(K)):
        for side,W in((0,s),(1,t)):
            for w in contexts(W,CTX,CTX):
                a0,b0=CTX,CTX+len(W)-1;cs=[c for c in cellsof(w) if c[0]>=a0 and c[1]<=b0]
                P=tuple(bool(sharp(w,c[0],c[1])) for c in cs);Z=tuple(c[3] in(1,-1) for c in cs);v=mir(w) if side else w
                out.setdefault(ci,({},{}))[side].setdefault((P,Z),set()).add(tuple(sorted(cid(x) for x in cells(v,CTX,W,en,r))))
    return out
def run(K,r,third=True,cascade=False):
    g=G(7);F=dict(np.load('feat.npz'));m=len(g.E);n=len(g.W);C=np.array([e[3]!=e[4] for e in g.E]);I,J=feat(g,r);RS=rowsets(K,r);nc=len(CL);inv={v:k for k,v in CL.items()}
    # classes of cells that turn and are not surely sharp
    U=[]
    for c in range(nc):
        w=inv[c];mid=len(w)//2
        for a,b,l,t in cellsof(w):
            if (len(w)==2*r and a==r-1 and b==r) or (len(w)>2*r and a<r and b>=r and b==a+len(w)-2*r+1):
                if t in(1,-1) and sharp(w,a,b) is not True:U.append(c)
    U=sorted(set(U));P=csr_matrix((np.ones(len(I)),(I,J)),shape=(m,nc));rr=np.arange(m);R=[];ny=0;k3=0
    for ci,(A,B) in RS.items():
        for (p,z),X in A.items():
            for (q,yy),Y in B.items():
                bad=[(a and not c and True) if False else ((a and (c or not d)) or (c and (a or not b))) for a,b,c,d in zip(p,z,q,yy)]
                th=any(bad)
                if th and not third:continue
                k3+=th
                for x in X:R.append((ny,0,x,th))
                for x in Y:R.append((ny,1,x,th))
                ny+=1
    # columns w,b,f,h,y,H,pot,t ; f and h both are paid on every side of every cell
    pot=coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[rr,rr],np.r_[g.u,g.v])),shape=(m,n))
    A1=hstack([csr_matrix(((.5+F['T'])/3)[:,None]),csr_matrix(((1+C)/6)[:,None]),P/3,P/3,csr_matrix((m,ny+1)),pot,csr_matrix(-np.ones((m,1)))]).tocsr();ro=[];co=[];va=[];q=0
    def put(c,v):ro.append(q);co.append(c);va.append(v)
    R=sorted(set(R))
    for y,side,x,th in R:
        for c in x:put(2+c,-1.)
        put(2+2*nc+y,1. if side==0 else -1.)
        if side:
            put(0,.25)
            if th and not cascade:put(2+2*nc+ny,-1.)
        q+=1
    for c in U:put(2+2*nc+ny,1.);put(2+nc+c,-1.);q+=1
    A2=csr_matrix((va,(ro,co)),shape=(q,A1.shape[1]));nv=A1.shape[1];ob=np.zeros(nv);ob[-1]=1;e=np.zeros(nv);e[:2]=1
    Q=linprog(ob,A_ub=vstack([A1,A2]).tocsr(),b_ub=np.zeros(m+q),A_eq=csr_matrix(e),b_eq=[1],bounds=[(0,None)]*(nv-1-n)+[(None,None)]*(n+1),method='highs-ipm',options=dict(time_limit=300))
    print('K',K,'r',r,'third',third,'chain types',ny,'with third strand',k3,'classes of u',len(U),'slope %.5f'%(1/Q.x[-1]) if Q.x is not None else Q.message,'H %.4f w %.3f'%(Q.x[2+2*nc+ny]/max(Q.x[0],1e-9),Q.x[0]) if Q.x is not None else '',flush=True)
if __name__=='__main__':
    for K,r in((4,3),(5,3)):
        for th,ca in((False,False),(True,False),(True,True)):run(K,r,th,ca)
