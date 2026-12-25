import cell_lp as e1, sys, time
from cell_lp import *
def turn(a,b):                                    # +1 left, -1 right, 0 straight ; order e n w s
    i,j=RO.index(a),RO.index(b);d=(j-i)%4;return {0:0,1:1,3:-1,2:2}[d]
def cellsof(w):
    """cells inside the word: (index of in-edge, index of out-edge, run, turn)"""
    h=[i for i,c in enumerate(w) if c<4];return [(a,b,b-a-1,turn(w[a],w[b])) for a,b in zip(h,h[1:])]
def sharp(w,a,b):
    """step 1, for the cell between edges a and b; None if the word is too short to decide"""
    cs=cellsof(w);k=[q for q,c in enumerate(cs) if c[0]==a][0];l,t=cs[k][2:]
    if t not in(1,-1) or l>1:return False
    und=False
    for q,out in((k-1,w[:a][::-1]),(k+1,w[b+1:])):
        if 0<=q<len(cs):
            L,T=cs[q][2:]
            good=(L==0 and T==0) or (L==1 and T==t) if l==0 else not(L==0 and T==-t)
            if not good:return False
        else:                                       # neighbour cell not complete in the word: only vertical letters seen, or nothing
            n=len(out)
            if l==0:
                if n>=2:return False                 # run of two or more
                und=True
            elif n==0:und=True                      # a visible vertical letter means run>=1, harmless
    return None if und else True
CTX=2
def build(K,r,only_step1=True):
    rows=set();ny=0;kept=0
    for s,t,en in chains(K):
        R=[]
        for W,side in((s,0),(t,1)):
            seen=set()
            for w in contexts(W,CTX,CTX):
                if only_step1:
                    a0,b0=CTX,CTX+len(W)-1
                    if any(sharp(w,a,b) for a,b,l,tt in cellsof(w) if a>=a0 and b<=b0):continue
                v=mir(w) if side else w
                seen.add(tuple(sorted(cid(x) for x in cells(v,CTX,W,en,r))))
            R.append((side,seen))
        if all(x[1] for x in R):                       # both strands possible
            kept+=1
            for side,seen in R:
                for x in seen:rows.add((ny,side,x))
            ny+=1
    print('chains that can cost:',kept,flush=True);return rows,ny

def lam_run(K,r,lams):
    g=G(7);F=dict(np.load('feat.npz'));m=len(g.E);n=len(g.W);I,J=feat(g,r);rows,ny=build(K,r);nc=len(CL);P=csr_matrix((np.ones(len(I)),(I,J)),shape=(m,nc));rows=sorted(rows);rr=np.arange(m)
    pot=coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[rr,rr],np.r_[g.u,g.v])),shape=(m,n))
    # maximise lam: T + payments + potential <= 1/4 on every arc ; payments f>=0 ; sum f(s) >= y , sum f(t) >= lam/4 - y
    A1=hstack([csr_matrix((m,1)),P,csr_matrix((m,ny)),pot]).tocsr();ro=[];co=[];va=[]
    for q,(y,side,x) in enumerate(rows):
        for c in x:ro.append(q);co.append(1+c);va.append(-1.)
        ro.append(q);co.append(1+nc+y);va.append(1. if side==0 else -1.)
        if side:ro.append(q);co.append(0);va.append(.25)
    A2=csr_matrix((va,(ro,co)),shape=(len(rows),A1.shape[1]));ob=np.zeros(A1.shape[1]);ob[0]=-1
    Q=linprog(ob,A_ub=vstack([A1,A2]).tocsr(),b_ub=np.r_[.25-F['T'],np.zeros(len(rows))],bounds=[(0,None)]*(1+nc+ny)+[(None,None)]*n,method='highs-ipm')
    print('K',K,'r',r,'largest lambda for slope 4:',Q.x[0] if Q.x is not None else Q.message,flush=True)
if __name__=='__main__':
    for K,r in((5,2),(5,3),(7,3)):lam_run(K,r,None)
