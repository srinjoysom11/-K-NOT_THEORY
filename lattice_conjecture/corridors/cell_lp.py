"""Cell payments: f(local shape of a cell, side) >= 0, any function of r edges each way. Chains enumerated; LP with cuts."""
import sys,time,itertools,numpy as np
from functools import lru_cache
from core import *
from scipy.sparse import csr_matrix,hstack,vstack
# view letters: e w n s u d = 0..5 ; planar symmetry group on 0..3, reversal, z-mirror
def pl(k,refl):
    ro=[0,2,1,3]                                     # cyclic order e n w s
    def m(c):
        if c>3:return c
        i=ro.index(c);i=(-i)%4 if refl else i;return ro[(i+k)%4]
    return tuple(m(c) for c in range(6))
SYM=[pl(k,x) for k in range(4) for x in(0,1)]
@lru_cache(None)
def canon(w):
    b=None
    for x in(w,tuple(c^1 for c in w[::-1])):
        for m in SYM:
            y=tuple(m[c] for c in x)
            if b is None or y<b:b=y
    return b
def mir(w):return tuple(c^1 if c>3 else c for c in w)
AX=[tuple([4,5,0,1,2,3]),tuple([2,3,4,5,0,1]),tuple(range(6))]   # rotate so that axis x,y,z becomes vertical
CL={}
def cid(w):
    w=canon(w);return CL.setdefault(w,len(CL))
def cellclass(e,r):
    """e: 7 letters in view; returns class word (to above) or None"""
    if e[3]<4:
        if e[4]<4:return e[4-r:4+r]
        return None
    if e[2]<4 and e[4]<4:return e[3-r:4+r]
    return None
@lru_cache(None)
def okw(w):return allowed(w) and not boxbad(w)
def okl(w):return all(okw(tuple(w[i:i+7])) for i in range(max(1,len(w)-6)))
RO=[0,2,1,3]
def D(i):return RO[i%4]
def chains(K):
    """yield (s word, t word, ended): words with marks; common part"""
    out=[]
    def rec(s,t,p,last,n):
        # n cells so far; last = common edge just taken
        if n>=K:out.append((tuple(s),tuple(t),False));return
        if last==p:
            out.append((tuple(s)+(D(p+1),),tuple(t)+(D(p),),True))
            rec(s+[D(p)],t+[D(p)],p,p,n+1);rec(s+[D(p+1)],t+[D(p+1)],p,p+1,n+1)
            rec(s+[5,D(p),D(p-1)],t+[D(p),5,D(p-1)],p-1,p-1,n+2)
            rec(s+[D(p+1),4,D(p+1)],t+[4,D(p+1),D(p+1)],p+1,p+1,n+2)
        else:rec(s+[D(p)],t+[D(p)],p,p,n+1)
    rec([D(1),D(0)],[D(0),D(0)],0,0,1)
    return [c for c in out if okl(c[0]) and okl(c[1])]
def contexts(w,l,r):
    L=[tuple(w)]
    for _ in range(l):L=[(c,)+x for x in L for c in range(6) if okw(((c,)+x)[:7])]
    for _ in range(r):L=[x+(c,) for x in L for c in range(6) if okw((x+(c,))[-7:])]
    return L
def cells(w,l,core,ended,r):
    """class ids of the chain cells. w = ctx + core + ctx; core starts at index l; its first cell is after core edge 0"""
    out=[];a=l;b=l+len(core)-1                         # core edges a..b
    i=a
    hz=[j for j in range(a,b+1) if w[j]<4]
    for j,k in zip(hz,hz[1:]):
        if k==j+1:out.append(w[j+1-r:j+1+r])
        else:out.append(w[j+1-r:j+2+r])
    return out
def build(K,r):
    rows=set();ny=0
    for s,t,en in chains(K):
        for W,side in((s,0),(t,1)):
            seen=set()
            for w in contexts(W,r-1 if r>1 else 0,r-1 if r>1 else 0):
                v=mir(w) if side else w
                seen.add(tuple(sorted(cid(x) for x in cells(v,r-1,W,en,r))))
            for x in seen:rows.add((ny,side,x))
        ny+=1
    return rows,ny
def feat(g,r):
    I=[];J=[]
    for i,e in enumerate(g.E):
        for m in AX:
            v=tuple(m[c] for c in e)
            for x in(v,mir(v)):
                c=cellclass(x,r)
                if c is not None:I.append(i);J.append(cid(c))
    return I,J
def run(K,r,verbose=1):
    t0=time.time();g=G(7);F=dict(np.load('feat.npz'));C=np.array([e[3]!=e[4] for e in g.E]);m=len(g.E);n=len(g.W)
    I,J=feat(g,r);rows,ny=build(K,r);nc=len(CL);P=csr_matrix((np.ones(len(I)),(I,J)),shape=(m,nc))
    # variables: w,b,f(nc),y(ny),pot(n),t
    rr=np.arange(m)
    A1=hstack([csr_matrix(((.5+F['T'])/3)[:,None]),csr_matrix(((1+C)/6)[:,None]),P/3,csr_matrix((m,ny)),coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[rr,rr],np.r_[g.u,g.v])),shape=(m,n)),csr_matrix(-np.ones((m,1)))]).tocsr()
    nv=A1.shape[1];ro=[];co=[];va=[];rows=sorted(rows)
    for q,(y,side,x) in enumerate(rows):                # side 0: sum f >= y ; side 1: sum f >= w/4-y
        for c in x:ro.append(q);co.append(2+c);va.append(-1.)
        ro.append(q);co.append(2+nc+y);va.append(1. if side==0 else -1.)
        if side:ro.append(q);co.append(0);va.append(.25)
    A2=csr_matrix((va,(ro,co)),shape=(len(rows),nv))
    print('K',K,'r',r,'classes',nc,'chains',ny,'chain rows',len(rows),'build %.0fs'%(time.time()-t0),flush=True)
    ob=np.zeros(nv);ob[-1]=1;e=np.zeros(nv);e[0]=e[1]=1
    Q=linprog(ob,A_ub=vstack([A1,A2]).tocsr(),b_ub=np.zeros(m+len(rows)),A_eq=csr_matrix(e),b_eq=[1],bounds=[(0,None)]*(nv-1)+[(None,None)],method='highs-ipm',options=dict(time_limit=400))
    x=Q.x
    if x is None:print(Q.message);return
    global LAST;LAST=(g,Q,A1,A2,rows,m)
    c=(A1[:,:2+nc]@x[:2+nc]);mm,cy=best_cycle(g,c)
    print('K',K,'r',r,'slope %.5f'%(1/x[-1]),'theorem1 weight %.4f'%x[1],'blocker',cy,1/mm,'%.0fs'%(time.time()-t0),flush=True)
    return x
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
