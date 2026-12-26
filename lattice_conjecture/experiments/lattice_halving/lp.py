import itertools,sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from cyc import V,ax,sg,DG,turn,ok
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def rays(d):
    """angle (units 60deg) of projected letter c seen along d"""
    A={0:0}
    for c in range(1,6):
        if c==1:A[c]=3
        else:A[c]=turn(0,c,d)%6
    return A
def typ(a,b,A):   # vertex with incoming a, outgoing b -> rays at site: a^1 and b (unordered angles)
    return tuple(sorted((A[a^1],A[b])))
def cls(T):       # direction class in units 1/6 (30 deg), mod 6
    x,y=T
    # chord from midpoint of ray x to midpoint of ray y : direction
    import math
    p=(math.cos(y*math.pi/3)-math.cos(x*math.pi/3),math.sin(y*math.pi/3)-math.sin(x*math.pi/3))
    return round(math.degrees(math.atan2(p[1],p[0]))/30)%6
def interact(S,T):
    if S==T:return False
    if set(S)&set(T):return True
    a,b=S;c,e=T
    return (a<c<b)!=(a<e<b)
def solve(n,axisw=None,verbose=True):
    W=[()]
    for _ in range(n):W=[w+(c,) for w in W for c in range(6) if ok(w+(c,))]
    ix={w:i for i,w in enumerate(W)}
    types=list(itertools.combinations(range(6),2)); ti={t:i for i,t in enumerate(types)}
    nT=len(types); R=[rays(d) for d in DG]
    # vars: w_d(4), w_axis, phi[d][st][type], pot[state], aux per (d,st,p,e,n) , lam
    trip=[t for t in itertools.product(range(6),repeat=3) if ok(t)]; tix={t:i for i,t in enumerate(trip)}
    oW=0;oX=4;oP=5;oQ=oP+8*nT;oA=oQ+len(W);oL=oA+8*len(trip);N=oL+1
    rows=[];rhs=[]
    def add(dic,b):rows.append(dic);rhs.append(b)
    for di,d in enumerate(DG):
        for st in(0,1):
            for S in types:
                for T in types:
                    if interact(S,T):
                        dd=((cls(T)-cls(S))*(1 if st==0 else -1))%6
                        if dd==0: 
                            print('same class interacting',S,T);dd=0
                        add({oP+(2*di+st)*nT+ti[S]:1,oP+(2*di+st)*nT+ti[T]:-1,oW+di:-(6-dd)/6 if dd else 0},0)
            for tr in trip:
                p,e,m=tr;a=oA+(2*di+st)*len(trip)+tix[tr]
                lev=(1 if dot(V[e],d)>0 else -1)/3; t=(turn(p,e,d)+turn(e,m,d))/6*(1 if st==0 else -1)
                T1,T2=typ(p,e,R[di]),typ(e,m,R[di])
                for s in(1,-1):
                    q={a:-1,oW+di:s*(lev-t)}
                    for k,v in((oP+(2*di+st)*nT+ti[T2],s),(oP+(2*di+st)*nT+ti[T1],-s)):q[k]=q.get(k,0)+v
                    add(q,0)
    for w in W:
        for c in range(6):
            x=w+(c,)
            if x[1:] in ix and ok(x):
                m=n//2;tr=x[m-1:m+2]
                q={oQ+ix[w]:1,oL:-1}
                q[oQ+ix[x[1:]]]=q.get(oQ+ix[x[1:]],0)-1
                for j in range(8):q[oA+j*len(trip)+tix[tr]]=.5
                q[oX]=1/6+(1/6 if x[m]!=x[m+1] else 0)
                add(q,0)
    M=lil_matrix((len(rows),N))
    for i,q in enumerate(rows):
        for k,v in q.items():M[i,k]=v
    Aeq=lil_matrix((1,N));Aeq[0,:5]=1
    b=[(0,1)]*5+[(None,None)]*(8*nT+len(W))+[(0,None)]*(8*len(trip))+[(None,None)]
    c=np.zeros(N);c[oL]=1
    r=linprog(c,A_ub=M.tocsr(),b_ub=rhs,A_eq=Aeq.tocsr(),b_eq=[1],bounds=b,method='highs')
    print('window',n,'alpha <=',r.fun,'L => Len >=',1/r.fun,'weights',np.round(r.x[:5],4),flush=True)
    return r,types,oP,nT
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        r,types,oP,nT=solve(n)
    for di in range(1):
        w=r.x[di]
        for st in(0,1):print('RL'[st],{t:round(r.x[oP+(2*di+st)*nT+i]/w*6,3) for i,t in enumerate(types)} if w>1e-9 else 'unused')
