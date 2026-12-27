"""Loss of the window version: LP over the pieces of m consecutive sites only, for S = periodic shape repeated. Mean over window positions."""
import sys,time,numpy as np
from collections import defaultdict
import strand_limit as slp
from strand_limit import V,Lt,ST,lpsolve
def win(n,w,P,a,m,on,pos):
    I=[];K=[];X=[];lo=[];up=[];by=defaultdict(list)
    for p in P:by[p[0]].append(p)
    Q=[(t,p) for t in range(a,a+m) for p in by[t%n]];nv=len(Q);ob=[p[3] for _,p in Q];pts={};G=defaultdict(dict)
    def row(d,l,u):
        i=len(up)
        for k,v in d.items():I.append(i);K.append(k);X.append(v)
        lo.append(l);up.append(u)
    for j,(t,(i,c,k,v,q,_s)) in enumerate(Q):
        for x,y,z,f in q:
            r=(x+pos[t][0],y+pos[t][1],z+pos[t][2])
            if r not in pts:pts[r]=nv;nv+=15;ob+=[0]*15
            G[t,c,r,'s' if f&64 else 'e',f&63][j]=1.
    S=defaultdict(list)
    for g in G:
        if g[3]=='s':S[g[:3]].append(g)
    for (t,c,r,kd,f),d in G.items():
        a_=pts[r];d=dict(d)
        if kd=='s':d[a_+ST.index(f)]=-1.
        else:
            for g in S[t,c,r]:
                if g[4]&f:
                    for j in G[g]:
                        if G[g][j]==1.:d[j]=1.
            for s,x in enumerate(ST):
                if x&f:d[a_+s]=-1.
        row(d,-np.inf,0.)
    for p,a_ in pts.items():
        row({a_+s:1. for s in range(15)},-np.inf,1.)
        for e in range(6):
            q=tuple(p[k]+V[e][k] for k in range(3))
            if q in on:row({a_+s:1. for s,x in enumerate(ST) if x>>e&1},0.,0.)
            elif q in pts and e%2==0:
                d=defaultdict(float)
                for s,x in enumerate(ST):
                    if x>>e&1:d[a_+s]+=1
                    if x>>(e^1)&1:d[pts[q]+s]-=1
                row(d,0.,0.)
    x,v=lpsolve(ob,I,K,X,lo,up,nv);return v,[p[5] for _,p in Q],[p[3] for _,p in Q],x
if __name__=='__main__':
    b=slp.Bin(sys.argv[1]);M=list(map(int,sys.argv[2].split(',')))
    for w in sys.argv[3:]:
        t=time.time();full,tj,_,_,P=slp.bound(b,w);n=len(w);N=n+max(M)+1
        pos=[(0,0,0)]
        for c in w*((N+30)//n+1):pos.append(tuple(x+y for x,y in zip(pos[-1],V[Lt.index(c)])))
        D=pos[n];on=set(pos)|{tuple(p[k]-j*D[k] for k in range(3)) for j in range(1,20) for p in pos[:n]}
        R=[tj+np.mean([win(n,w,P,a,m,on,pos) for a in range(n)])/m/.75 for m in M]
        print(w,'joints %.4f full %.4f |'%(tj,full),' '.join('m%d %.4f'%x for x in zip(M,R)),'%.0fs'%(time.time()-t),flush=True)
