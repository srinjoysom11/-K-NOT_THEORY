"""Repeating packings where every a,a,a edge has all four a,b,a neighbours and every a,b,a edge has a,a,a on both sides."""
LEM=[]
import os,sys,itertools,time,threading
from pysat.solvers import Cadical153,Glucose4
def solve(T,dens,tl=25,strictrun=True,forb=[]):
    n=[0];cl=[]
    def new():n[0]+=1;return n[0]
    P=list(itertools.product(*map(range,T)));U=[(1,0,0),(0,1,0),(0,0,1)]
    add=lambda p,q,s=1:tuple((a+s*b)%t for a,b,t in zip(p,q,T))
    E={(p,i):new() for p in P for i in range(3)}
    ev=lambda p,d:E[(p if d[1]>0 else add(p,U[d[0]],-1)),d[0]]
    D=[(i,s) for i in range(3) for s in(1,-1)]
    for p in P:
        v=[ev(p,d) for d in D]
        for t in itertools.combinations(v,3):cl.append([-x for x in t])
        for x in v:cl.append([-x]+[y for y in v if y!=x])
    def both(a,b):
        z=new();cl.extend([[-z,a],[-z,b],[z,-a,-b]]);return z
    S={};J={}
    for p in P:
        for i in range(3):
            q=add(p,U[i]);S[p,i]=both(both(E[p,i],ev(p,(i,-1))),ev(q,(i,1)))
            for j in range(3):
                if j==i:continue
                L=[both(both(E[p,i],ev(p,(j,-s))),ev(q,(j,s))) for s in(1,-1)];z=new();cl.extend([[-x,z] for x in L]+[[-z]+L]);J[p,i,j]=z
                for s in(1,-1):cl.append([-E[p,i],-ev(p,(j,s)),-ev(q,(j,s))])
    for (p,i),z in S.items():
        for j in range(3):
            if j!=i:
                k=3-i-j
                for s in(1,-1):cl.append([-z,J[add(p,U[k],s),i,j]])
    for (p,i,j),z in J.items():
        for s in(1,-1):cl.append([-z,S[add(p,U[3-i-j],s),i]])
    if strictrun:                                                # after a jog the strand goes on straight
        for (p,i,j),z in J.items():
            q=add(p,U[i])
            for s in(1,-1):
                cl.append([-E[p,i],-ev(p,(j,-s)),-ev(q,(j,s)),ev(add(p,U[j],-s),(j,-s))]);cl.append([-E[p,i],-ev(p,(j,-s)),-ev(q,(j,s)),ev(add(q,U[j],s),(j,s))])
    cl.append([S[P[0],0]])
    import os
    if os.environ.get('EMAX'):
        from pysat.card import CardEnc,EncType
        ce=CardEnc.atmost(lits=list(E.values()),bound=int(os.environ['EMAX']),top_id=n[0],encoding=EncType.seqcounter);cl+=ce.clauses
    s=Glucose4(bootstrap_with=cl);t1=time.time();it=0
    from core import allowed,boxbad
    nm='ewnsud';vec={'e':(0,1),'w':(0,-1),'n':(1,1),'s':(1,-1),'u':(2,1),'d':(2,-1)};PM=[(a,b) for a in itertools.permutations(range(3)) for b in itertools.product((1,-1),repeat=3)]
    def forbid(p,w,free=None):                                              # no translate or symmetric copy (when the torus allows it) of the path w
        for a,b in PM:
            if any(T[a[k]]!=T[k] for k in range(3)):continue
            ds=[(a[vec[c][0]],vec[c][1]*b[vec[c][0]]) for c in w]
            for q in P:
                z=q;c=set()
                for d in ds:c.add(-ev(z,d));z=add(z,U[d[0]],d[1])
                if free is not None:                      # free = index of the corner in w that is flipped: its other vertex must be used
                    z=q
                    for k in range(free-1):z=add(z,U[ds[k][0]],ds[k][1])
                    z=add(z,U[ds[free][0]],ds[free][1]);c|={ev(z,d) for d in D}
                s.add_clause(list(c))
    while 1:
        it+=1;tm=threading.Timer(max(.1,tl-(time.time()-t1)),lambda:s.interrupt());tm.start();r=s.solve_limited(expect_interrupt=True);tm.cancel();s.clear_interrupt()
        if not r:return r,it
        m=set(x for x in s.get_model() if x>0);ED=[k for k,v in E.items() if v in m];nb={}
        for p,i in ED:nb.setdefault(p,[]).append((i,1));nb.setdefault(add(p,U[i]),[]).append((i,-1))
        L=[];seen=set();LT={(0,1):'e',(0,-1):'w',(1,1):'n',(1,-1):'s',(2,1):'u',(2,-1):'d'}
        for p in P:
            if p in seen or p not in nb:continue
            q=p;d=nb[p][0];w=''
            while 1:
                seen.add(q);w+=LT[d];q=add(q,U[d[0]],d[1])
                if q==p:break
                d=[x for x in nb[q] if x!=(d[0],-d[1])][0]
            L.append((p,w))
        bad=set();fl=set();ns=set(nb)
        for p,w in L:
            if all(w.count(a)==w.count(b) for a,b in('ew','ns','ud')):bad.add(w)
            W=w*(1+7//len(w)+1)
            for i in range(len(w)):
                y=W[i:i+7]
                if len(y)==7:
                    c=tuple('ewnsud'.index(z) for z in y)
                    if not allowed(c) or boxbad(c):
                        bad.add(y)
        for p,w in L:                                         # flips into a free vertex that make a short-cut
            pts=[p]
            for c in w:pts.append(add(pts[-1],U[vec[c][0]],vec[c][1]))
            n0=len(w);W=w*(20//n0+3)
            for i in range(n0):
                a,b=w[i-1],w[i]                                # corner at pts[i]
                if vec[a][0]==vec[b][0]:continue
                x=add(pts[i],U[vec[a][0]],-vec[a][1]);x=add(x,U[vec[b][0]],vec[b][1])
                if x in ns:continue
                k=i+n0*(6//n0+1);hit=None
                for ln in range(3,8):
                    for st in range(k-ln+1,k):                 # window contains k-1,k
                        y=W[st:st+ln];f=k-st
                        if not(1<=f<ln):continue
                        z=y[:f-1]+b+a+y[f+1:];c=tuple('ewnsud'.index(q) for q in z)
                        if boxbad(c) or any(c[u]==c[u+2]^1 for u in range(ln-2)) or any(c[u]==c[u+1]^1 for u in range(ln-1)):hit=(y,f);break
                    if hit:break
                if hit:fl.add(hit)
        pats=[]
        if not bad and not fl:
            import subprocess
            import random,box as BX
            LL=[((q[0]*T[1]+q[1])*T[2]+q[2],w) for q,w in L];KK=tuple(2 if t<8 else 1 for t in T);NN=[t*k for t,k in zip(T,KK)];o=['none'];best=10**9
            for bs,cnt,sec in((3,6,.2),(4,8,.4),(5,10,1.),(6,8,3),(7,6,8),(8,4,25)):
                for _ in range(cnt):
                    N2,oo=BX.blk(T,LL,KK);r=subprocess.run(['./redb',*map(str,N2),str(sec),str(random.randrange(10**6))]+oo,env=dict(os.environ,BOX=','.join(map(str,(bs,)*3+tuple(random.randrange(z) for z in N2)))),capture_output=True,text=True).stdout.split('\n')
                    if r[0].startswith('none') or len(r)<2:continue
                    pt=set()
                    for z in r[1].split():
                        z=int(z);s0=z//8;x=(s0//(N2[1]*N2[2])%T[0],s0//N2[2]%N2[1]%T[1],s0%N2[2]%T[2]);pt.add(((x[0]*T[1]+x[1])*T[2]+x[2])*8+z%8)
                    if len(pt)<best:best=len(pt);o=[r[0],' '.join(map(str,pt))]
                if best<10**9:break
            print('   round',it,'E',len(ED),'box',bs,o[0],flush=True)
            if not o[0].startswith('none'):
                pats=[[int(z) for z in o[1].split()]];LEM.append((T,o[0],pats[0]))
        if not bad and not fl and not pats:return True,(len(ED),len(P),sum(v in m for v in S.values()),sum(v in m for v in J.values()),L,it)
        for w in bad:forbid(None,w)
        for w,f in fl:forbid(None,w,f)
        for pt in pats:                                       # forbid the pattern: all symmetries of the torus, all translates
            it2=[((z//8//(T[1]*T[2]),z//8//T[2]%T[1],z//8%T[2]),z%8) for z in pt];done=set()
            for a,b in PM:
                if any(T[a[k]]!=T[k] for k in range(3)):continue
                def mp(p):
                    r=[0]*3
                    for k in range(3):r[a[k]]=p[k]*b[k]
                    return tuple(r)
                im=[(mp(p),None if d==7 else (a[d>>1],(1 if d%2==0 else -1)*b[d>>1])) for p,d in it2]
                for q in P:
                    c=set()
                    for p,d in im:
                        z=add(p,q)
                        if d is None:c|={ev(z,x) for x in D}
                        else:c.add(-ev(z,d))
                    c=frozenset(c)
                    if c not in done:done.add(c);s.add_clause(list(c))
if __name__=='__main__':
    t0=time.time()
    for T in itertools.combinations_with_replacement(range(3,9),3):
        for st in(True,False):
            r,x=solve(T,0,12,st)
            if r is None:print(T,st,'time out',flush=True)
            if r:print(T,st,'E %d sites %d straight %d jogs %d'%x[:4],' '.join('%d %s'%(p[0]+T[0]*(p[1]+T[1]*p[2]),w) for p,w in x[4]),flush=True)
        if time.time()-t0>95:print('stopped at',T);break
