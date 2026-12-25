"""Largest lambda with slope 4: two-strand payments for all chains, plus joint payments in 2x2x2 blocks for one-edge contacts (chain 0)."""
import sharp_lp as s4,sys,time,itertools
from sharp_lp import *
V3=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]          # e w n s u d
S48=[]
for p in itertools.permutations(range(3)):
    for sg in itertools.product((1,-1),repeat=3):
        S48.append(lambda v,p=p,sg=sg:tuple(sg[i]*v[p[i]] for i in range(3)))
neg=lambda v:tuple(-x for x in v)
H={};O={}
@lru_cache(None)
def hc(a,b,c,q):                                                 # edge word a,b,c and quadrant q (vector, 0 along b)
    k=min(min((m(a),m(b),m(c),m(q)),(m(neg(c)),m(neg(b)),m(neg(a)),m(q))) for m in S48);return H.setdefault(k,len(H))
@lru_cache(None)
def oc(a,b,o):                                                   # site with in-edge a, out-edge b, octant o
    k=min(min((m(a),m(b),m(o)),(m(neg(b)),m(neg(a)),m(o))) for m in S48);return O.setdefault(k,len(O))
SG=list(itertools.product((1,-1),repeat=3))
def quads(b):return [q for q in itertools.product((1,0,-1),repeat=3) if all((q[i]==0)==(b[i]!=0) for i in range(3))]
def canonmask(mask,P,ed,cache={}):
    if not cache:
        ix={frozenset((p,q)):k for k,(p,q,i) in enumerate(ed)};cache['g']=[]
        for m in S48:
            f=lambda p:tuple((x+1)//2 for x in m(tuple(2*y-1 for y in p)))
            cache['g'].append([ix[frozenset((f(p),f(q)))] for p,q,i in ed])
    return all(sum(1<<g[k] for k in range(12) if mask>>k&1)>=mask for g in cache['g'])
def windows():
    P=list(itertools.product((0,1),repeat=3));ed=[(p,tuple(p[j]+(j==i) for j in range(3)),i) for p in P for i in range(3) if p[i]==0]
    rows={}
    for mask in range(0,4096):
        nb={p:[] for p in P}
        for k,(p,q,i) in enumerate(ed):
            if mask>>k&1:
                d=tuple(int(j==i) for j in range(3));nb[p].append(d);nb[q].append(neg(d))
        if max(map(len,nb.values()))>2 or not canonmask(mask,P,ed):continue
        E=[ed[k] for k in range(12) if mask>>k&1];bad=False
        for p,q,i in E:                                           # a,b,-a around a square: not in a shortest polygon
            d=tuple(int(j==i) for j in range(3))
            if any(x in nb[q] for x in nb[p] if x!=d):bad=True;break
        if bad:continue
        par=[(e,f) for e,f in itertools.combinations(E,2) if e[2]==f[2] and sum(abs(e[0][j]-f[0][j]) for j in range(3))==1]
        opt=[]
        for p in P:
            out=[tuple((1 if p[i] else -1) if j==i else 0 for j in range(3)) for i in range(3)];n=nb[p]
            opt.append([None]+[tuple(x) for x in itertools.combinations(out,2)] if not n else [(n[0],x) for x in out] if len(n)==1 else [tuple(n)])
        # empty / passing sites that touch no inner edge: take None (pays nothing) - the worst case
        for st in itertools.product(*opt):
            S=dict(zip(P,st));W={}
            ok=True
            for p,q,i in E:
                d=tuple(int(j==i) for j in range(3));a=[x for x in S[p] if x!=d][0];c=[x for x in S[q] if x!=neg(d)][0]
                w=(neg(a),d,c);W[p,i]=w
                if w[0]==neg(w[2]) and a==c:ok=False              # U
            if not ok:continue
            n=0
            for e,f in par:
                A=tuple(f[0][j]-e[0][j] for j in range(3));x=W[e[0],e[2]];y=W[f[0],f[2]]
                for s,t in((x,y),(y,x)):
                    if t[0]==t[1]==t[2] and s[0]==s[2] and s[0]!=s[1] and sum(u*v for u,v in zip(s[0],A))==0:n+=1
            r={}
            for p,q,i in E:
                d=tuple(int(j==i) for j in range(3));w=W[p,i];qq=tuple(0 if j==i else (-1 if p[j] else 1) for j in range(3));k=('h',hc(*w,qq));r[k]=r.get(k,0)+1
            for p in P:
                if S[p]:
                    a,b=S[p];k=('o',oc(neg(a),b,tuple(-1 if z else 1 for z in p)));r[k]=r.get(k,0)+1
            k=tuple(sorted(r.items()));rows[k]=max(rows.get(k,0),n)
    return rows
def solve(K,r,use=True):
    t0=time.time();WR=windows() if use else {}
    print('block rows',len(WR),'most contacts in a block',max(WR.values(),default=0),'%.0fs'%(time.time()-t0),flush=True)
    g=G(7);F=dict(np.load('feat.npz'));m=len(g.E);n=len(g.W);I,J=feat(g,r);rows,ny=build(K,r);nc=len(CL);rows=sorted(rows);rr=np.arange(m)
    P=csr_matrix((np.ones(len(I)),(I,J)),shape=(m,nc));hi=[];oi=[]
    for i,e in enumerate(g.E):
        a,b,c=V3[e[2]],V3[e[3]],V3[e[4]]
        for q in quads(b):hi.append((i,hc(a,b,c,q)))
        for o in SG:oi.append((i,oc(b,c,o)))
    nh,no=len(H),len(O);mk=lambda L,k:csr_matrix((np.ones(len(L)),tuple(zip(*L))),shape=(m,k))
    pot=coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[rr,rr],np.r_[g.u,g.v])),shape=(m,n))
    # columns: lam0 lam1 | f | y | h | o | pot
    A1=hstack([csr_matrix((m,2)),P,csr_matrix((m,ny)),mk(hi,nh),mk(oi,no),pot]).tocsr();ro=[];co=[];va=[]
    for q,(y,side,x) in enumerate(rows):
        for c in x:ro.append(q);co.append(2+c);va.append(-1.)
        ro.append(q);co.append(2+nc+y);va.append(1. if side==0 else -1.)
        if side:
            ro.append(q);co.append(0);va.append(.25)
            if y>0:ro.append(q);co.append(1);va.append(.25)
    q0=len(rows);b0=2+nc+ny
    for k,cnt in WR.items():
        for (z,c),v in k:ro.append(q0);co.append(b0+c+(nh if z=='o' else 0));va.append(-float(v))
        ro.append(q0);co.append(1);va.append(cnt/8);q0+=1
    A2=csr_matrix((va,(ro,co)),shape=(q0,A1.shape[1]));ob=np.zeros(A1.shape[1]);ob[:2]=-1
    bd=[(0,None)]*(2+nc+ny)+[(None,None)]*(nh+no+n)              # block payments may be negative
    if not use:bd[1]=(0,0)
    Q=linprog(ob,A_ub=vstack([A1,A2]).tocsr(),b_ub=np.r_[.25-F['T'],np.zeros(q0)],bounds=bd,method='highs-ipm',options=dict(time_limit=400))
    if Q.x is None:print(Q.message);return
    print('K',K,'r',r,'classes h,o',nh,no,'LAMBDA %.5f'%(-Q.fun),'two-strand part %.4f block part %.4f'%tuple(Q.x[:2]),'%.0fs'%(time.time()-t0),flush=True);return Q,g,A1,A2,rows,WR
if __name__=='__main__':
    solve(int(sys.argv[1]),int(sys.argv[2]))
