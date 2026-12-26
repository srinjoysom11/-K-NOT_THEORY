"""Rule LP: random orders; heights = window centre + offset m(cell type, phase class q, structure); offsets, payments and potentials optimised together.
value = bound for (cost of three views)/L ; slope = 3/value. args: K (longest vertical run) D (largest distance) M (offset bound) [box]"""
import sys,time,math,itertools,numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
K,D,M=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]);OPT=sys.argv[4:]
V=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
FX=[1,0,-1,0];FY=[0,1,0,-1]
def face(x,y):return 0 if x>0 else 1 if y>0 else 2 if x<0 else 3
def ang(fi,fo):return round(math.atan2(FY[fo]-FY[fi],FX[fo]-FX[fi])/(math.pi/4))%8
var={};bnd=[]
def new(k,lo=0,hi=None):
    if k not in var:var[k]=len(bnd);bnd.append((lo,hi))
    return var[k]
lam=new('lam',None)
def mvar(turn,dz,q,sg):
    """offset variable and sign, using the symmetries (turn 0 straight, 1 left, -1 right)"""
    c=[]
    for refl in(0,1):
        for fl in(0,1):
            for rev in(0,1):
                t,z,p,s,e=turn,dz,q,sg,1
                if refl:t,s=-t,-s
                if fl:z,s,p,e=-z,-s,3-p,-e
                if rev:t,z=-t,-z
                c.append((t,z,p,s,e))
    r=min(c);k=r[:4]
    if k+(-r[4],) in c:return None,0                      # fixed to 0 by symmetry
    return new(('m',)+k,-M,M),r[4]
# a linear form: dict var->coef plus constant under key None
def rho(cell,B4,sg):
    """k - (reference) for a cell; B4 = 4*(c+zmid/2)-1/2 integer. returns linear form of k"""
    fi,fo,dz=cell;a=ang(fi,fo);t={2:0,1:-1,3:1}[(fo-fi)%4]
    # y=frac(b-sg a/4); q=4y-1/2
    v=B4-sg*a;q=v%4;y=q/4+.125;b=v/4+.125                 # b - sg a/4
    k0=round(b+(-y if y<.5 else 1-y));f={None:float(k0)};i,e=mvar(t,dz,q,sg)
    if i is not None:f[i]=float(e)
    return f
def sub(f,g):
    h=dict(f)
    for k,v in g.items():h[k]=h.get(k,0)-v
    return h
RI=[];RJ=[];RV=[];RB=[]
def le(f):                                                 # f <= 0
    r=len(RB)
    for k,v in f.items():
        if k is not None and v:RI.append(r);RJ.append(k);RV.append(v)
    RB.append(-f.get(None,0.))
def jcost(ci,cj):
    """mean over phase of the joint cost, both structures. cells share the joint edge"""
    key=('J',)+rot(ci,cj)
    if key in var:return var[key]
    ci,cj=key[1:3];h=new(key);ai,aj=ang(*ci[:2]),ang(*cj[:2]);T=(aj-ai+4)%8-4;tot={h:-1.}
    for sg in(1,-1):
        for q in range(4):
            B=q;Bj=B+ci[2]+cj[2]                            # 4*(zmid_j-zmid_i)/2 = dz_i+dz_j
            f=sub(rho(cj,Bj,sg),rho(ci,B,sg));f[None]=f.get(None,0)+sg*(aj-ai-T)/4
            t=new(key+(sg,q));le({**f,t:-1.});le({**{k:-v for k,v in f.items()},t:-1.});tot[t]=.5/4
    le(tot);return h
def rot(ci,cj):
    r=ci[0];g=lambda c:((c[0]-r)%4,(c[1]-r)%4,c[2]);return g(ci),g(cj)
def orders(ci,cj):
    """probabilities of the crossing types 1,2,3 of i (lower) and j (upper) for random orders"""
    fs=ci[:2];ft=cj[:2];sh=[(x,y) for x in(0,1) for y in(0,1) if fs[x]==ft[y]];n=len(sh);P={}
    if n==2 and (fs[0]-fs[1])%4==2:return {}              # both straight along the same line: sorted by level, never cross
    for bits in range(1<<n):
        ps=[float(fs[0]),float(fs[1])];first=0
        for u,(x,y) in enumerate(sh):
            o=1 if bits>>u&1 else -1
            if u==0:first=o
            ps[x]+=.1*o
        lo,hi=min(ps),max(ps);c=sum(lo<y<hi for y in ft)
        if c==1:
            k=(1 if first>0 else 2) if n==2 else 3;P[k]=P.get(k,0)+.5**n
    return P
npair=0
def pairs(cells):
    global npair
    for ci in [c for c in cells if c[0]==0]:
        for cj in cells:
            P=orders(ci,cj)
            if not P:continue
            ai,aj=ang(*ci[:2]),ang(*cj[:2])
            for d in range(1,D+1):
                # zmid_j-zmid_i = |dz_i|/2+d+|dz_j|/2
                sh=abs(ci[2])+abs(cj[2])+2*d;tot={}
                for sg in(1,-1):
                    for q in range(4):
                        f=sub(rho(ci,q,sg),rho(cj,q+sh,sg))    # -(k_j-k_i)
                        for c,p in P.items():
                            K0=math.floor(-sg*(aj-ai)/4)+1 if c==3 else ((4 if (c==1)==(sg==1) else 0)-sg*(aj-ai))//4
                            g=dict(f);g[None]=g.get(None,0)+K0
                            if g[None]+sum(abs(v)*M for k,v in g.items() if k is not None)<=1e-9:continue
                            t=new(('p',ci,cj,d,sg,q,c));le({**g,t:-1.});tot[t]=p/4
                if tot:
                    npair+=1
                    for s,cc in((1,ci),(-1,cj)):
                        v=pay(cc,s,d);tot[v]=tot.get(v,0)-1.
                    le(tot)
def pay(c,s,d):
    """payment of cell c to the strand at distance d above (s=1) / below"""
    t={2:0,1:-1,3:1}[(c[1]-c[0])%4];z=c[2]*s;return new(('P',)+min((t,z),(-t,-z),(-t,z),(t,-z))[:0]+(abs(t),min((z),( -z)) if 0 else abs(z),d))
AXW=[]
def okstep(s,c):
    if s and s[-1]==c^1:return False
    w=s+(c,)
    p=(0,0,0);seen=[p]
    for x in w[::-1]:
        p=tuple(a-b for a,b in zip(p,V[x]))
        if p in seen:return False
        seen.append(p)
    n=0
    for x in w[::-1]:
        if x==c:n+=1
        else:break
    if n>K:return False
    if 'box' in OPT:
        p=(0,0,0)
        P=[p]
        for x in w[::-1]:
            p=tuple(a-b for a,b in zip(p,V[x]));P.append(p)
            if len(P)>=4 and sum(map(abs,p))==1:
                e=sorted(max(q[k] for q in P)-min(q[k] for q in P) for k in range(3))
                if e[1]<=1:return False
    return True
def viewcells(w,A):
    """cells completed in view A inside w: list"""
    b1,b2=(A+1)%3,(A+2)%3;out=[];last=None;z=0
    for x in w:
        v=V[x]
        if v[A]:z+=v[A]
        else:
            f=face(v[b1],v[b2])
            if last is not None:out.append(((last+2)%4,f,z))
            last=f;z=0
    return out
def reduce(w):
    """shortest suffix with a completed cell in each view, plus the unfinished part"""
    st=len(w)
    for A in range(3):
        h=[i for i,x in enumerate(w) if x>>1!=A]
        st=min(st,h[-2] if len(h)>1 else 0)
    if 'box' in OPT or 1:st=min(st,max(0,len(w)-MINL))
    return w[st:]
MINL=4
G48=[]
for pm in itertools.permutations(range(3)):
    for sg in itertools.product((0,1),repeat=3):G48.append(tuple(2*pm[c>>1]+((c&1)^sg[c>>1]) for c in range(6)))
CN={}
def canon(w):
    if w not in CN:CN[w]=min(tuple(m[c] for c in w) for m in G48)
    return CN[w]
t0=time.time()
start=(0,);seen={start};st=[start];arcs=0
def full(w):return all(sum(x>>1!=A for x in w)>=2 for A in range(3))
R0=[]
while st:
    w=st.pop()
    for c in range(6):
        if not okstep(w,c):continue
        x=w+(c,);bad=False;f={lam:-1.}
        for A in range(3):
            if c>>1==A:continue
            L=viewcells(x,A)
            if L and L[-1][0]==L[-1][1]:bad=True;break         # reversal: left out in this test
            if full(w):
                j=L[-1];i=L[-2]
                v=jcost(i,j);f[v]=f.get(v,0)+1
                for s in(1,-1):
                    for d in range(1,D+1):v=pay(j,s,d);f[v]=f.get(v,0)+1
        if bad:continue
        y=canon(reduce(x))
        if full(w):
            a,b=new(('h',canon(w)),None),new(('h',y),None);f[a]=f.get(a,0)+1;f[b]=f.get(b,0)-1;le(f);arcs+=1
        if y not in seen:seen.add(y);st.append(y)
print('states',len(seen),'arcs',arcs,'%.0fs'%(time.time()-t0),flush=True)
cells=[(a,b,z) for a in range(4) for b in range(4) if a!=b for z in range(-K,K+1)];pairs(cells)
ob=np.zeros(len(bnd));ob[lam]=1;A=csr_matrix((RV,(RI,RJ)),shape=(len(RB),len(bnd)));print('LP',A.shape,'pairs',npair,'%.0fs'%(time.time()-t0),flush=True)
def solve(B):
    Q=linprog(ob,A_ub=A,b_ub=RB,bounds=B,method='highs-ipm');assert Q.status==0,Q.message;return Q
if 'nofix' not in OPT:
    B=[(0,0) if isinstance(k,tuple) and k[0]=='m' else bnd[i] for k,i in var.items()];Q=solve(B);print('fixed window rule: value %.5f slope %.4f'%(Q.fun,3/Q.fun),'%.0fs'%(time.time()-t0),flush=True)
Q=solve(bnd);print('best rule: value %.5f slope %.4f'%(Q.fun,3/Q.fun),'%.0fs'%(time.time()-t0),flush=True)
for k,i in var.items():
    if isinstance(k,tuple) and k[0] in 'mP' and abs(Q.x[i])>1e-6:print(k,round(Q.x[i],4),end='; ')
print()
if 'dual' in OPT:
    y=-Q.ineqlin.marginals;inv={i:k for k,i in var.items()}
    P=[];W=[]
    for r in np.where(y>1e-7)[0]:
        ks=[(inv[j],v) for j,v in zip(A[r].indices,A[r].data)]
        if any(k=='lam' for k,_ in ks):W.append((y[r],[''.join('ewnsud'[c] for c in k[1]) for k,v in ks if isinstance(k,tuple) and k[0]=='h'],[(k[1:],v) for k,v in ks if isinstance(k,tuple) and k[0]=='J']))
        elif any(isinstance(k,tuple) and k[0]=='P' for k,_ in ks):
            tk=[k for k,_ in ks if isinstance(k,tuple) and k[0]=='p'];P.append((y[r],tk[0][1:4],[k[1:] for k,_ in ks if k[0]=='P']))
    for x in sorted(W,key=lambda x:-x[0])[:8]:print('word',x)
    for x in sorted(P,key=lambda x:-x[0])[:10]:print('pair',x)
