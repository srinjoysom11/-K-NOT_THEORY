"""One shared height rule for many packings. k = window centre + m(word around the cell, phase class, structure). Two strands cross at most once per common run, at the best cell.
min over m of max over packings of cost/(3L/4). args: file r M rounds. Packings with a reversal in a view are skipped."""
import sys,math,time,numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
V=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)];FX=[1,0,-1,0];FY=[0,1,0,-1]
def face(x,y):return 0 if x>0 else 1 if y>0 else 2 if x<0 else 3
def ang(a,b):return round(math.atan2(FY[b]-FY[a],FX[b]-FX[a])/(math.pi/4))%8
def parse(l):
    t=l.split();N=tuple(map(int,t[:3]));S=[]
    for a,w in zip(t[3::2],t[4::2]):a=int(a);S.append(((a//(N[1]*N[2]),a//N[2]%N[1],a%N[2]),['ewnsud'.index(c) for c in w]))
    return N,S
# view letters: planar direction = face 0..3, up 4, down 5
def viewword(w,A):
    b1,b2=(A+1)%3,(A+2)%3;o=[]
    for c in w:
        v=V[c];o.append(4 if v[A]>0 else 5 if v[A]<0 else face(v[b1],v[b2]))
    return o
rv=lambda c:(c+2)%4 if c<4 else 9-c
PL=[tuple(((s*c+k)%4) for c in range(4))+(4,5) for k in range(4) for s in(1,-1)]
memo={}
def key(w,q,sg):
    """canonical (word,q,sg), sign"""
    kk=(w,q,sg)
    if kk in memo:return memo[kk]
    c=set()
    for i,p in enumerate(PL):
        rf=i%2
        for fl in(0,1):
            x=tuple(p[a] if a<4 else (9-a if fl else a) for a in w)
            for y in(x,tuple(rv(a) for a in x[::-1])):c.add((y,3-q if fl else q,sg*(-1)**(rf+fl),-1 if fl else 1))
    m=min(c);r=(m[:3],m[3]) if m[:3]+(-m[3],) not in c else (None,0);memo[kk]=r;return r
var={}
def rho(cell,B,sg):
    v=B-sg*cell['a'];q=v%4;y=q/4+.125;b=v/4+.125;k,s=key(cell['w'],q,sg);k0=round(b+(-y if y<.5 else 1-y))
    return k0,(None if k is None else var.setdefault(k,len(var))),s
def crossK(ci,cj,off,sg):
    """off: face -> +1 if i is more ccw than j there. smallest allowed k_j-k_i, or None"""
    ps=[float(ci['f'][0]),float(ci['f'][1])];first=0
    for x in(0,1):
        if ci['f'][x] in cj['f']:
            o=off[ci['f'][x]];first=first or o;ps[x]+=.1*o
    lo,hi=min(ps),max(ps);c=sum(lo<y<hi for y in cj['f']);n=sum(x in cj['f'] for x in ci['f']);da=cj['a']-ci['a']
    if c!=1:return None
    if n==2:return ((4 if (first>0)==(sg==1) else 0)-sg*da)//4
    return math.floor(-sg*da/4)+1
def view(N,S,A,r,D):
    nz=N[A];n1,n2=N[(A+1)%3],N[(A+2)%3];C=[];J=[]
    for p0,w in S:
        vw=viewword(w,A);l=len(w);h=[i for i in range(l) if vw[i]<4]
        if not h:continue
        z=[p0[A]]
        for c in vw:z.append(z[-1]+(c==4)-(c==5))
        W=z[-1]-z[0];xy=[(p0[(A+1)%3],p0[(A+2)%3])]
        for c in vw:x,y=xy[-1];xy.append((x+(FX[c] if c<4 else 0),y+(FY[c] if c<4 else 0)))
        base=len(C);m=len(h)
        for t in range(m):
            i,j=h[t],h[(t+1)%m];wr=W if t+1==m else 0;gap=(j-i-1)%l if m>1 else l-1
            ctx=tuple(vw[(i+u)%l] for u in range(1-r if r else 0,gap+1+max(r,1)));fi,fo=(vw[i]+2)%4,vw[j]
            if fi==fo:return None
            C.append(dict(f=(fi,fo),a=ang(fi,fo),w=ctx,zi=z[i+1],zo=z[j]+wr,col=(xy[i+1][0]%n1,xy[i+1][1]%n2),nx=(base+(t+1)%m,W//nz if t+1==m else 0),pv=(base+(t-1)%m,-(W//nz) if t==0 else 0)))
        for t in range(m):
            c=C[base+t];d=C[c['nx'][0]];J.append((base+t,c['nx'][0],c['nx'][1]))
    # chains
    by={}
    for i,c in enumerate(C):by.setdefault(c['col'],[]).append(i)
    ch=[];done=set()
    def step(i,m,f):                                            # neighbour of (cell i, sheet m) through face f
        c=C[i];q=c['nx'] if c['f'][1]==f else c['pv'];return q[0],m+q[1]
    for L in by.values():
        for i in L:
            for j in L:
                a,b=C[i],C[j];hi=max(a['zi'],a['zo']);lo=min(b['zi'],b['zo'])
                for m in range((hi-lo)//nz-1,(hi-lo)//nz+D//nz+3):
                    d=lo+m*nz-hi
                    if not 0<d<=D or (i,j,m) in done:continue
                    sh=[f for f in a['f'] if f in b['f']]
                    if len(sh)==0:
                        P=[(i,j,m,{})];done.add((i,j,m))
                    else:
                        # walk to one end
                        run=[(i,0,j,m)];ok=True
                        for f0 in sh:
                            x,y,u,v=(i,0,j,m);f=f0;part=[]
                            while 1:
                                x,y=step(x,y,f);u,v=step(u,v,f);
                                if (x,y,u,v)==(i,0,j,m):ok=False;break
                                part.append((x,y,u,v));bk=(f+2)%4;g=[t for t in C[x]['f'] if t!=bk][0];g2=[t for t in C[u]['f'] if t!=bk][0]
                                if g!=g2:break
                                f=g
                                if len(part)>400:ok=False;break
                            if not ok:break
                            run=run+part if f0==sh[0] else part[::-1]+run
                        if not ok:done.add((i,j,m));continue            # parallel for ever: never cross
                        for x,y,u,v in run:done.add((x,u,v-y))
                        if len(run)<2:continue
                        def fc(c):return [g for g in C[c[0]]['f'] if g in C[c[2]]['f']]
                        # shared face between run[t] and run[t+1]
                        E=[]
                        for t in range(len(run)-1):
                            x,y,u,v=run[t];E.append([f for f in fc(run[t]) if step(x,y,f)+step(u,v,f)==run[t+1] and (t==0 or f!=(E[-1]+2)%4 or len(fc(run[t]))==1)][0])
                        def first(c,e):
                            a=[g for g in C[c[0]]['f'] if g!=e][0];b=[g for g in C[c[2]]['f'] if g!=e][0];return (a-e)%4<(b-e)%4
                        s,t_=first(run[0],E[0]),first(run[-1],(E[-1]+2)%4)
                        if s!=t_:continue
                        left=1 if s else -1;P=[]
                        for t,c in enumerate(run):
                            off={}
                            if t>0:off[(E[t-1]+2)%4]=-left               # entrance: before the crossing i is on side left ; left = less ccw behind
                            if t<len(run)-1:off[E[t]]=-left              # exit: after the crossing i is on the other side
                            P.append((c[0],c[2],c[3]-c[1],off))
                    ch.append(P)
    return C,J,ch
def load(l,r,D):
    N,S=parse(l);Vw=[]
    for A in range(3):
        x=view(N,S,A,r,D)
        if x is None:return None
        Vw.append((N[A],)+x)
    return sum(len(w) for _,w in S),Vw
def solve(PK,M,rounds,verbose=0):
    """alternate: best crossing cells for the heights ; LP for the offsets"""
    # expand terms once
    JT=[];CT=[]                                                    # (packing, const, [(var,coef)]) ; chain: (packing,[options])
    for p,(L,Vw) in enumerate(PK):
        w=1/(.75*L)/4
        for nz,C,J,ch in Vw:
            for sg in(1,-1):
                for q in range(4):
                    for Z in ([nz/2]):
                        R=lambda i,m=0:rho(C[i],2*q//2+(C[i]['zi']+C[i]['zo'])+2*m*nz,sg)
                        for i,j,m in J:
                            a,b=R(i),R(j,m);T=(C[j]['a']-C[i]['a']+4)%8-4
                            JT.append((p,w,b[0]-a[0]+sg*(C[j]['a']-C[i]['a']-T)//4,((b[1],b[2]),(a[1],-a[2]))))
                        for P in ch:
                            o=[]
                            for i,j,m,off in P:
                                k=crossK(C[i],C[j],off,sg)
                                if k is None:continue
                                a,b=R(i),R(j,m);o.append((k-(b[0]-a[0]),((b[1],-b[2]),(a[1],a[2]))))
                            if len(P)==1 and not o:continue
                            assert o
                            if min(x[0] for x in o)+2*M<=0:continue
                            CT.append((p,w,o))
    nv=len(var);x=np.zeros(nv);ev=lambda f:sum(c*x[v] for v,c in f if v is not None);best=9;bx=x
    for it in range(rounds+1):
        val=np.zeros(len(PK));ch=[]
        for p,w,c,f in JT:val[p]+=.5*w*abs(c+ev(f))
        for p,w,o in CT:
            u=[c+ev(f) for c,f in o];b=min(u);val[p]+=w*max(0,b);ch.append(u.index(b))
        if it==0:first=val.copy()
        if verbose:print('   round',it,'max %.4f mean %.4f'%(val.max(),val.mean()),flush=True)
        if val.max()<best-1e-6:best=val.max();bx=x.copy();bv=val
        elif it>1:break
        if it==rounds or not nv:break
        I=[];K=[];X=[];B=[];n=nv;tot={}
        def row(d,b):
            r=len(B)
            for k,v in d.items():I.append(r);K.append(k);X.append(v)
            B.append(b)
        def lin(f,s=1):
            d={}
            for v,c in f:
                if v is not None and c:d[v]=d.get(v,0)+s*c
            return {k:v for k,v in d.items() if v}
        con=np.zeros(len(PK));P=[{} for _ in PK];agg={}
        for p,w,c,f in JT:
            d=tuple(sorted(lin(f).items()))
            if not d:con[p]+=.5*w*abs(c);continue
            agg.setdefault(('j',c,d),{}).setdefault(p,0);agg['j',c,d][p]+=.5*w
        for (p,w,o),u in zip(CT,ch):
            c,f=o[u];d=tuple(sorted(lin(f).items()))
            if not d:con[p]+=w*max(0,c);continue
            agg.setdefault(('c',c,d),{}).setdefault(p,0);agg['c',c,d][p]+=w
        for (t,c,d),ps in agg.items():
            row({**dict(d),n:-1.},-c)
            if t=='j':row({**{k:-v for k,v in d},n:-1.},c)
            for p,w in ps.items():P[p][n]=w
            n+=1
        lam=n;n+=1;eps=1e-3/len(PK);ob=np.zeros(n);ob[lam]=1
        for p in range(len(PK)):
            row({**P[p],lam:-1.},-con[p])
            for k,v in P[p].items():ob[k]+=eps*v
        Q=linprog(ob,A_ub=csr_matrix((X,(I,K)),shape=(len(B),n)),b_ub=B,bounds=[(-M,M)]*nv+[(0,None)]*(n-nv),method='highs-ipm');assert Q.status==0,Q.message
        x=Q.x[:nv]
    return first,best,bv,bx
if __name__=='__main__':
    F,r,M,rd=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]);t0=time.time()
    LS=[l.strip() for l in open(F) if l.strip()];PK=[];nm=[]
    for l in LS:
        x=load(l,r,6)
        if x:PK.append(x);nm.append(l)
    print('packings',len(LS),'without reversals',len(PK),flush=True)
    f,b,bv,x=solve(PK,M,rd,1);print('r',r,'M',M,'words*phases',len(var),'| window rule max %.4f mean %.4f | shared rule max %.4f mean %.4f'%(f.max(),f.mean(),b,bv.mean()),'%.0fs'%(time.time()-t0))
    for i in np.argsort(-bv)[:5]:print('  %.4f (window %.4f)'%(bv[i],f[i]),nm[i][:110])
