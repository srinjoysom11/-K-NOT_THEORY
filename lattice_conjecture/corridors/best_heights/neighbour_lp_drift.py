"""Payment LP with chains (sep.cpp). args: K R D KC rule(or - for window) mode(fixed|free) [M]  -- r=1 context for heights"""
import sys,time,math,itertools,subprocess,pickle,numpy as np
from collections import defaultdict
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
K,R,D,KC=map(int,sys.argv[1:5]);RF=sys.argv[5];MODE=sys.argv[6];M=float(sys.argv[7]) if len(sys.argv)>7 else 1.;FIXD=float(sys.argv[9]) if len(sys.argv)>9 else None;LIM=3000
DU=range(2,6);t0=time.time();a_=sys.argv;sys.argv=['x'];sys.path.insert(0,'.');import shared as sh;sys.argv=a_
V=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)];PL=sh.PL
rv=lambda c:(c+2)%4 if c<4 else 9-c
ang=sh.ang
# ---- words (3D letters e w n s u d)
OK={}
def oklast(w):
    n=len(w);c=w[-1]
    if n<2:return True
    if w[-2]==c^1:return False
    r=0
    for x in w[::-1]:
        if x!=c:break
        r+=1
    if r>K:return False
    for A in range(3):
        if c>>1==A:continue
        for x in w[-2::-1]:
            if x>>1!=A:
                if x==c^1:return False
                break
    p=[0,0,0];lo=[0]*3;hi=[0]*3
    for m,x in enumerate(w[::-1][:10]):
        for k in range(3):p[k]-=V[x][k];lo[k]=min(lo[k],p[k]);hi[k]=max(hi[k],p[k])
        s=sum(map(abs,p))
        if s==0:return False
        if m>=2 and s==1 and sorted(hi[k]-lo[k] for k in range(3))[1]<=1:return False
    return True
def okstep(w,c):
    k=w[-9:]+(c,)
    if k not in OK:OK[k]=oklast(k)
    return OK[k]
G48=[]
for pm in itertools.permutations(range(3)):
    for sg in itertools.product((0,1),repeat=3):G48.append(tuple(2*pm[c>>1]+((c&1)^sg[c>>1]) for c in range(6)))
CN={}
def canon(w):
    if w not in CN:CN[w]=min(tuple(m[c] for c in w) for m in G48)
    return CN[w]
VM=[tuple(sh.viewword([c],A)[0] for c in range(6)) for A in range(3)]
var={};bnd=[]
def new(k,lo=0,hi=None):
    if k not in var:var[k]=len(bnd);bnd.append((lo,hi))
    return var[k]
lam=new('lam',None)
RI=[];RJ=[];RV=[];RB=[]
def le(f):
    r=len(RB)
    for k,v in f.items():
        if k is not None and v:RI.append(r);RJ.append(k);RV.append(v)
    RB.append(-f.get(None,0.))
CP={}
def cw(w):
    """canonical view word: plane symmetries and reversal"""
    if w not in CP:CP[w]=min(tuple(p[a] for a in y) for y in(w,tuple(rv(a) for a in w[::-1])) for p in PL)
    return CP[w]
FL=lambda w:tuple(9-a if a>3 else a for a in w)
def payv(w,s,d):return new(('P',cw(w if s==0 else FL(w)),d))
# ---- heights
MV={}
if RF!='-':MV=pickle.load(open(RF,'rb'))
mi={}
DLB=(-.25,.5) if FIXD is None else (FIXD,FIXD)
new(('m','dl'),*DLB)
def rho(w,B,g):
    """w = prev, entry, verticals, exit, next ; returns linear form"""
    sg=(1,-1)[g];v=B-sg*ang((w[1]+2)%4,w[-2]);q=v%4;y=q/4+.125;b=v/4+.125;k,s=sh.key(w,q,sg);k0=round(b+(-y if y<.5 else 1-y))
    if k is None:return {None:float(k0),var[('m','dl')]:float(B)}
    return {None:float(k0),var[('m','dl')]:float(B),new(('m',)+k,-M,M):float(s)}
def sub(f,g):
    h=dict(f)
    for k,v in g.items():h[k]=h.get(k,0)-v
    return h
def mval(i,k):return float(MV.get(k[1:],(FIXD or 0) if k[1]=='dl' else 0))
def ev(f,X):return sum(v*(X[i] if i is not None else 1) for i,v in f.items())
def jforms(w):
    """w: prev, e1, .., e2, .., e3, next"""
    h=[i for i in range(1,len(w)-1) if w[i]<4];a,b,c=h;ci=w[a-1:b+2];cj=w[b-1:c+2];z=lambda p,q:sum((x==4)-(x==5) for x in w[p+1:q]);ai,aj=ang((w[a]+2)%4,w[b]),ang((w[b]+2)%4,w[c]);T=(aj-ai+4)%8-4;zi,zj=z(a,b),z(b,c);F=[]
    for g in(0,1):
        for q in range(4):f=sub(rho(cj,q+zi+zj,g),rho(ci,q,g));f[None]=f.get(None,0)+(1,-1)[g]*(aj-ai-T)/4;F.append(f)
    return F
# ---- word graph
def need(w):
    """first index that must be remembered, None if something is missing"""
    s=len(w);ok=True;L=len(w)
    for A in range(3):
        h=[i for i,x in enumerate(w) if x>>1!=A];e=[i for i in h if i<L-R];k=3 if w and w[-1]>>1!=A else 2
        for v in((e[-1]-R) if e else -1,(h[-k]-1) if len(h)>=k else -1):
            if v<0:ok=False;v=0
            s=min(s,v)
    return s,ok
import os,re
AX=int(os.environ.get('AX','3'));MONO=int(os.environ.get('MONO','0'))
def FLT(w):
    if len({c>>1 for c in w})>AX:return False
    return not MONO or not any(c^1 in w for c in w)
s0=(0,);seen={s0};st=[s0];ARC=[]
while st:
    w=st.pop();full=need(w)[1]
    for c in range(6):
        if not okstep(w,c):continue
        if not FLT(w+(c,)):continue
        x=w+(c,);n=len(x)-1;pays=[];js=[];ups=[]
        if full:
            for A in range(3):
                v=tuple(VM[A][a] for a in x);qq=n-R
                if v[qq]<4:
                    pp=max(i for i in range(qq) if v[i]<4);u=v[pp-R:];pays+=[(cw(u)),(cw(FL(u)))];u=u[R-1:len(u)-R+1];ups+=[cw(u),cw(FL(u))]
                if v[n-1]<4:
                    h=[i for i in range(n) if v[i]<4];js.append(cw(v[h[-3]-1:]))
        y=canon(x[need(x)[0]:])
        if full:ARC.append((canon(w),y,tuple(pays),tuple(js),tuple(ups)))
        if y not in seen:seen.add(y);st.append(y)
JW=sorted({j for a in ARC for j in a[3]})
print('states',len(seen),'arcs',len(ARC),'joint words',len(JW),'%.0fs'%(time.time()-t0),flush=True)
JF={w:jforms(w) for w in JW}
# all cell words for the chain search, in view letters
def words(n1,n2):
    TO=(0,2,1,3,4,5);out=[]
    for t in(0,1,3):
        for z in range(-K,K+1):
            m=(0,)+((4,)*z if z>0 else (5,)*-z)+(t,);L=[m]
            good=lambda w:all(okstep(tuple(TO[a] for a in w[max(0,i-9):i]),TO[w[i]]) for i in range(1,len(w)))
            for _ in range(n1):L=[(c,)+w for w in L for c in range(6) if good((c,)+w)]
            for _ in range(n2):L=[w+(c,) for w in L for c in range(6) if good(w+(c,))]
            out+=L
    return [tuple((a+r)%4 if a<4 else a for a in w) for w in out for r in range(4)]
HW=words(1,1);PW=words(R,R);print('height words',len(HW),'payment words',len(PW),'%.0fs'%(time.time()-t0),flush=True)
P=subprocess.Popen(['./neighbour_search_drift',str(K),str(R)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
S=lambda w:''.join(map(str,w))
def send_h(X):
    L=[]
    for w in HW:
        for q in range(4):
            for g in(0,1):
                k,s=sh.key(w,q,(1,-1)[g]);v=0.
                if k is not None:v=s*(X[var[('m',)+k]] if ('m',)+k in var and X is not None else float(MV.get(k,0)))
                if v:L.append('%s %d %d %.7f'%(S(w),q,g,v))
    P.stdin.write('H %d %.9f\n'%(len(L),X[var[('m','dl')]] if X is not None else mval(0,('m','dl')))+'\n'.join(L)+'\n')
def separate(X):
    L=[]
    for w in PW:
        for s in(0,1):
            c=cw(w if s==0 else FL(w))
            for d in range(1,D+1):
                i=var.get(('P',c,d));v=X[i] if i is not None and i<len(X) else 0.
                if v>1e-9:L.append('%s %d %d %.7f'%(S(w),s,d,v))
    P.stdin.write('P %d\n'%len(L)+'\n'.join(L)+'\n');P.stdin.write('S %d %d %d 2e-6\n'%(D,KC,LIM));P.stdin.flush()
    tot,k,nodes=map(int,P.stdout.readline().split());out=[]
    for _ in range(k):
        t=P.stdout.readline().split();a,b=[tuple(map(int,x)) for x in t[1:3]];zb,n=int(t[3]),int(t[4]);op=list(map(int,t[5:13]));m=int(t[13]);r=t[14:];out.append((float(t[0]),a,b,zb,n,op,[(tuple(map(int,r[3*i])),int(r[3*i+1]),int(r[3*i+2])) for i in range(m)]))
    return tot,out
def cellpos(w,n):
    h=[i for i in range(1,len(w)) if w[i]<4][:n+1];z=0;o=[]
    for a,b in zip(h,h[1:]):
        dz=sum((x==4)-(x==5) for x in w[a+1:b]);o.append((w[a-1:b+2],2*z+dz,(w[a],w[b])));z+=dz
    return o
def ctype(A,B,o):
    fs=((A[0]+2)%4,A[1]);ft=((B[0]+2)%4,B[1]);ps=[float(fs[0]),float(fs[1])];first=0;n=0
    for x in(0,1):
        if fs[x] in ft:n+=1;ps[x]+=.1*o[x];first=first or o[x]
    lo,hi=min(ps),max(ps);c=sum(lo<y<hi for y in ft);da=ang(*ft)-ang(*fs);assert c==1
    return tuple(((4 if (first>0)==(sg==1) else 0)-sg*da)//4 if n==2 else math.floor(-sg*da/4)+1 for sg in(1,-1))
turn=lambda e:{0:0,1:1,3:-1}[(e[1]-e[0])%4]
def chain_forms(x):
    """8 linear forms (deficits before max with 0)"""
    v,a,b,zb,n,op,py=x;A=cellpos(a,n);B=cellpos(b,n);F=[]
    s=-1 if turn(A[0][2])<turn(B[0][2]) else 1
    for i,c in enumerate(op):
        g,q=divmod(i,4);sharedin=c>0;sharedout=A[c][2][1]==B[c][2][1]
        o=(-s,-s);K0=ctype(A[c][2],B[c][2],o)[g]
        f=sub(rho(A[c][0],q+A[c][1],g),rho(B[c][0],q+2*zb+B[c][1],g));f[None]=f.get(None,0)+K0;F.append(f)
    return F
CH=[]
def solve(X0,free):
    """LP. free: offsets are variables"""
    global RI,RJ,RV,RB
    RI,RJ,RV,RB=[],[],[],[];jv={};seen_t.clear()
    for w in JW:
        F=JF[w]
        if free:
            j=new(('J',w));tot={j:-1.}
            for i,f in enumerate(F):t=new(('jt',w,i));le({**f,t:-1.});le({**{k:-v for k,v in f.items()},t:-1.});tot[t]=.5/4
            le(tot)
        else:jv[w]=sum(abs(ev(f,X0)) for f in F)*.5/4
    global ARC0,CR;ARC0=len(RB);CR=[]
    for a,b,py,js,ups in ARC:
        f={lam:-1.,None:0.}
        for c in py:
            for d in range(1,D+1):u=new(('P',c,d));f[u]=f.get(u,0)+1
        for c in ups:
            for d in DU:u=new(('U',c,d));f[u]=f.get(u,0)+1
        for w in js:
            if free:u=var[('J',w)];f[u]=f.get(u,0)+1
            else:f[None]+=jv[w]
        ia,ib=new(('h',a),None),new(('h',b),None);f[ia]=f.get(ia,0)+1;f[ib]=f.get(ib,0)-1;le(f)
    for x,F in CH+UH:
        if len(x)==5:x=(0,)*6+([(x[1],'U0',x[3]),(x[2],'U1',x[3])],)
        tot={None:0.}
        for w,s,d in x[6]:u=payv(w,s,d) if s in(0,1) else new(('U',cw(w if s=='U0' else FL(w)),d));tot[u]=tot.get(u,0)-1.
        for f in F:
            if free:
                kk=('t',tuple(sorted((k if k is not None else -1,v) for k,v in f.items())));fr=kk not in seen_t;t=new(kk)
                if fr:seen_t.add(kk);le({**f,t:-1.})
                tot[t]=tot.get(t,0)+.25
            else:tot[None]+=max(0.,ev(f,X0))/4
        CR.append(len(RB));le(tot)
    n=len(bnd);ob=np.zeros(n);ob[lam]=1
    for k,i in var.items():
        if k[0] in 'PU':ob[i]=1e-6
    A=csr_matrix((RV,(RI,RJ)),shape=(len(RB),n));used=np.zeros(n,bool);used[A.indices]=True
    Q=linprog(ob,A_ub=A,b_ub=RB,bounds=[b if used[i] else (0,0) for i,b in enumerate(bnd)],method='highs-ipm')
    if Q.status:print('status',Q.message,flush=True)
    return Q
def x0():
    X=np.zeros(len(bnd))
    for k,i in var.items():
        if k[0]=='m':X[i]=mval(i,k)
    return X
def words_dual(Q,m=40):
    y=-Q.ineqlin.marginals;W=[(y[ARC0+i],ARC[i]) for i in range(len(ARC)) if y[ARC0+i]>1e-5]
    for v,a in sorted(W,key=lambda x:-x[0])[:m]:print('  %.4f'%v,''.join('ewnsud'[c] for c in a[0]),'->',''.join('ewnsud'[c] for c in a[1]))
    Y=[(y[r],CH[i][0]) for i,r in enumerate(CR[:len(CH)]) if y[r]>1e-5];print('  U dual',sum(y[r] for r in CR[len(CH):]))
    for v,x in sorted(Y,key=lambda x:-x[0])[:m]:print('  chain %.4f'%v,S(x[1]),S(x[2]),'gap',x[3],'cells',x[4],'opt',x[5])
def separate_U(X):
    L=[]
    for w in HW:
        for s in(0,1):
            c=cw(w if s==0 else FL(w))
            for d in DU:
                i=var.get(('U',c,d));v=X[i] if i is not None and i<len(X) else 0.
                if v>1e-9:L.append('%s %d %d %.7f'%(S(w),s,d,v))
    P.stdin.write('U %d\n'%len(L)+'\n'.join(L)+'\nV %d %d 2e-6\n'%(max(DU),LIM));P.stdin.flush();tot,k=map(int,P.stdout.readline().split());out=[]
    for _ in range(k):
        t=P.stdout.readline().split();out.append((float(t[0]),tuple(map(int,t[1])),tuple(map(int,t[2])),int(t[3]),list(map(int,t[4:]))))
    return tot,out
UH=[]
def u_forms(x):
    v,a,b,d,o=x;ca,cb=cellpos(a,1)[0],cellpos(b,1)[0];za,zb=ca[1],cb[1];lev=d+max(0,za)+max(0,-zb);F=[]
    for i,c in enumerate(o):
        if c<0:continue
        g,q=divmod(i,4);K0=ctype(ca[2],cb[2],(1 if c&1 else -1,1 if c&2 else -1))[g]
        f=sub(rho(ca[0],q+za,g),rho(cb[0],q+2*lev+zb,g));f[None]=f.get(None,0)+K0;F.append(f)
    return F
def loop(free,rounds=60,tag=''):
    X=x0()
    if not free:send_h(None)
    lamv=None
    for it in range(rounds):
        Q=solve(X,free);Y=np.r_[Q.x,np.zeros(200000)]
        if free:send_h(Y)
        tot,o=separate(Y);tu,ou=separate_U(Y);print(tag,it,'value %.5f slope %.4f'%(Q.x[lam],3/Q.x[lam]),'violated',tot,tu,'worst %.4f'%max(o[0][0] if o else 0,ou[0][0] if ou else 0),'rows',len(RB),'%.0fs'%(time.time()-t0),flush=True)
        if not o and not ou:break
        UH.extend((x,u_forms(x)) for x in ou)
        for x in o:
            CH.append((x,chain_forms(x)))
        X=np.r_[x0(),np.zeros(1)]
    return Q,Y
seen_t=set()
if __name__=='__main__':
    if MODE=='warm':
        Q,Y=loop(False,tag='fixed');Q,Y=loop(True,tag='free');words_dual(Q)
        pickle.dump({k[1:]:float(Q.x[i]) for k,i in var.items() if k[0]=='m' and i<len(Q.x) and abs(Q.x[i])>1e-9},open(sys.argv[8] if len(sys.argv)>8 else 'm_%d%d%d%d_%s.pkl'%(K,R,D,KC,M),'wb'))
        print('offsets used',sum(1 for k,i in var.items() if k[0]=='m' and i<len(Q.x) and abs(Q.x[i])>1e-6))
    else:
        Q,Y=loop(MODE=='free',tag=MODE);words_dual(Q)
