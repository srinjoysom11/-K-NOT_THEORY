from ver import *
import ver,random,time,collections
SDN=.93
dbl=collections.Counter()
# axis fixed: A=2 (levels = z). edges 0..5
def paytoward(w,side,x):
    """payments of an open word towards the side (+1 above, -1 below), axis 2 ; windows inside the word"""
    tot=0.;ix={k:i for i,k in enumerate(KS)}
    for i in range(len(w)-6):
        e=tuple(w[i:i+7]);h=[H2(c,2) for c in e];hz=[p!=(0,0) for p in h]
        if hz[3]:
            if h[3]==h[4] and (h[2]==h[3] or h[5]==h[4]):tot+=x[0]
            if hz[2] and h[2]!=h[3]:
                m=1
                while 3+m<7 and h[3+m]==h[3]:m+=1
                if 3+m<7 and h[3+m]==h[2] and m<=3:tot+=x[m]
        elif hz[2] and hz[4]:
            for o in(1,-1):
                y=e if o==1 else tuple(c^1 for c in e[::-1]);hh=[H2(c,2) for c in y];z=[p!=(0,0) for p in hh];pt=dirn(hh[2],hh[4]);up=V[y[3]][2]
                # end E: straight piece -> after ; bent piece -> before.
                E_low=(up<0) if pt%2==0 else (up>0)
                if (1 if E_low else -1)!=side:continue
                k=tf1(y)
                if k:tot+=x[4+ix[k]]
    return tot
def tf1(x):
    h=[H2(c,2) for c in x];hz=[p!=(0,0) for p in h];pt=dirn(h[2],h[4])
    if pt%2==0:
        if not(hz[5] and h[5]!=h[4]) or not hz[1]:return None
        t=sd(pt,dirn(h[4],h[5]));ta=sd(dirn(h[1],h[2]),pt)
        if ta not in(0,t):return None
        if hz[6]:
            tb=sd(dirn(h[4],h[5]),dirn(h[5],h[6]))
            if tb not in(0,t):return None
            b='C' if tb==0 else 'S'
        else:b='V'
        return('s','S' if ta==0 else 'C',b)
    if not(hz[1] and h[1]==h[2]) or not hz[5]:return None
    p0=dirn(h[1],h[2]);t=sd(p0,pt);tb=sd(pt,dirn(h[4],h[5]))
    if tb not in(0,t):return None
    if hz[0]:
        ta=sd(dirn(h[0],h[1]),p0)
        if ta not in(0,t):return None
        a='S' if ta==0 else 'C'
    else:a='V'
    return('t',a,'C' if tb==0 else 'S')
def openpieces(w,start):
    p=start;pos=[p]
    for c in w:p=add(p,V[c]);pos.append(p)
    hz=[i for i in range(len(w)) if w[i]<4];out=[]
    for i,i2 in zip(hz,hz[1:]):
        l=i2-i-1;a=V[w[i]];b=V[w[i2]];k=pos[i][2];k2=pos[i2][2]
        out.append((pos[i+1][:2],(k+k2)/2,(-a[0],-a[1]),k,(b[0],b[1]),k2,'H' if l==0 else 'T' if l==1 else 'V',l,i<2 or i2>len(w)-3))
    return out,pos
def gen(R):
    """random pair: common projected path with vertical steps; free ends"""
    r=R.randint(2,8);mode=R.random();path=[]
    d=R.randrange(4);turn=R.choice((None,1,-1))
    for _ in range(r):
        path.append(d)
        if R.random()<.6:
            opts=[c for c in range(4) if c>>1!=d>>1];d=R.choice(opts) if turn is None or R.random()<.3 else [c for c in opts if (V[d][0]*V[c][1]-V[d][1]*V[c][0])==turn][0]
    lead=R.choice((1,-1));s=[];t=[];gap=1                                     # s lower
    def rnd(n,first=None):
        return [R.randrange(6) if R.random()<.5 else R.randrange(4) for _ in range(n)]
    q=R.choice((.15,.5,.8))
    for i,c in enumerate(path):
        s.append(c);t.append(c)
        if i<r-1:
            if gap==1 and R.random()<q:
                if R.random()<SDN:s.append(5);gap=2
                else:t.append(4);gap=2
            elif gap==2 and R.random()<.95:
                if R.random()<1-SDN:s.append(4)
                else:t.append(5)
                gap=1
    def ext(w):
        """append random edges one at a time, keeping the word allowed"""
        w=list(w)
        for _ in range(5):
            o=[c for c in range(6) if okw(tuple(w[-6:])+(c,))]
            if not o:return None
            o2=[c for c in o if c<4];w.append(R.choice(o2 if o2 and R.random()<.55 else o))
        return w
    def grow(base):
        if any(not okw(tuple(base[max(0,i-6):i+1])) for i in range(len(base))):return None
        w=ext(base)
        if w is None:return None
        w=ext([c^1 for c in w[::-1]])
        if w is None:return None
        w=tuple(c^1 for c in w[::-1]);return w if allowed(w) else None
    ws=grow(s);wt=grow(t)
    if ws is None or wt is None:return None
    p=(0,0,0)
    for c in ws[:5]:p=add(p,tuple(-x for x in V[c]))
    q_=(0,0,1)
    for c in wt[:5]:q_=add(q_,tuple(-x for x in V[c]))
    return ws,p,wt,q_
from functools import lru_cache
@lru_cache(None)
def okw(w):return allowed(w) and not boxbad(w)
def run(a):
    seed,T=a;R=random.Random(seed);t0=time.time();n=0;pos=0;worst=(-9,None);cnt=collections.Counter()
    while time.time()-t0<T:
        z=gen(R)
        if z is None:continue
        ws,p,wt,q=z;A,pa=openpieces(ws,p);B,pb=openpieces(wt,q)
        if set(pa)&set(pb):continue
        n+=1
        # keep only pairs s-t: remove same strand pairs by separate evaluation: chains containing both; use wrong on union minus own parts
        U=[x[:8]+('s',i,len(A),x[8]) for i,x in enumerate(A)]+[x[:8]+('t',i,len(B),x[8]) for i,x in enumerate(B)]
        tot,mx,ch=wrong2(U)
        if any(e for _,e in ch):continue
        if tot==0:continue
        pos+=1
        py=paytoward(ws,1,X)+paytoward(wt,-1,X)+paytoward(ws,-1,X)*0
        v=tot-py;g2=sum(1 for i in range(len(A)) if A[i][6]=='T' and any(B[j][0]==A[i][0] and B[j][6]=='H' for j in range(len(B))))+sum(1 for i in range(len(B)) if B[i][6]=='T' and any(A[j][0]==B[i][0] and A[j][6]=='H' for j in range(len(A))));cnt['half-level cells %d'%g2]+=1;cnt[round(tot,2)]+=1
        if v>worst[0]:worst=(v,(''.join('ewnsud'[c] for c in ws),p,''.join('ewnsud'[c] for c in wt),q,tot,py))
    return n,pos,worst,cnt
def wrong2(U):
    """only pairs with s below t and different strands"""
    cells={}
    for i,p in enumerate(U):cells.setdefault(p[0],[]).append(i)
    keep=[]
    # reuse wrong(): build it with a filter
    return ver.wrong_f(U,lambda p,q:p[8]=='s' and q[8]=='t')
src=open('ver.py').read();i=src.index('def wrong(ps):');j=src.index('def pay(w,x)')
code=src[i:j].replace('def wrong(ps):','def wrong_f(ps,flt):').replace("if q[1]>p[1] and q[1]-p[1]<2","if flt(p,q) and q[1]>p[1] and q[1]-p[1]<2").replace("elif q[1]==p[1] and x<y:raise SystemExit('same level')","")
code=code.replace("if val:ch.append((round(val,3),[(p[1],q[1],p[0]) for p,q,_ in (P2[x] for x in comp)]))","if val:ch.append((val,any(z[9]<1 or z[9]>z[10]-2 or z[11] for x in comp for z in P2[x][:2])))")
exec(compile(code,'wf','exec'),ver.__dict__)
if __name__=='__main__':
    T=float(sys.argv[1]);S=int(sys.argv[2])
    with Pool(3) as p:r=p.map(run,[(S+i,T) for i in range(3)])
    print('pairs',sum(x[0] for x in r),'with conflict',sum(x[1] for x in r),sum((x[3] for x in r),collections.Counter()));print('worst cost - payment',max((x[2] for x in r),key=lambda z:z[0]))
