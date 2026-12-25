"""brute-force check of rule 1 on closed polygons. For each axis, structure, cut c: least number of wrong crossings (exact, chain by chain) and exact turning cost,
compared with the payments of the word computation."""
from a9 import *
import sys,random,csv
from multiprocessing import Pool
SIDE=lambda s,o:(.5*s[0]+(o if s[0]==0 else 0),.5*s[1]+(o if s[1]==0 else 0))
def crs(a,b,c,d):
    o=lambda p,q,r:(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    return o(a,b,c)*o(a,b,d)<0 and o(c,d,a)*o(c,d,b)<0
ag=lambda p,q:math.atan2(q[1]-p[1],q[0]-p[0])/math.pi
import math
EPS=.004
def pieces(w,A):
    n=len(w);h=[H2(c,A) for c in w];pos=[(0,0)];lev=[0]
    for i,c in enumerate(w):pos.append((pos[-1][0]+h[i][0],pos[-1][1]+h[i][1]));lev.append(lev[-1]+V[c][A])
    hz=[i for i in range(n) if h[i]!=(0,0)];out=[]                       # (cell, level, side_in, edge level in, side_out, edge level out, kind)
    for j,i in enumerate(hz):
        i2=hz[(j+1)%len(hz)];l=(i2-i-1)%n
        a=(-h[i][0],-h[i][1]);b=h[i2];cell=pos[i+1];k=lev[i];k2=lev[i2]
        out.append((cell,(k+k2)/2,a,k,b,k2,'H' if l==0 else 'T' if l==1 else 'V',l))
    return out
def tcost(ps):
    """sum over joints of max(|dlevel|/2,|t|); long runs: split so that all turning is absorbed (cost l/2) """
    tot=0.;m=len(ps)
    for j in range(m):
        p,q=ps[j],ps[(j+1)%m]
        # half costs of the vertical part: from middle of p to middle of q
        def d(x):return ANG[(sgn(x[4][0]-x[2][0]),sgn(x[4][1]-x[2][1]))] if x[4]!=x[2] else None
        dl=abs(q[1]-p[1]);a,b=d(p),d(q)
        if p[6]=='V' or q[6]=='V':
            # reversals and long runs absorb
            tot+=dl/2 if (p[1]-p[3])==0 or True else 0
        else:tot+=max(dl/2,cd(a,b)/4)
    return tot
def longabs(ps):
    """check that every long run can absorb its turning: total turning <= l/2 """
    m=len(ps);bad=0
    for j in range(m):
        if ps[j][6]=='V':
            pass
    return bad
def wrong(ps):
    cells={}
    for i,p in enumerate(ps):cells.setdefault(p[0],[]).append(i)
    # pairs of pieces in one cell with level distance < 2
    P2=[];var={}
    for cell,L in cells.items():
        for x in L:
            for y in L:
                p,q=ps[x],ps[y]
                if q[1]>p[1] and q[1]-p[1]<2 and p[6]!='V' and q[6]!='V':
                    sh=[]
                    for (s,k) in((p[2],p[3]),(p[4],p[5])):
                        for(s2,k2) in((q[2],q[3]),(q[4],q[5])):
                            if s==s2:
                                key=((cell[0]*2+s[0],cell[1]*2+s[1]),k,k2);sh.append((s,key));var.setdefault(key,[]).append(len(P2))
                    P2.append((p,q,sh))
                elif q[1]==p[1] and x<y:raise SystemExit('same level')
    # chains
    seen=[0]*len(P2);tot=0.;mx=0.;ch=[]
    def table(p,q,sh,c,sg):
        """wrong(o1[,o2]) """
        R={}
        for os_ in itertools.product((1,-1),repeat=len(sh)):
            off={s:o for (s,_),o in zip(sh,os_)}
            pa,pb=SIDE(p[2],-EPS*off.get(p[2],0)),SIDE(p[4],-EPS*off.get(p[4],0));qa,qb=SIDE(q[2],EPS*off.get(q[2],0)),SIDE(q[4],EPS*off.get(q[4],0))
            r=0
            if crs(pa,pb,qa,qb):
                f1,f2=sg*ag(pa,pb),sg*ag(qa,qb);l1,l2=c+p[1]/2,c+q[1]/2
                r=int(l2+((f2-l2)%1)<l1+((f1-l1)%1))
            R[os_]=r
        return R
    for s0 in range(len(P2)):
        if seen[s0]:continue
        comp=[s0];seen[s0]=1;st=[s0]
        while st:
            x=st.pop()
            for _,k in P2[x][2]:
                for y in var[k]:
                    if not seen[y]:seen[y]=1;st.append(y);comp.append(y)
        keys=sorted({k for x in comp for _,k in P2[x][2]});val=0.
        for c in(1/8,3/8,5/8,7/8):
            for sg in(1,-1):
                T=[(table(*P2[x],c,sg),[k for _,k in P2[x][2]]) for x in comp]
                # elimination of variables
                fs=[({o:r for o,r in t.items()},ks) for t,ks in T]
                for k in keys:
                    inv=[f for f in fs if k in f[1]];fs=[f for f in fs if k not in f[1]]
                    nk=sorted({z for f in inv for z in f[1] if z!=k});R={}
                    for o in itertools.product((1,-1),repeat=len(nk)):
                        d=dict(zip(nk,o));b=9**9
                        for v in(1,-1):
                            d[k]=v;b=min(b,sum(f[0][tuple(d[z] for z in f[1])] for f in inv))
                        R[o]=b
                    fs.append((R,nk))
                val+=sum(f[0][()] for f in fs)/4
        tot+=val;mx=max(mx,val)
        if val:ch.append((round(val,3),[(p[1],q[1],p[0]) for p,q,_ in (P2[x] for x in comp)]))
    return tot,mx,ch
def pay(w,x):
    """payments and turning excess of the word computation, sum over 3 axes. x = (S,Z1,Z2,Z3,classes)"""
    n=len(w);T=0.;Fp=0.;ix={k:i for i,k in enumerate(KS)}
    for i in range(n):
        e=tuple(w[(i+j)%n] for j in range(7));f=feat(e);T+=f['T'];Fp+=2*sum(f[k]*x[q] for q,k in enumerate(('S','Z1','Z2','Z3')))+sum(x[4+ix[k]] for k in tfeat(e))
    return T,Fp
X=[2.25/29,2.75/29,.5/29,0.]+[1.25/29 if k[0]=='s' else 1.5/29 if k[1]=='S' else 6/29 for k in KS]
def test(a):
    nm,w=a;n=len(w);T,Fp=pay(w,X);W=0.;Tc=0.;mx=0.
    for A in range(3):
        ps=pieces(w,A);t,m,ch=wrong(ps);W+=t;mx=max(mx,m);Tc+=tcost(ps)
    return nm,n,T+n/2,Tc,Fp,W,mx
if __name__=='__main__':
    # payments must satisfy the constraints exactly
    S,Z1,Z2,Z3=X[:4];print('S,Z rows',2*S+Z1,3*S+Z2,4*S+Z3,'pair rows min',min(X[4+i]+X[4+j]+2*S*(l[1]=='S') for i,k in enumerate(KS) for j,l in enumerate(KS) if k[0]=='s' and l[0]=='t' and compat(k[1],k[2],l[1],l[2])))
    R=__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../handoff/experiments/'
    words=[(r['knot'],tuple('ewnsud'.index(c) for c in r['direction_word'])) for r in csv.DictReader(open(R+'sc.csv'))]
    words=[x for x in words if not any(x[1][i]^1==x[1][i-2] for i in range(len(x[1])))][:int(sys.argv[1])]
    inv={r['knot']:int(r['arc_index']) for r in csv.DictReader(open(R+'inv.csv')) if r['arc_index']}
    with Pool(4) as p:res=p.map(test,words,chunksize=4)
    print(len(res),'polygons; turning equal to word count:',max(abs(r[2]-r[3]) for r in res),'; wrong crossings minus payments, max:',max(r[5]-r[4] for r in res),'; worst single chain',max(r[6] for r in res))
    print('chains total',sum(r[5] for r in res),'payments total',sum(r[4] for r in res));v=[(r[3]+r[5])/3-inv[r[0]] for r in res if r[0] in inv];print('bound - alpha, min',min(v),' worst ratio cost/L',max((r[3]+r[5])/3/r[1] for r in res))
