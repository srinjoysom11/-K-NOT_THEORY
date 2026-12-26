"""Direct test on real polygons: build the shifted curve, all crossings, heights for sampled c, count wrong orders."""
import random,math,sys
from fcc import V,add
from fractions import Fraction as F
random.seed(5)
def run(word,par,A,eps=1e-4):
    L=len(word);x=['ewnsud'.index(c) for c in word];x=x[par:]+x[:par]
    p=(0,0,0);pts=[p]
    for c in x:p=add(p,V[c]);pts.append(p)
    P=[pts[i] for i in range(0,L,2)];n=len(P);X,Y=(A+1)%3,(A+2)%3
    S=[tuple(P[(i+1)%n][j]-P[i][j] for j in range(3)) for i in range(n)]
    ver=[(s[X],s[Y])==(0,0) for s in S]
    # shifts: one-sided vertices get +-2, others random in (-1,1); vertical steps share the shift
    sh=[None]*n;st=next(i for i in range(n) if not ver[i-1])
    for q in range(n):
        i=(st+q)%n
        if ver[i-1]:sh[i]=sh[i-1];continue
        j=i
        while ver[j]:j=(j+1)%n
        v=[]
        for a in(X,Y):
            d=(-S[i-1][a],S[j][a]);s=(d[0]>0)-(d[0]<0)+(d[1]>0)-(d[1]<0)
            v.append(2*((s>0)-(s<0))+.1*random.random() if s and not(d[0]*d[1]<0) else random.uniform(-1,1))
        sh[i]=v
    H=[(P[i][X]+eps*sh[i][0],P[i][Y]+eps*sh[i][1]) for i in range(n)]
    hor=[i for i in range(n) if not ver[i]];ang={i:math.atan2(H[(i+1)%n][1]-H[i][1],H[(i+1)%n][0]-H[i][0])/math.pi for i in hor}
    kap={i:(P[i][A]+S[i][A]/2)/2 for i in hor}
    # joints
    T=0
    for a,i in enumerate(hor):
        j=hor[(a+1)%len(hor)];t=(ang[j]-ang[i]+1)%2-1;T+=max(abs(kap[j]-kap[i]),abs(t))
    # crossings
    cr=[]
    for a in range(len(hor)):
        for b in range(a):
            i,j=hor[a],hor[b];p,r=H[i],H[j];d=(H[(i+1)%n][0]-p[0],H[(i+1)%n][1]-p[1]);e=(H[(j+1)%n][0]-r[0],H[(j+1)%n][1]-r[1])
            if H[(i+1)%n]==r or H[(j+1)%n]==p:continue
            D=d[0]*e[1]-d[1]*e[0]
            if D==0:continue
            u=((r[0]-p[0])*e[1]-(r[1]-p[1])*e[0])/D;v=((r[0]-p[0])*d[1]-(r[1]-p[1])*d[0])/D
            if 0<u<1 and 0<v<1:
                zi=P[i][A]+u*S[i][A];zj=P[j][A]+v*S[j][A];assert abs(zi-zj)>.5
                cr.append((i,j) if zi<zj else (j,i))
    bad=0.;badnon=0;N=64
    strt=lambda i:max(map(abs,S[i]))==2
    for m in range(N):
        c=(m+.5)/N/1.0
        for s in(1,-1):
            h={i:(lambda b,y:y+math.ceil(b-y))(c+kap[i],s*ang[i]) for i in hor}
            for lo,hi in cr:
                if h[hi]<h[lo]:
                    assert h[hi]>h[lo]-1
                    if strt(lo) or strt(hi):bad+=1/N
                    else:badnon+=1
    ns=sum(1 for i in hor if strt(i))
    return T,bad,badnon,ns
if __name__=='__main__':
    wB=0;mn=99;tot=0;bn=0
    for ln in open('../lattice_heights/tab.txt'):
        nm,a,w=ln.split()
        for par in(0,1):
            for A in range(3):
                T,b,x,ns=run(w,par,A);tot+=1;bn+=x
                if ns:wB=max(wB,b/ns)
                assert b<=ns+1e-6,(nm,b,ns)
                mn=min(mn,T+b-int(a))
    print('views',tot,'wrong orders between non-straight steps:',bn,'worst bad per straight step',round(wB,3),'smallest T+bad-alpha',round(mn,3))
