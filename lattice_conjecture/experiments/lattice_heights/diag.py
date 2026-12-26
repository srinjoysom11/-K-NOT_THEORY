"""Corner-cut bound per axis: B = E/2 + T + conflicts. Everything in units of 1/4."""
import csv,sys
from fractions import Fraction as F
L_='ewnsud'; ax=lambda c:c//2; sg=lambda c:-1 if c%2 else 1
def verts(w):
    p=[0,0,0];o=[]
    for c in w:o.append(tuple(p));p[ax(c)]+=sg(c)
    assert p==[0,0,0];return o
def B(w,A):
    n=len(w);h,k=(A+1)%3,(A+2)%3;V=verts(w);inp=[ax(c)!=A for c in w]
    q=lambda a,b:0 if a==b else (1 if ax(a)==h else -1)*sg(a)*sg(b)
    E=n-sum(inp);T=0
    for i in range(n):                                       # in-plane edge, both neighbours in plane
        a,b,c=w[i-1],w[i],w[(i+1)%n]
        if inp[i] and inp[i-1] and inp[(i+1)%n]:T+=abs(q(a,b)+q(b,c))
    for i in range(n):                                       # joints through a vertical run starting at i
        if inp[i] or not inp[i-1]:continue
        l=0
        while not inp[(i+l)%n]:l+=1
        a,c=w[i-1],w[(i+l)%n];s=0
        if inp[i-2]:s+=q(w[i-2],a)
        if inp[(i+l+1)%n]:s+=q(c,w[(i+l+1)%n])
        if ax(a)==ax(c):T+= max(0,abs(s)-2*l) if a==c else 0
        else:T+=max(0,abs(s+2*q(a,c))-2*l)
    # conflicts
    pos={v:i for i,v in enumerate(V)};up=lambda v:tuple(x+(j==A) for j,x in enumerate(v))
    def nb(i):return (w[i-1]^1,w[i])                          # outgoing letters at vertex i
    conf=0;cnt=0
    used=set()
    for i in range(n):                                       # s edge i, find maximal overlaps starting at s vertex i going forward
        if not inp[i]:continue
        j=pos.get(up(V[i])); 
        if j is None:continue
        for d in(1,-1):
            tl=w[j] if d==1 else w[j-1]^1
            if tl!=w[i]:continue
            # overlap starts at i iff backs differ
            bs=w[i-1]^1;bt=(w[j-1]^1) if d==1 else w[j]
            if bs==bt:continue
            r=0;path=[]
            while True:
                x=w[(i+r)%n];y=w[(j+r)%n] if d==1 else w[(j-1-r)%n]^1
                if x!=y or ax(x)==A or r>n:break
                path.append(x);r+=1
            fs,ft=w[(i+r)%n],(w[(j+r)%n] if d==1 else w[(j-1-r)%n]^1)
            if A in(ax(bs),ax(bt),ax(fs),ax(ft)):continue      # an end goes vertical: crossing can be moved to level gap >=2
            e1,er=path[0],path[-1]
            # incoming turn (from the back edge into e1): left-incoming gives -1
            is_,it=q(bs^1,e1),q(bt^1,e1);os,ot=q(er,fs),q(er,ft)
            # t is left of s at the start iff it<is_ ; at the end iff ot>os
            if (it<is_)==(ot>os):continue                     # no crossing
            cum=[0]
            for a,b in zip(path,path[1:]):cum.append(cum[-1]+q(a,b)*2)
            ph=[-is_,-it] if False else []
            # direction at start vertex = half way between incoming and e1: e1-angle 0 minus turn/2 ; units 1/4: turn q -> -q
            ph=[-is_,-it]+[ (cum[m]+cum[m+1])/2 for m in range(len(cum)-1)]+[cum[-1]+os,cum[-1]+ot]
            sp=max(ph)-min(ph)
            if sp<2:conf+=2-sp;cnt+=1
    return E/2+T/4+conf/4,E,T/4,conf/4,cnt
if __name__=='__main__':
    inv={r['knot']:int(r['arc_index']) for r in csv.DictReader(open('../inv.csv')) if r['arc_index']}
    J=[l.split() for l in open(sys.argv[1])];bad=[];tab=0;worst=(-9,);neg=0
    for nm,a,s in J:
        w=[L_.index(c) for c in s];a=int(a);b=[B(w,A) for A in range(3)];S=sum(x[0] for x in b);L=len(w)
        short=not any(w[i]!=w[(i+1)%L] and w[i]^1==w[(i+2)%L] for i in range(L))
        if a and min(x[0] for x in b)<a-1e-9:bad.append((nm,a,L,[x[0] for x in b],s))
        if short:
            tab+=1;worst=max(worst,(S/L,nm,L,S))
            if S<=.75*L:neg+=1
    print('polygons',len(J),'CONTRADICTIONS (bound < arc index):',len(bad),bad[:3]);print('without unit U-turn',tab,'sum<=3L/4:',neg,'worst sum/L',worst)
