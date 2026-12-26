import sys,itertools
from fractions import Fraction as F
import numpy as np
sys.path.insert(0,'../../../arc_index')
src=open('../../../arc_index/check_words.py').read().rsplit('\nmain()',1)[0];exec(src)
neg=lambda a:tuple(-x for x in a)
def phi(r,st):return F(0) if r==1 or st else (F(1,2) if r==-1 else F(1,4))
def pay(w4,x):
    """w4 = 4 edges around w. Sum over views of what w must pay if every contact already receives x from the straight step."""
    e=[V[c] for c in w4];back=neg(add(e[0],e[1]));fwd=add(e[2],e[3]);nb=(neg(e[1]),e[2]);tot=F(0)
    for A in range(3):
        up=tuple(int(j==A) for j in range(3));H=[j for j in range(3) if j!=A]
        steps=[s for s in(back,fwd) if any(s[j] for j in H)];vert=len(steps)<2
        # possible contacts: lower (site -up free, and end points of s not equal to ends of steps), direction d parallel to s
        def poss(sg,d):
            u=tuple(sg*t for t in up)
            if u in nb:return False
            if vert and any(not any(s[j] for j in H) and s[A]*sg>0 for s in(back,fwd)):return False
            D=tuple(int(j==d) for j in range(3))
            ends=(add(u,D),add(u,neg(D)))          # ends of s, vertices of the same halved polygon: may be ends of steps at w
            own={(0,0,0),nb[0],nb[1]}
            if any(q in own for q in ends):return False
            # middle vertices of the steps at w must not be ends of s (parity) - automatic
            return True
        def cost(E,k):                              # E contacts (sg) parallel to d ; k = side coordinate
            def one(sg,opt):
                c=F(0)
                for s in steps:
                    r=-sg*sgn(s[A]);st=max(map(abs,s))==2;sd=sgn(s[k])
                    if sd==0:
                        c+=F(1,4)*(F(1,2) if opt==0 else 1)
                    else:c+=phi(r,st)*(F(1,2) if opt==0 else (1 if sd==-opt else 0))
                return c
            return min(sum(one(sg,o) for sg in E) for o in((0,) if vert else(0,1,-1)))
        best=F(0)
        # each of lower/upper: none or parallel to H[0] or H[1]
        for lo in(None,0,1):
            for hi in(None,0,1):
                if lo is not None and not poss(-1,H[lo]):continue
                if hi is not None and not poss(1,H[hi]):continue
                v=F(0)
                for d in(0,1):
                    E=[sg for sg,q in((-1,lo),(1,hi)) if q==d]
                    if E:v+=cost(E,H[1-d])-x*len(E)
                best=max(best,v)
        tot+=best
    return tot
W=[w for w in itertools.product(range(6),repeat=5) if allowed(w)];ix={w:i for i,w in enumerate(W)}
A=[w+(c,) for w in W for c in range(6) if (w[1:]+(c,)) in ix and allowed(w+(c,))]
u=np.array([ix[a[:5]] for a in A]);v=np.array([ix[a[1:]] for a in A])
T=[F(step_cost(a),4) for a in A];S=[int(a[2]==a[3]) for a in A]
def solve(x,wt,P):
    al=[wt*(T[i]+4*x*S[i]+P[A[i][1:5]])/6+(1-wt)*F(2-S[i],6) for i in range(len(A))]
    den=int(np.lcm.reduce([a.denominator for a in al]));c=np.array([int(a*den) for a in al],dtype=np.int64)
    r=(F(0),'')
    def pos(P_,Q_):
        d=np.zeros(len(W),dtype=np.int64);par=np.full(len(W),-1);cc=c*Q_-P_
        for it in range(100000):
            val=d[u]+cc;nd=d.copy();np.maximum.at(nd,v,val);imp=nd>d
            if not imp.any():return None
            h=np.where((val==nd[v])&imp[v])[0];par[v[h]]=h;d=nd
            if it%10==9:
                for s0 in np.where(imp)[0][:40]:
                    seen={};y=s0;path=[]
                    while par[y]>=0 and y not in seen:seen[y]=len(path);path.append(par[y]);y=u[par[y]]
                    if y in seen:
                        q=path[seen[y]:][::-1];return F(int(c[q].sum()),len(q)),''.join('ewnsud'[A[e][0]] for e in q)
    while True:
        z=pos(r[0].numerator,r[0].denominator)
        if z is None:return r[0]/den,r[1]
        r=z
if __name__=='__main__':
    for x in(F(0),F(1,16),F(1,8),F(3,16),F(1,4)):
        P={w:pay(w,x) for w in {a[1:5] for a in A}}
        print('x',x,'pay values',sorted(set(P.values())))
        for wt in(F(2,5),F(1,2),F(3,5),F(7,10),F(4,5),F(1)):
            a,q=solve(x,wt,P);print('  w',wt,'Len/alpha >=',1/a,round(float(1/a),4),q[:30],flush=True)
