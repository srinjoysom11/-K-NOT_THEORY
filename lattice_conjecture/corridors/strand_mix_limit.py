"""Strands that break T + F' + C/6 <= L/3 with T and C alone, and the limit of mixing the cutting rule with Theorem 1."""
import adv
from adv import *
from fractions import Fraction as Fr
V3=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
A8={(1,0):0,(1,1):1,(0,1):2,(-1,1):3,(-1,0):4,(-1,-1):5,(0,-1):6,(1,-1):7}
def turning(w):
    """excess T of a periodic word, exact, written from the definition: joints of pieces with run <= 1; max(|D|/2,|t|)-|D|/2"""
    T=Fr(0);n=len(w)
    for ax in range(3):
        h=[i for i in range(n) if w[i]>>1!=ax];m=len(h);P=[]
        for a in range(m):
            i,j=h[a],h[(a+1)%m];run=(j-i-1)%n
            x=[V3[w[i]][q]+V3[w[j]][q] for q in ((ax+1)%3,(ax+2)%3)];P.append((run,A8.get(((x[0]>0)-(x[0]<0),(x[1]>0)-(x[1]<0)))))
        for a in range(m):
            (r,p),(s,q)=P[a],P[(a+1)%m]
            if r>1 or s>1:continue
            d=(p-q)%8;d=min(d,8-d);T+=max(Fr(0),Fr(d,4)-Fr(r+s,4))
    return T
def opent(w,k):
    """the same T for k periods of an open strand, with the pieces of the stored code"""
    tot=0.
    for r in ((1,2,0),(2,0,1),(0,1,2)):
        ps=openpieces(tuple(2*r.index(c>>1)+(c&1) for c in w*k),(0,0,0))[0]
        for a,b in zip(ps,ps[1:]):
            if a[6]=='V' or b[6]=='V':continue
            d=lambda x:ANG[(sgn(x[4][0]-x[2][0]),sgn(x[4][1]-x[2][1]))];dl=abs(a[1]-b[1]);tot+=max(dl/2,cd(d(a),d(b))/4)-dl/2
    return tot
def report(s):
    w=tuple('ewnsud'.index(c) for c in s);n=len(w);ww=w*3;p=[(0,0,0)]
    for c in ww:p.append(add(p[-1],V3[c]))
    T=turning(w);C=sum(w[i]!=w[i-1] for i in range(n));T2=opent(w,5)-opent(w,4)
    okk=all(adv.okw((w*3)[i:i+k]) for i in range(n) for k in range(3,12))
    a,b=(Fr(1,2)+T/n)/3,(1+Fr(C,n))/6
    print(s,'L',n,'C',C,'T',T,'T by stored code',T2,'| disjoint over 3 periods',len(set(p))==len(p),'moves',p[n],'| no known shortening',okk)
    print('   T+C/6-L/3 =',T+Fr(C,6)-Fr(n,3),' cutting rule %.4f  Theorem 1 %.4f (1/4 needed)'%(a,b));return a,b
if __name__=='__main__':
    P=(Fr(1,2)+Fr(3,11))/3,(1+Fr(4,11))/6;print('packing 3/11: rule %.4f Theorem 1 %.4f'%P)
    report('eennuuss')
    for s in ('eunednwwddwwndenuesuwwsswwus','edseuswwuseunnwwuneusseesuunnwwdn','eennwwdneennddsdswuseeuswunwdneeddneunwuswwnnuwsu'):
        a,b=report(s);d=(P[0]-P[1]);e=(b-a);x=d/(d+e);v=P[0]+x*(a-P[0]);print('   half packing, half this strand (share %.3f): best mix gives slope %.4f'%(x,1/v))
    g=G(7);T=np.load('feat.npz')['T'].astype(float);C=np.array([e[3]!=e[4] for e in g.E],float)
    r,q=(.5+T)/3,(1+C)/6
    # least over the share s of the largest of: packing 3/11, worst periodic word (windows of 7, no wrong crossings counted)
    from scipy.optimize import minimize_scalar
    f=lambda s:max(float((1-s)*P[0]+s*P[1]),g.lp([(1-s)*r+s*q])[0])
    for s in (0,.03,.06,.1,.15,.25):print('share of Theorem 1 %.2f : slope at most %.4f'%(s,1/f(s)),flush=True)
