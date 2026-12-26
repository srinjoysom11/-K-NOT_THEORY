
from collections import Counter
import sys,subprocess,numpy as np,surv3 as s
from cell_lp import *
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
K,r=int(sys.argv[1]),int(sys.argv[2]);H=sys.argv[3];FS=['fit'+H];s.SHOW=1;v=s.main(K,r,1,FS)
g,F,x,nc,ny,n=s.SOL;pot=x[nc+ny:nc+ny+n];ix={tuple(e):i for i,e in enumerate(g.E)};P=list(s.load(['tst'+H]));print('fit',H,'test packings',len(P));over=Counter()
O=subprocess.run(['./edges'],input='\n'.join(P)+'\n',capture_output=True,text=True).stdout.split('\n');from collections import Counter
RULES=[(f'R {R} fall-off {h} '+('by demand ' if d else '')+f'{it} rounds',R,h,d,it) for R in(3,4,5,99) for h in(1.,) for d in(0,) for it in(1,10)];from collections import defaultdict;st=defaultdict(Counter);lo=defaultdict(lambda:9.)
need=Counter();tot=Counter();worst=[]
for l in O:
    if not l:continue
    a,b,c=l.split('|');N=tuple(map(int,a.split()[:3]));z=b.split();V=[int(q) for q in z[::2]];W=[tuple(map(int,q)) for q in z[1::2]]
    if any(w not in ix for w in W):continue
    ch=np.array([(.5+F['T'][ix[w]])/3+pot[g.u[ix[w]]]-pot[g.v[ix[w]]]-.25 for w in W]);c=list(map(int,c.split()))
    for e,q,p in zip(c[::3],c[1::3],c[2::3]):
        k=6 if p<46656 else 7;p-=0 if k==6 else 46656;y=[]
        for _ in range(k):y.append(p%6);p//=6
        y=y[::-1];ch[e]+=x[cid(tuple(y[3-r:len(y)-3+r]))]/3
    big=min(N)>4;over[(big,'mean charge above 1/4' if ch.mean()>1e-7 else 'mean ok')]+=1
    ex=[i for i in range(len(V)) if ch[i]>1e-9]
    if not ex:tot['no excess']+=1;continue
    sl=[i for i in range(len(V)) if ch[i]<-1e-9];pos=[(q//(N[1]*N[2]),q//N[2]%N[1],q%N[2]) for q in V]
    D=lambda i,j:sum(min(abs(p-q),m-abs(p-q)) for p,q,m in zip(pos[i],pos[j],N))
    # adaptive rules: every edge with spare budget shares it among the excess joints within distance R, with weights h(d) and by demand
    for nm,R,h,dem,it in RULES:
        W_=np.array([[h**D(e,j) if D(e,j)<=R else 0. for j in sl] for e in ex]);need_=ch[ex].copy();sp=-ch[sl].copy();got=np.zeros(len(ex))
        for _ in range(it):                                  # rounds: what is not needed goes back and is shared again
            rem=np.maximum(need_-got,0);A=W_*(rem[:,None] if dem else (rem>1e-9)[:,None]);z=A.sum(0);z[z==0]=1
            give=A/z*sp;g_=give.sum(1);f=np.where(g_>rem,rem/np.maximum(g_,1e-15),1.);give*=f[:,None];got+=give.sum(1);sp-=give.sum(0)
        ok=(got>=need_-1e-7).all();st[nm][ok]+=1;lo[nm]=min(lo[nm],float((got/need_).min()));st[(nm,big)][ok]+=1
print('K',K,'r',r,'fit',H,'(smallest side > 4?, mean):',dict(over))
for nm,*_ in RULES:print('  %-46s packings paid in full %d, not %d ; worst share received %.3f'%(nm,st[nm][True],st[nm][False],lo[nm]),'| smallest side > 4: full %d, not %d'%(st[(nm,True)][True],st[(nm,True)][False]))
