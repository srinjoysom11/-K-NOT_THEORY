
import sys,subprocess,numpy as np,payments as s
from cell_lp import *
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
K,r=int(sys.argv[1]),int(sys.argv[2]);FS=['survivors.txt'];s.SHOW=1;v=s.main(K,r,1,FS)
g,F,x,nc,ny,n=s.SOL;pot=x[nc+ny:nc+ny+n];ix={tuple(e):i for i,e in enumerate(g.E)};P=list(s.load(FS))
O=subprocess.run(['./edges'],input='\n'.join(P)+'\n',capture_output=True,text=True).stdout.split('\n');from collections import Counter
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
    ex=[i for i in range(len(V)) if ch[i]>1e-9]
    if not ex:tot['no excess']+=1;continue
    sl=[i for i in range(len(V)) if ch[i]<-1e-9];pos=[(q//(N[1]*N[2]),q//N[2]%N[1],q%N[2]) for q in V]
    D=lambda i,j:sum(min(abs(p-q),m-abs(p-q)) for p,q,m in zip(pos[i],pos[j],N))
    for R in range(0,9):
        A=[(i,j) for i in range(len(ex)) for j in range(len(sl)) if D(ex[i],sl[j])<=R]
        if len({i for i,j in A})<len(ex):continue
        m=len(A);k=np.arange(m);I=np.array(A)
        Q=linprog(np.zeros(m),A_ub=coo_matrix((np.ones(m),(I[:,1],k)),shape=(len(sl),m)).tocsr(),b_ub=-ch[sl]+1e-9,A_eq=coo_matrix((np.ones(m),(I[:,0],k)),shape=(len(ex),m)).tocsr(),b_eq=ch[ex],bounds=(0,None),method='highs')
        if Q.status==0:need[R]+=1;break
    else:need['none']+=1
    worst.append((R,len(ex),round(float(ch[ex].max()),4),a[:90]))
print('K',K,'r',r,'packings without excess',tot['no excess'],'| with excess, by least distance that suffices',dict(need))
for w in sorted(worst,reverse=True)[:6]:print('  ',w)
