"""it1 table on packings: a) pairwise-best crossings, real heights (what the LP bounds) b) consistent orders, integer heights by a common threshold. args rule file moves"""
import sys,pickle,math,numpy as np
rf,F,mv,b=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]);sys.argv=['x']
import shared as sh,sh2
from shared import var
from concurrent.futures import ThreadPoolExecutor
R=pickle.load(open(rf,'rb'));LS=[l.strip() for l in open(F) if l.strip()]
X={}
def x(v):
    while len(X)<len(var):
        for k,i in list(var.items())[len(X):]:X[i]=float(R.get(k,0))
    return X[v]
ev=lambda f:sum(c*x(v) for v,c in f if v is not None)
out=[]
for l in LS:
    try:p=sh.load(l,1,6)
    except Exception as e:print('fail',type(e).__name__,str(e)[:60],l[:60]);continue
    if not p:continue
    mr=max(max(len(s) for s in __import__('re').findall(r'(e+|w+|n+|s+|u+|d+)',w)+['']) for w in l.split()[4::2])
    L,Vw=p;w=1/(.75*L)/4;t=0
    for nz,C,J,ch in Vw:
        for sg in(1,-1):
            for q in range(4):
                RR=lambda i,m=0:sh.rho(C[i],q+(C[i]['zi']+C[i]['zo'])+2*m*nz,sg)
                for i,j,m in J:
                    a,bb=RR(i),RR(j,m);T=(C[j]['a']-C[i]['a']+4)%8-4
                    t+=.5*w*abs(bb[0]-a[0]+sg*(C[j]['a']-C[i]['a']-T)//4+ev(((bb[1],bb[2]),(a[1],-a[2]))))
                for P in ch:
                    o=[]
                    for i,j,m,off in P:
                        k=sh.crossK(C[i],C[j],off,sg)
                        if k is None:continue
                        a,bb=RR(i),RR(j,m);o.append(k-(bb[0]-a[0])+ev(((bb[1],-bb[2]),(a[1],a[2]))))
                    if o:t+=w*max(0,min(o))
    out.append((t,mr,l))
out.sort(reverse=True)
print(len(LS),'packings; without reversal',len(out),'; pairwise cost above 1:',sum(o[0]>1.0005 for o in out),'mean',np.mean([o[0] for o in out]))
for k in range(2,9):
    v=[o[0] for o in out if o[1]==k]
    if v:print(' longest run',k,'n',len(v),'max %.4f'%max(v))
for o in out[:6]:print('%.4f run %d %s'%(o[0],o[1],o[2][:100]))
if b:
    def cons(l):
        p=sh2.Pk(l,1);s=[]
        for th in[(i+.5)/24 for i in range(24)]:
            for i in range(len(var)):x(i)
            H=[(A,Z,t,[[[None if h is None else (h[0]+math.floor((h[2]*x(h[1]) if h[1] is not None else 0)+th),None,0) for h in g] for g in q] for q in HH],w) for A,Z,t,HH,w in p.V]
            V=p.V;p.V=H;o=p.orders({},mv,1);p.V=V
            if not o:return None
            s.append(sum(p.vert.values())+sum(.5*w*abs(c) for w,c,f in o[0])+sum(w*max(0,c) for w,c,f in o[1]))
        return np.mean(s),max(s)
    pw={o[2]:o[0] for o in out};T=[]
    for l in LS[:b]:
        c=cons(l)
        if c:T.append((c[0],pw.get(l,-1),l))
    T.sort(reverse=True);print('consistent orders, all incl. reversals: n',len(T),'above 1:',sum(t[0]>1.0005 for t in T),'mean',np.mean([t[0] for t in T]))
    for t in T[:8]:print('  %.4f pairwise %.4f %s'%(t[0],t[1],t[2][:90]))
    D=sorted([(t[0]-t[1],t[2]) for t in T if t[1]>=0],reverse=True);print('consistent minus pairwise: max %.4f, equal %d of %d'%(D[0][0],sum(abs(d[0])<1e-3 for d in D),len(D)));print([round(d[0],4) for d in D[:12]],min(D)[0])
