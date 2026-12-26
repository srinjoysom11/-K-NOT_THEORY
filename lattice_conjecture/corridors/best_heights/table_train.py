"""Adversarial training of one offset table (one more edge of context). args: tag M secs_total secs_attack poolfiles... ; writes table.TAG.txt"""
import sys,subprocess,time,os,random,numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
tag,M,TT,TA=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]);F=sys.argv[5:];sys.argv=['x'];sys.path.insert(0,'.')
import shared as sh
var=sh.var;PK=[];nm=[];seen=set();LINE=[];JT=[];CT=[];t0=time.time();NW=int(os.environ.get('NW','2'))
def add(l):
    l=' '.join(l.split())
    if l in seen or len(l)>900:return
    seen.add(l)
    try:x=sh.load(l,2,6)
    except Exception:return
    if not x:return
    p=len(PK);PK.append(1);nm.append(l);L,Vw=x;w=1/(.75*L)/4;LINE.append(.5*sum(len(c) for c in l.split()[4::2] if len(set(c))==1)/(.75*L))
    for nz,C,J,ch in Vw:
        for sg in(1,-1):
            for q in range(4):
                R=lambda i,m=0:sh.rho(C[i],q+C[i]['zi']+C[i]['zo']+2*m*nz,sg)
                for i,j,m in J:
                    a,b=R(i),R(j,m);T=(C[j]['a']-C[i]['a']+4)%8-4;JT.append((p,w,b[0]-a[0]+sg*(C[j]['a']-C[i]['a']-T)//4,((b[1],b[2]),(a[1],-a[2]))))
                for P in ch:
                    o=[]
                    for i,j,m,off in P:
                        k=sh.crossK(C[i],C[j],off,sg)
                        if k is None:continue
                        a,b=R(i),R(j,m);o.append((k-(b[0]-a[0]),((b[1],-b[2]),(a[1],a[2]))))
                    if o and min(x[0] for x in o)+2*M>0:CT.append((p,w,o))
def fit(x,rounds):
    nv=len(var);x=np.r_[x,np.zeros(nv-len(x))];ev=lambda f:sum(c*x[v] for v,c in f if v is not None);best=(9,9);bx=x;con0=np.array(LINE)
    for it in range(rounds+1):
        val=con0.copy();ch=[]
        for p,w,c,f in JT:val[p]+=.5*w*abs(c+ev(f))
        for p,w,o in CT:
            u=[c+ev(f) for c,f in o];b=min(u);val[p]+=w*max(0,b);ch.append(u.index(b))
        z=(round(val.max(),5),val.mean())
        if z<best:best=z;bx=x.copy();bv=val
        elif it>1:break
        if it==rounds:break
        I=[];K=[];X=[];B=[];n=nv;agg={};con=con0.copy();P=[{} for _ in PK]
        def lin(f):
            d={}
            for v,c in f:
                if v is not None and c:d[v]=d.get(v,0)+c
            return tuple(sorted((k,v) for k,v in d.items() if v))
        def row(d,b):
            for k,v in d.items():I.append(len(B));K.append(k);X.append(v)
            B.append(b)
        for p,w,c,f in JT:
            d=lin(f)
            if not d:con[p]+=.5*w*abs(c)
            else:q=agg.setdefault(('j',c,d),{});q[p]=q.get(p,0)+.5*w
        for (p,w,o),u in zip(CT,ch):
            c,f=o[u];d=lin(f)
            if not d:con[p]+=w*max(0,c)
            else:q=agg.setdefault(('c',c,d),{});q[p]=q.get(p,0)+w
        for (t,c,d),ps in agg.items():
            row({**dict(d),n:-1.},-c)
            if t=='j':row({**{k:-v for k,v in d},n:-1.},c)
            for p,w in ps.items():P[p][n]=w
            n+=1
        lam=n;n+=1;ob=np.zeros(n);ob[lam]=1;eps=1e-2/len(PK)
        for p in range(len(PK)):
            row({**P[p],lam:-1.},-con[p])
            for k,v in P[p].items():ob[k]+=eps*v
        Q=linprog(ob,A_ub=csr_matrix((X,(I,K)),shape=(len(B),n)),b_ub=B,bounds=[(-M,M)]*nv+[(0,None)]*(n-nv),method='highs-ipm')
        if Q.status:print('lp',Q.message);break
        x=Q.x[:nv]
    return best,bx,bv
for f in F:
    for l in open(f):add(l)
print(tag,'start',len(PK),'%.0fs'%(time.time()-t0),flush=True);x=np.zeros(len(var));c=0
while time.time()-t0<TT:
    A=fit(x,4)
    if c%4==0:
        A2=fit(np.zeros(len(var)),5)
        if A2[0]<A[0]:A=A2
    best,x,bv=A;T=f'table.{tag}.txt'
    with open(T,'w') as f:
        for (w,q,s),i in var.items():
            if i<len(x) and abs(x[i])>1e-9:f.write('%s %d %d %.7f\n'%(''.join(map(str,w)),q,s,x[i]))
    print(tag,'cycle',c,'packings',len(PK),'entries',len(var),'fit max %.4f mean %.4f'%best,'at 1:',int((bv>.9999).sum()),'%.0fs'%(time.time()-t0),flush=True)
    sf=f'seed.{tag}'
    with open(sf,'w') as f:
        o=np.argsort(-bv)[:60];f.write('\n'.join(nm[i] for i in o if len(nm[i])<250)+'\n')
    pr=[subprocess.Popen(['./table_attack',str(random.randrange(10**6)),str(TA),str(4+k),sf],stdout=subprocess.PIPE,text=True,env=dict(os.environ,RULE=T)) for k in range(NW)]
    R=[]
    for p in pr:
        for l in p.communicate()[0].split('\n'):
            if l[:1] in '01' and l:v,l=l.split(None,1);R.append((float(v),l))
    R.sort(reverse=True);cnt=0;vals={}
    for v,l in R:
        k=(round(v,3),l.split()[0:3].__str__());vals[k]=vals.get(k,0)+1
        if vals[k]<=2 and v>.9:add(l);cnt+=1
        if cnt>=40:break
    print('   attack worst',R[0] if R else None,'above 1:',sum(v>1.0001 for v,_ in R),flush=True);c+=1
