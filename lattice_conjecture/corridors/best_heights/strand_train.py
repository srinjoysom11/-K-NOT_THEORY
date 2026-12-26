"""Train one offset table so that EVERY STRAND (joints + half of its crossings) stays below 3/4 per edge.
args: tag M total_secs attack_secs start_table|- pools... ; env NW attackers. Compile table_attack.cpp first"""
import sys,subprocess,time,os,random,numpy as np
from collections import defaultdict
from scipy.sparse import csr_matrix
import highspy
tag,M,TT,TA,ST=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),sys.argv[5];F=sys.argv[6:];NW=int(os.environ.get('NW','2'));KEEP=int(os.environ.get('KEEP','3000'))
var={};seen=set();rows=[];t0=time.time()   # row: (const, {jointform:w}, {chainoptions:w}, name)
sigs=set()
def lin(c,a,sa,b,sb):
    if a==b and a>=0:sa,b,sb=sa+sb,-1,0
    f=[(v,s) for v,s in((a,sa),(b,sb)) if v>=0 and s];return (c,tuple(sorted(f)))
def add(L):
    L=[l for l in L if l not in seen]
    if not L:return 0
    seen.update(L);o=subprocess.run(['./table_attack','lp',str(M)],input='\n'.join(L)+'\n',capture_output=True,text=True).stdout;ids={};n0=len(rows);cur=None
    def flush():
        if not cur:return
        for (l,line),j,c in zip(cur[1],cur[2],cur[3]):
            if not j and not c:continue
            k0=.5*l/(.75*l) if line else 0.;sg=(l if line else 0,round(1/l,9),tuple(sorted(j.items())),tuple(sorted(c.items())))
            h=hash(sg)
            if h in sigs:continue
            sigs.add(h);w=1/(.75*l)/8;rows.append([k0,{a:w*b for a,b in j.items()},{a:w*b for a,b in c.items()},cur[0]])
    for x in o.split('\n'):
        t=x.split()
        if not t:continue
        if t[0]=='V':k=(t[2],int(t[3]),int(t[4]));ids[int(t[1])]=var.setdefault(k,len(var))
        elif t[0]=='P':flush();cur=[x[2:],[],[],[]]
        elif t[0]=='L':z=list(map(int,t[1:]));cur[1]=list(zip(z[::2],z[1::2]));cur[2]=[defaultdict(int) for _ in cur[1]];cur[3]=[defaultdict(int) for _ in cur[1]]
        elif t[0]=='J':
            s,c,a,sa,b,sb=map(int,t[1:]);k,f=lin(c,ids.get(a,-1),sa,ids.get(b,-1),sb)
            if k or f:
                if f and (f[0][1]<0):k,f=-k,tuple((v,-u) for v,u in f)
                cur[2][s][k,f]+=1
        elif t[0]=='C':
            z=list(map(int,t[1:]));op=tuple(sorted({lin(z[q],ids.get(z[q+1],-1),z[q+2],ids.get(z[q+3],-1),z[q+4]) for q in range(3,len(z),5)}));cur[3][z[0]][op]+=1;cur[3][z[1]][op]+=1
    flush();return len(rows)-n0
def fit(x,rounds):
    nv=len(var);x=np.r_[x,np.zeros(nv-len(x))];best=(9,9);bx=x;R=rows
    for it in range(rounds+1):
        ev=lambda q:q[0]+sum(s*x[v] for v,s in q[1]);J={};C={};val=np.zeros(len(R))
        for r,(k0,j,c,_) in enumerate(R):
            t=k0
            for q,w in j.items():
                if q not in J:J[q]=abs(ev(q))
                t+=w*J[q]
            for q,w in c.items():
                if q not in C:u=min(q,key=ev);C[q]=(max(0,ev(u)),u)
                t+=w*C[q][0]
            val[r]=t
        z=(round(val.max(),5),val.mean())
        if z<best:best=z;bx=x.copy();bv=val
        elif it>1:break
        if it==rounds:break
        I=[];K=[];X=[];B=[];n=nv;tv={}
        def row(d,b):
            i=len(B)
            for k,v in d:I.append(i);K.append(k);X.append(v)
            B.append(b)
        def term(kind,q):
            nonlocal n
            if (kind,q) not in tv:
                tv[kind,q]=n;row(list(q[1])+[(n,-1.)],-q[0])
                if kind=='j':row([(v,-s) for v,s in q[1]]+[(n,-1.)],q[0])
                n+=1
            return tv[kind,q]
        rr=[]
        order=range(len(R))
        for r in order:
            k0,j,c,_=R[r];d=defaultdict(float);t=k0
            for q,w in j.items():
                if q[1]:d[term('j',q)]+=w
                else:t+=w*abs(q[0])
            for q,w in c.items():
                u=C[q][1]
                if u[1]:d[term('c',u)]+=w
                else:t+=w*max(0,u[0])
            rr.append((t,d))
        lam=n;n+=1;ob=np.zeros(n);ob[lam]=1;eps=1e-2/len(rr)
        for t,d in rr:
            row(list(d.items())+[(lam,-1.)],-t)
            for k,v in d.items():ob[k]+=eps*v
        A=csr_matrix((X,(I,K)),shape=(len(B),n)).tocsc();h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('solver','ipm');h.setOptionValue('run_crossover','off');h.setOptionValue('threads',1);h.setOptionValue('time_limit',600.)
        m=highspy.HighsLp();m.num_col_=n;m.num_row_=len(B);m.col_cost_=ob;inf=highspy.kHighsInf;m.col_lower_=np.r_[np.full(nv,-M),np.zeros(n-nv)];m.col_upper_=np.r_[np.full(nv,M),np.full(n-nv,inf)];m.row_lower_=np.full(len(B),-inf);m.row_upper_=np.array(B,float);m.a_matrix_.format_=highspy.MatrixFormat.kColwise;m.a_matrix_.start_=A.indptr;m.a_matrix_.index_=A.indices;m.a_matrix_.value_=A.data
        h.passModel(m);h.run();x=np.clip(np.array(h.getSolution().col_value)[:nv],-M,M)
    return best,bx,bv
def norm(l):return ' '.join(l.split())
P=[norm(l) for f in F for l in open(f) if len(l)<900];add(list(dict.fromkeys(P)));x=np.zeros(len(var))
if ST!='-':
    for l in open(ST):
        w,q,s,v=l.split();k=(w,int(q),int(s));i=var.setdefault(k,len(var))
        if i>=len(x):x=np.r_[x,np.zeros(i+1-len(x))]
        x[i]=float(v)
print(tag,'packings',len(seen),'strands',len(rows),'entries',len(var),'%.0fs'%(time.time()-t0),flush=True);c=0
while time.time()-t0<TT:
    best,x,bv=fit(x,3);T=f'table.{tag}.txt'
    with open(T,'w') as f:
        for (w,q,s),i in var.items():
            if i<len(x) and abs(x[i])>1e-6:f.write('%s %d %d %.7f\n'%(w,q,s,x[i]))
    print(tag,'cycle',c,'strands',len(rows),'entries',len(var),'fit max %.4f mean %.4f'%best,'at max',int((bv>best[0]-1e-3).sum()),'%.0fs'%(time.time()-t0),flush=True)
    sf=f'seed.{tag}'
    with open(sf,'w') as f:
        o=[rows[i][3] for i in np.argsort(-bv)[:300]];o=[l for l in dict.fromkeys(o) if len(l)<300][:80];f.write('\n'.join(o)+'\n')
    pr=[]
    for k in range(NW):
        e=dict(os.environ,RULE=T,STR='1')
        if k%2==0:e['SKEW']='1'
        pr.append(subprocess.Popen(['./table_attack',str(random.randrange(10**6)),str(TA),str(4+random.randrange(3)),sf],stdout=subprocess.PIPE,text=True,env=e))
    Rr=[]
    for p in pr:
        for l in p.communicate()[0].split('\n'):
            if l[:1] in '01' and l:v,l=l.split(None,1);Rr.append((float(v),norm(l)))
    Rr.sort(reverse=True);new=[l for v,l in Rr if v>min(.95,best[0]-.02)][:150]
    print('   attack worst',Rr[0] if Rr else None,'above 1:',sum(v>1.0001 for v,_ in Rr),'new strands',add(new),flush=True);c+=1
