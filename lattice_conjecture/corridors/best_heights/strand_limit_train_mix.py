"""Fit one offset table to the guaranteed site bound (site.cpp T). args: tag M secs start|- strandfile ; env NP"""
import sys,os,time,subprocess,numpy as np
from collections import defaultdict
from scipy.sparse import csr_matrix
import highspy
tag,M,TT,ST,SF=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),sys.argv[4],sys.argv[5];NP=int(os.environ.get('NP','4'))
strands=list(dict.fromkeys(open(SF).read().split()));var={};names=[];x=np.zeros(0)
def vid(k):
    global x
    if k not in var:var[k]=len(var);names.append(k);x=np.r_[x,0.]
    return var[k]
if ST!='-':
    for l in open(ST):w,q,g,v=l.split();i=vid(f'{w}_{q}_{g}');x[i]=float(v)
def save(f,x):
    with open(f,'w') as h:
        for k,i in var.items():
            if abs(x[i])>1e-7:w,q,g=k.rsplit('_',2);h.write(f'{w} {q} {g} {x[i]:.8f}\n')
def lin(t):
    c=float(t[0]);d=defaultdict(int)
    for i in range(1,len(t),2):d[vid(t[i])]+=int(t[i+1])
    return c,tuple(sorted((k,v) for k,v in d.items() if v))
MB=float(os.environ.get('MIX','0'));SH=lambda s:(1+sum(s[i]!=s[i-1] for i in range(len(s)))/len(s))/1.5 # second bound: 6 alpha <= L + C
X0=x.copy();DR=float(os.environ.get('DR','2e-5'))
J={} # strand -> (const, {absform:w}); 
cuts=defaultdict(dict) # strand -> {cut:1}; cut = (floor, ((weight,options),...))
import strand_limit as slp
from multiprocessing import Pool
def work(a):
    tab,s=a;b=work.__dict__.get('b')
    if b is None or work.tab!=tab:
        if b:b.p.kill();b.p.stdout.close()
        work.b=b=slp.Bin(tab);work.tab=tab
    return s,slp.bound(b,s,True)
PO=None
def run(tab,L):
    global PO
    n=globals()['CNT']=globals().get('CNT',0)+1;import shutil;tt=f'{tab}{n%2}';shutil.copy(tab,tt)
    if PO is None:PO=Pool(NP)
    val={};new=0
    for s,(res,_,js,pc) in PO.imap_unordered(work,[(tt,s) for s in L]):
        val[s]=(1-MB)*res+MB*SH(s);c0=.5*len(s);ab=defaultdict(float)
        for l in js:
            t=l[1:].split()
            if l[0]=='G':c0-=.25*int(t[0])
            else:
                c,f=lin(t)
                if not f:c0+=abs(c)/8
                else:
                    if f[0][1]<0:c,f=-c,tuple((a,-b) for a,b in f)
                    ab[c,f]+=.125
        J[s]=(c0,dict(ab));p=defaultdict(float)
        for x,F in pc:
            for l in F:
                if l[:1]=='P':n1=int(l[1:])
                elif l[:1]=='C':
                    o=tuple(sorted({lin(q.split()) for q in l[1:].split('|')[1:]}))
                    if o:p[o]+=round(x,7)/8/n1
        k=(0.,tuple(sorted(p.items())))
        if k not in cuts[s]:cuts[s][k]=1;new+=1
    return val,new
def solve(x0,R):
    nv=len(var);I=[];K=[];X=[];B=[];n=nv;tv={}
    ev=lambda q:q[0]+sum(s*x0[v] for v,s in q[1])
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
    lam=n;n+=1;ob=np.zeros(n);ob[lam]=1;eps=2e-3/len(J)
    for s,(c0,ab) in J.items():
        m=.75*len(s);d=defaultdict(float)
        for q,w in ab.items():d[term('j',q) ]+=w/m*(1-MB)
        sg=n;n+=1  # largest contact total of this strand
        for fl,pc in cuts[s]:
            e=defaultdict(float);b=fl
            for o,w in pc:
                u=min(o,key=ev)
                if u[1]:e[term('c',u)]+=w
                else:b+=max(0,u[0])*w
            row(list(e.items())+[(sg,-1.)],-b)
        d[sg]+=(1-MB)/m
        if n>len(ob):ob=np.r_[ob,np.zeros(n-len(ob))]
        for k,v in d.items():ob[k]+=eps*v
        row(list(d.items())+[(lam,-1.)],-(1-MB)*c0/m-MB*SH(s))
    # small price for leaving the start table, so that offsets no trained shape needs stay where they are
    dv=n;n+=nv;ob=np.r_[ob,np.zeros(max(0,n-len(ob)))];ob[dv:dv+nv]=DR;xs=np.r_[X0,np.zeros(nv-len(X0))]
    for v in range(nv):row([(v,1.),(dv+v,-1.)],xs[v]);row([(v,-1.),(dv+v,-1.)],-xs[v])
    A=csr_matrix((X,(I,K)),shape=(len(B),n)).tocsc();h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('solver','ipm');h.setOptionValue('run_crossover','off');h.setOptionValue('threads',1);h.setOptionValue('time_limit',600.)
    m=highspy.HighsLp();m.num_col_=n;m.num_row_=len(B);m.col_cost_=np.r_[ob,np.zeros(n-len(ob))];inf=highspy.kHighsInf;m.col_lower_=np.r_[np.maximum(x0-R,-M),np.zeros(n-nv)];m.col_upper_=np.r_[np.minimum(x0+R,M),np.full(n-nv,inf)];m.row_lower_=np.full(len(B),-inf);m.row_upper_=np.array(B,float);m.a_matrix_.format_=highspy.MatrixFormat.kColwise;m.a_matrix_.start_=A.indptr;m.a_matrix_.index_=A.indices;m.a_matrix_.value_=A.data
    h.passModel(m);h.run();z=np.array(h.getSolution().col_value);return np.clip(z[:nv],-M,M),z[lam],(len(B),n)
t0=time.time();best=9;c=0;r=.1;xb=x.copy();y=x
while time.time()-t0<TT:
    T=f'sf.{tag}.cur';save(T,y);t1=time.time();val,new=run(T,strands);w=max(val.values());y=np.r_[y,np.zeros(len(var)-len(y))]
    top=' '.join('%s:%.4f'%(q,val[q]) for q in sorted(val,key=val.get,reverse=True)[:4]);pr=best-(l if c else 0)
    if w<best-1e-6:
        if c and best-w>.4*pr:r=min(r*2,1)
        best=w;xb=y;save(f'sf.{tag}.best',y)
    elif w-best>pr:r*=.5
    xb=np.r_[xb,np.zeros(len(var)-len(xb))]
    print(tag,'it',c,'max',top,'best %.4f'%best,'new',new,'vars',len(var),'run %.0fs'%(time.time()-t1),end=' ',flush=True);t1=time.time()
    y,l,sz=solve(xb,r);print('lp %.4f r %.4f'%(l,r),sz,'%.0fs'%(time.time()-t1),'t %.0f'%(time.time()-t0),flush=True);c+=1
    if best-l<1e-4 and r>.05:break
    if r<1e-4:break
