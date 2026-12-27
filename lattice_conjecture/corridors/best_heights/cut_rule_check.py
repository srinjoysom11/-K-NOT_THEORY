"""Independent check of a bounded cut rule: reads the finished table u (from DUMP) and tests at every word
u(x)[p] >= T(p), where T(p) = min( max over predecessors y of u(y)[p+1],  min_{a<p} T(a)+v(x,a,p)-rho(p-a) );
the last p has only the second part. Along a strand the running excess E(p) is at most T(p): it is the same cut seen from the
previous word, and it is E(a) plus the cost of the block a..p minus rho(p-a). So E stays below max u and the mean is at most rho.
Blocks without a computed limit count as infinite. args N rho table valuefiles...   Shares no code with cut_rule.cpp."""
import sys,numpy as np
from multiprocessing import Pool
N=int(sys.argv[1]);rho=float(sys.argv[2]);M=N-6;A='ewnsud';OP=dict(zip(A,'wesndu'))
def canon(s):
    m={};k=0
    for c in s:
        if c not in m:m[c]=A[2*k];m[OP[c]]=A[2*k+1];k+=1
    return ''.join(m[c] for c in s)
W=open(f'words{N}').read().split();IX={w:i for i,w in enumerate(W)};U=np.fromfile(sys.argv[3],dtype=np.float32).reshape(len(W),M+1).astype(float)
D=[]
for f in sys.argv[4:]:
    d={}
    for l in open(f):
        t=l.split();K=len(t[0])
        if len(t)==1+(K-6)*(K-5)//2:d[t[0]]=np.array(t[1:],dtype=np.float32)
    D.append((K,d))
def job(r):
    worst=-9;pred=0;bad=[]
    for i in range(*r):
        x=W[i];v={}
        for K,d in D:
            for t in range(N-K+1):
                y=d.get(canon(x[t:t+K]))
                if y is None:continue
                k=0
                for a in range(K-6):
                    for m in range(1,K-6-a+1):
                        q=(t+a,t+a+m);z=float(y[k]);k+=1
                        if z<v.get(q,99):v[q]=z
        P=[IX[y] for y in {canon(c+x[:-1]) for c in A} if y in IX];pred+=len(P)
        T=[]
        for p in range(M+1):
            if not P:break
            b=min([T[a]+v.get((a,p),1e9)-rho*(p-a) for a in range(p)]+([max(U[j,p+1] for j in P)] if p<M else []))
            T.append(b)
            e=b-U[i,p]
            if e>worst:worst=e
            if e>3e-5:bad.append((x,p,e))
    return worst,pred,len(bad),bad[:2]
if __name__=='__main__':
    n=len(W);S=[(a,min(n,a+20000)) for a in range(0,n,20000)]
    with Pool(2) as p:R=p.map(job,S,chunksize=1)
    print('words',n,'predecessor links',sum(r[1] for r in R),'violations',sum(r[2] for r in R),'largest gap %.2e'%max(r[0] for r in R),'largest u %.4f smallest u %.4f'%(U.max(),U.min()),[b for r in R for b in r[3]][:3])
