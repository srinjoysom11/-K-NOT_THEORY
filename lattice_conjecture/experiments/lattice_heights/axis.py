import sys,random,math,time
from W import W,D
from stress import bfacf
from multiprocessing import Pool
def runs(w):
    i0=next(i for i in range(len(w)) if w[i]!=w[i-1]); w=w[i0:]+w[:i0]; r=[]
    for c in w:
        if r and r[-1][0]==c: r[-1][1]+=1
        else: r.append([c,1])
    return r
def EU(w,ax):
    r=runs(w); m=len(r); E=sum(l for c,l in r if D[c][0]==ax); U=0;Cn=0
    for i in range(m):
        a,b,c=r[i-1][0],r[i][0],r[(i+1)%m][0]
        if D[b][0]!=ax and D[a][0]!=ax: Cn+=1
        if D[b][0]!=ax and D[a][0]!=ax and D[c][0]==D[a][0] and a!=c: U+=1
    return E,U,Cn
def val(x,ax):
    w=W(x,ax)
    if w is None: return None
    E,U,C=EU(x,ax); return w-.5*E-.5*U
def run(a):
    seed,L,T=a; rng=random.Random(seed); t=time.time(); x='enws'
    x=bfacf(x,5000,L,rng); cur=val(x,2); 
    if cur is None: cur=-9
    best=(cur,x)
    while time.time()-t<T:
        y=bfacf(x,rng.choice((1,2,4)),L,rng); v=val(y,2)
        if v is None: continue
        if v>=cur or rng.random()<math.exp((v-cur)/.3):
            x,cur=y,v
            if cur>best[0]: best=(cur,x)
    return L,best[0],len(best[1]),EU(best[1],2),best[1]
if __name__=='__main__':
    jobs=[(i,L,60) for L in(12,20,30,50) for i in range(4)]
    with Pool(4) as p:
        for r in p.imap(run,jobs): print(r,flush=True)
