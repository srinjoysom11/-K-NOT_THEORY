import sys,random,math,time
from W import W
from axis import EU
from stress import bfacf
from multiprocessing import Pool
def val(x):
    w=W(x,2)
    if w is None: return None
    E=x.count('u')+x.count('d'); return w-.5*E-.125*(len(x)-E)
def run(a):
    seed,L,T=a; rng=random.Random(seed); t=time.time(); x=bfacf('enws',5000,L,rng); cur=val(x); cur=-9 if cur is None else cur
    best=(cur,x)
    while time.time()-t<T:
        T0=.35*(1-(time.time()-t)/T)+.05
        y=bfacf(x,rng.choice((1,1,2,3)),L,rng); v=val(y)
        if v is None: continue
        if v>=cur or rng.random()<math.exp((v-cur)/T0):
            x,cur=y,v
            if cur>best[0]: best=(cur,x)
    x=best[1];return L,round(best[0],3),len(x),'W',W(x,2),'E,U,C',EU(x,2),x
if __name__=='__main__':
    jobs=[(i,L,100) for L in(16,28,44,70) for i in range(4)]
    with Pool(4) as p:
        for r in p.imap(run,jobs): print(r,flush=True)
