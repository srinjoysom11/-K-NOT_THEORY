import sys,random,math,time,csv
from W import W
from stress import bfacf
from multiprocessing import Pool
def f(x): 
    w=[W(x,k) for k in range(3)]
    return None if None in w else sum(w)
def run(a):
    seed,w,L,T=a; rng=random.Random(seed); t=time.time()
    x=bfacf(w,20000,L,rng); s=f(x)
    if s is None: return None
    val=lambda s,x:s-.75*min(len(x),10**9)-.0*len(x)
    cur=val(s,x)-.75*0; best=(cur,len(x),x) if len(x)>=L-6 else (-99,0,'')
    while time.time()-t<T:
        y=bfacf(x,rng.choice((1,2,4,8)),L,rng)
        if y==x or len(y)<L-8: 
            if len(y)<L-8 and len(y)<=len(x): continue
        s=f(y)
        if s is None: continue
        v=val(s,y)
        if v>=cur or rng.random()<math.exp((v-cur)/.35):
            x,cur=y,v
            if cur>best[0] and len(x)>=L-8: best=(cur,len(x),x)
    return best+(L,)
if __name__=='__main__':
    words={r['knot']:r['direction_word'] for r in csv.DictReader(open('../sc.csv'))}
    jobs=[(i,'enws',L,130) for L in(20,30,40,60) for i in range(4)]
    with Pool(4) as p: 
        for r in p.imap(run,jobs): print(r,flush=True)
