"""Limit of a table on shapes it was not trained on. args: table secs file | table secs rand minlen maxlen"""
import sys,time,random,threading,subprocess
from multiprocessing import Pool
import strand_limit as slp
from strand_shapes import ok,canon,V
def good(w):
    n=len(w)
    if any(n%k==0 and w==w[:k]*(n//k) for k in range(1,n)):return 0
    if not any(w.count(a)!=w.count(b) for a,b in('ew','ns','ud')):return 0
    W=w*(30//n+2)
    if not ok(W):return 0
    p=(0,0,0);P={p}
    for c in W:
        p=tuple(a+b for a,b in zip(p,V[c]))
        if p in P:return 0
        P.add(p)
    return 1
B=None
def f(w):
    global B
    if B is None:B=slp.Bin(sys.argv[1])
    try:return slp.bound(B,w)[0],w
    except Exception as e:B=None;return -1,w+' '+repr(e)[:60]
def rnd(a,b,seed):
    r=random.Random(seed)
    while 1:
        n=r.randint(a,b);w='e'
        for _ in range(n-1):
            c=[x for x in 'ewnsud' if ok(w+x)]
            if not c:break
            w+=w[-1] if w[-1] in c and r.random()<.45 else r.choice(c)
        if len(w)==n and good(w):yield canon(w)
def mut(seeds,seed,mx=18):
    r=random.Random(seed);seen=set()
    while 1:
        w=r.choice(seeds);k=r.randrange(len(w));w=w[k:]+w[:k]
        for _ in range(r.choice((1,1,2,3))):
            z=r.random();i=r.randrange(len(w));j=min(len(w),i+r.randint(1,4))
            if z<.25:w=w[:i]+w[i+1:]
            elif z<.5:w=w[:i]+r.choice('ewnsud')+w[i:]
            elif z<.65:w=w[:i]+r.choice('ewnsud')+w[i+1:]
            elif z<.8:w=w[:j]+w[i:j]+w[j:]
            else:
                v=r.choice(seeds);p=list('ew'),list('ns'),list('ud');p=[q[::r.choice((1,-1))] for q in r.sample(p,3)];m={a:b for s,d in zip(('ew','ns','ud'),p) for a,b in zip(s,d)};v=''.join(m[c] for c in v);w=w+v
            if not w:break
        if 1<len(w)<=mx and good(w):
            c=canon(w)
            if c not in seen:seen.add(c);yield c
if __name__=='__main__':
    t=time.time();T=float(sys.argv[2])
    it=None if sys.argv[3]=='mut' else (w for w in open(sys.argv[3]).read().split()) if sys.argv[3]!='rand' else rnd(int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]))
    if sys.argv[3]=='mut':it=mut(open(sys.argv[4]).read().split(),int(sys.argv[5]))
    R=[]
    with Pool(4) as p:
        def lim():
            for w in it:
                if time.time()-t>T:return
                yield w
        import itertools
        g=lim()
        while 1:
            c=list(itertools.islice(g,32))
            if not c:break
            R+=p.map(f,c,1)
    R.sort(reverse=True);E=[x for x in R if x[0]<0];R=[x for x in R if x[0]>=0]
    print(sys.argv[3:],'shapes',len(R),'errors',len(E),E[:2],'above 1.0588:',sum(r>18/17 for r,_ in R),'above 1.034:',sum(r>1.034 for r,_ in R),'%.0fs'%(time.time()-t))
    for r,w in R[:12]:print('  %.4f %s'%(r,w))
    open('gen.'+'_'.join(sys.argv[3:]).replace('/','_')+'.out','w').write('\n'.join('%.6f %s'%x for x in R)+'\n')
