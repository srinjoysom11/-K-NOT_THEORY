# all-corner and nearly all-corner periodic strands: table cost, mixed cost
import sys,random,time
import strand_limit_unseen as gen
from strand_shapes import canon,ok
T,secs=sys.argv[1],float(sys.argv[2]);sys.argv=['x',T];r=random.Random(5);t0=time.time();S={}
while time.time()-t0<secs:
    n=r.randint(4,16);q=r.choice((0,0,.1,.25));w='e'
    while len(w)<n:
        c=[x for x in 'ewnsud' if ok(w+x)]
        if not c:break
        w+=w[-1] if r.random()<q and w[-1] in c else r.choice([x for x in c if x!=w[-1]] or c)
    if len(w)!=n or not gen.good(w):continue
    k=canon(w)
    if k in S:continue
    b=gen.f(k)[0]
    if b<0:continue
    c=sum(k[i]!=k[i-1] for i in range(len(k)))/len(k);S[k]=(.75*b+.25*(1+c)/1.5,b,c)
R=sorted(S.items(),key=lambda x:-x[1][0]);print(len(R),'tested; above 1.0588:',sum(v[0]>18/17 for _,v in R))
for k,v in R[:10]:print(k,[round(x,4) for x in v])
