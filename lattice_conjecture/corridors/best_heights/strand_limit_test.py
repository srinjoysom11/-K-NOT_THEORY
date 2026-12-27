import strand_limit as slp,random,sys,time
from strand_shapes import canon,ok
random.seed(int(sys.argv[2]));D={}
for l in open('zz'):
    _,v,w=l.split()
    if len(w)<=int(sys.argv[3]):
        for k in range(1,len(w)+1):
            if len(w)%k==0 and w==w[:k]*(len(w)//k):w=w[:k];break
        if not ok(w*(24//len(w)+2)):continue
        if not any(sum(x)-sum(y) for x,y in (([c==a for c in w],[c==b for c in w]) for a,b in ('ew','ns','ud'))):continue
        c=canon(w);D[c]=max(D.get(c,0),float(v))
W=sorted(D,key=D.get,reverse=True);print(len(W),'shapes');W=W[:12]+random.sample(W,min(len(W),40));b=slp.Bin(sys.argv[1]);t=time.time();bad=0;n=0;m=9
for w in W:
    if time.time()-t>85:break
    r,*_=slp.bound(b,w);n+=1;bad+=r<D[w]-1e-6;m=min(m,r-D[w]);
    if n<=12 or r<D[w]-1e-6:print('packing %.4f limit %.4f'%(D[w],r),w,flush=True)
print('tested',n,'violations',bad,'smallest margin %.5f'%m)
