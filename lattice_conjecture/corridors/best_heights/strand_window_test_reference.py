# new program with short context against old program with long context
import os,random,time
from strand_shapes import ok
import subprocess
def st(e,c):return subprocess.Popen([e,'W',str(c)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,env=dict(os.environ,RULE='table_H0.txt'))
import sys
r=random.Random(int(sys.argv[1]));O=st('./strand_limit_reference',12);B={c:st('./strand_limit',c) for c in(3,4,5,6,8,12)};t0=time.time();n=k=bad=0;d12=0;dm=0
def ask(b,w,c,m,fin=0):
    b.stdin.write(f'{w} {c} {m}\n');b.stdin.flush();T={}
    while 1:
        l=b.stdout.readline()
        if l[0]=='e':return T
        t=l.split()
        if l[0]=='p' and not(fin and t[-1]!='0'):q=(t[1],tuple(t[5:25]));T[q]=max(T.get(q,0),float(t[4]))
while time.time()-t0<95:
    w='e'
    while len(w)<26:
        L=[x for x in 'ewnsud' if ok(w+x)]
        if not L:w='e';continue
        w+=w[-1] if w[-1] in L and r.random()<.45 else r.choice(L)
    R=ask(O,w,12,2,1);n+=1
    for c,b in B.items():
        T=ask(b,w,12,2)
        for q,v in R.items():
            k+=1
            if v>T.get(q,0)+1e-7:
                bad+=1
                if bad<5:print('BELOW',w,c,q,v,T.get(q,0))
        if c==12:
            for q,v in T.items():dm=max(dm,v-R.get(q,0))
print('words',n,'comparisons',k,'below the long-view value',bad,'| largest excess of new over old at context 12: %.2e'%dm)
