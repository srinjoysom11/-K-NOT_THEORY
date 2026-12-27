import os,random,sys,time
import strand_window_ends as winc
from strand_shapes import ok
r=random.Random(5);B={c:winc.start('table_K7.txt',c) for c in(3,4,5,6,8,12)};t0=time.time();n=k=0;worst=0
def ask(b,w,c,m):
    b.stdin.write(f'{w} {c} {m}\n');b.stdin.flush();T={}
    while 1:
        l=b.stdout.readline()
        if l[0]=='e':return T
        t=l.split()
        if l[0]=='p':q=(t[1],tuple(t[5:25]));T[q]=max(T.get(q,0),float(t[4]))
        if l[0]=='j':T['j'+t[1]]=float(t[2])
while time.time()-t0<30:
    w='e'
    while len(w)<26:
        L=[x for x in 'ewnsud' if ok(w+x)]
        w+=w[-1] if w[-1] in L and r.random()<.45 else r.choice(L)
    T={c:ask(b,w,12,2) for c,b in B.items()};n+=1;cs=sorted(B)
    for a,b in zip(cs,cs[1:]):
        for q,v in T[b].items():
            k+=1;d=v-T[a].get(q,0)
            if d>1e-7:
                if d>worst:worst=d;print('LONGER CONTEXT IS LARGER',w,a,b,q,'%.5f %.5f'%(T[a].get(q,0),v))
print('words',n,'comparisons',k,'worst',worst)
