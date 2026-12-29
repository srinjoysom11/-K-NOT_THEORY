import sys
from strand_shapes import norm
def norm2(w): return norm(w)
def spell(cyc,n=72):
    w=cyc[0];i=0
    while len(w)<n:
        i+=1;t=cyc[i%len(cyc)]
        c=[a for a in 'ewnsud' if (lambda r:(r if isinstance(r,str) else r[0]))(norm(w[-(len(t)-1):]+a))==t]
        if not c:return w,'break',i
        w+=c[0]
    return w
def period(w):
    for p in range(1,len(w)//2):
        if all(w[i]==w[i-p] for i in range(p,len(w))):return w[:p]
for a in sys.argv[1:]:
    w=spell(a.split(','));print(w,period(w) if isinstance(w,str) else '')
