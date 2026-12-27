"""window version with unknown ends: m sites, context c each side; mean over the positions of a repeated shape. args table c m shapes"""
import sys,os,subprocess,time,numpy as np
from strand_limit import V,Lt
import strand_window as win
def start(tab,c):return subprocess.Popen(['./strand_limit','W',str(c)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,env=dict(os.environ,RULE=tab))
def value(b,w,c,m):
    b.stdin.write(f'{w} {c} {m}\n');b.stdin.flush();J=0;P=[]
    while 1:
        l=b.stdout.readline()
        if l[0]=='e':break
        t=l.split()
        if l[0]=='j':J+=float(t[2])
        if l[0]=='p':P.append((int(t[1]),int(t[2]),int(t[3]),float(t[4]),[tuple(map(int,t[5+4*q:9+4*q])) for q in range(5)]))
        if l[0]=='c':b.cut=l.strip()
    pos=[(0,0,0)]
    for x in w:pos.append(tuple(a+d for a,d in zip(pos[-1],V[Lt.index(x)])))
    return J+win.win(m,w,P,0,m,set(pos),pos[c:])
if __name__=='__main__':
    tab,c,m=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);b=start(tab,c)
    for w in sys.argv[4:]:
        t=time.time();n=len(w);W=w*((2*c+m)//n+2);print(w,'c',c,'m',m,'%.4f'%(np.mean([value(b,W[a:a+2*c+m],c,m) for a in range(n)])/m/.75),b.cut,'%.0fs'%(time.time()-t),flush=True)
