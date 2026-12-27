"""Best cutting of a periodic strand into blocks when a block (with its context) sees N letters. args table N1,N2,.. shapes"""
import sys,time,strand_window_lp as win,strand_window_ends as winc
from strand_limit import V,Lt
b=winc.start(sys.argv[1],20)
def blk(x,c,ms):
    b.stdin.write(f'{x} {c} {max(ms)}\n');b.stdin.flush();J=[];P=[]
    while 1:
        l=b.stdout.readline()
        if l[0]=='e':break
        t=l.split()
        if l[0]=='j':J.append(float(t[2]))
        if l[0]=='p':P.append((int(t[1]),int(t[2]),int(t[3]),float(t[4]),[tuple(map(int,t[5+4*q:9+4*q])) for q in range(5)],0))
    pos=[(0,0,0)]
    for c_ in x:pos.append(tuple(p+d for p,d in zip(pos[-1],V[Lt.index(c_)])))
    return {m:(sum(J[:m])+win.win(max(ms),x,[p for p in P if p[0]<m],0,m,set(pos),pos[c:])[0])/.75 for m in ms}
def best(w,N,M=(1,2,3,4,5,6)):
    n=len(w);W=w*(60//n+3);E=[]
    for a in range(n):
        o=(30//n+1)*n+a
        for m in M:
            if N-m<6:continue
            l=(N-m)//2;E.append((a,m,min(blk(W[o-q:o-q+N],q,(m,))[m] for q in {l,N-m-l})))
    lo,hi=0,3
    while hi-lo>1e-4: # negative cycle test
        r=(lo+hi)/2;d=[0]*n;ch=1
        for _ in range(n+1):
            ch=0
            for a,m,v in E:
                if d[a]+v-r*m<d[(a+m)%n]-1e-9:d[(a+m)%n]=d[a]+v-r*m;ch=1
            if not ch:break
        if ch:hi=r
        else:lo=r
    return hi
if __name__=='__main__':
    for w in sys.argv[3:]:
        t=time.time();print(w,' '.join('N%d %.4f'%(N,best(w,N)) for N in map(int,sys.argv[2].split(','))),'%.0fs'%(time.time()-t),flush=True)
