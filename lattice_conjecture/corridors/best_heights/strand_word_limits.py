"""Limits of all blocks inside given words. args table wordfile outfile [c=3]. Output line: word v(a,m).. for a=0..M-1, m=1..M-a (sites c+a..), unit 3/4 edge"""
import sys,os,strand_window_ends as winc,strand_window_lp as win
from multiprocessing import Pool
from strand_limit import V,Lt
B=None;TAB=sys.argv[1] if len(sys.argv)>1 else ''
def vals(x,c=3):
    global B
    if B is None:B=winc.start(TAB,20)
    M=len(x)-2*c;B.stdin.write(f'{x} {c} {M}\n');B.stdin.flush();J=[];P=[]
    while 1:
        l=B.stdout.readline()
        if l[0]=='e':break
        q=l.split()
        if l[0]=='j':J.append(float(q[2]))
        if l[0]=='p':P.append((int(q[1]),int(q[2]),int(q[3]),float(q[4]),[tuple(map(int,q[5+4*k:9+4*k])) for k in range(5)],0))
    pos=[(0,0,0)]
    for ch in x:pos.append(tuple(p+d for p,d in zip(pos[-1],V[Lt.index(ch)])))
    on=set(pos)
    return x,[(sum(J[a:a+m])+win.win(M,x,[p for p in P if a<=p[0]<a+m],a,m,on,pos[c:])[0])/.75 for a in range(M) for m in range(1,M-a+1)]
if __name__=='__main__':
    ws=open(sys.argv[2]).read().split();done=set()
    if os.path.exists(sys.argv[3]):done={l.split()[0] for l in open(sys.argv[3]) if l.endswith('\n')}
    with Pool(4) as p,open(sys.argv[3],'a') as f:
        for x,v in p.imap_unordered(vals,[w for w in ws if w not in done],chunksize=4):f.write(x+' '+' '.join('%.6f'%q for q in v)+'\n');f.flush()
