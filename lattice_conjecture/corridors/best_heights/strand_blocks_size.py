"""Block search. Claim to check: for every strand S (no reversals) and every start point there is m with
limit(block of m sites after the start, only the known word around it) <= RHO*.75*m. Then S can be cut into blocks, so its mean is <= RHO.
Size estimate by random descents (Knuth). args: table RHO seconds seed maxlen"""
import sys,time,random,math,os
from strand_limit import V,Lt
from strand_shapes import ok
import strand_window as win,strand_window_ends as winc
def blocks(b,w,a,rho,M=(2,3,4,6,8,11,15)):
    """best m; start point after a letters"""
    r=len(w)-a;ms=[m for m in M if m<=r-1]
    if not ms:return 0,9
    J,P=[],[]
    b.stdin.write(f'{w} {a} {ms[-1]}\n');b.stdin.flush()
    while 1:
        l=b.stdout.readline()
        if l[0]=='e':break
        t=l.split()
        if l[0]=='j':J.append(float(t[2]))
        if l[0]=='p':P.append((int(t[1]),int(t[2]),int(t[3]),float(t[4]),[tuple(map(int,t[5+4*q:9+4*q])) for q in range(5)]))
    pos=[(0,0,0)]
    for x in w:pos.append(tuple(p+d for p,d in zip(pos[-1],V[Lt.index(x)])))
    be=(0,9)
    for m in ms:
        v=(sum(J[:m])+win.win(len(J),w,[p for p in P if p[0]<m],0,m,set(pos),pos[a:]))/m/.75
        if v<be[1]:be=(m,v)
        if v<=rho:break
    return be
def side(w,a):return 'L' if a<len(w)-a-3 else 'R'
if __name__=='__main__':
    tab,rho,T,seed,mx=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
    b=winc.start(tab,14);r=random.Random(seed);t0=time.time();S=[];D={};bad=[]
    while time.time()-t0<T:
        w,a,wt='e',0,1.
        while 1:
            if len(w)>=7:
                m,v=blocks(b,w,a,rho)
                if v<=rho or len(w)>=mx:
                    if v>rho:bad.append((round(v,4),w[:a]+'|'+w[a:]))
                    break
            C=[x+w if side(w,a)=='L' else w+x for x in 'ewnsud'];s=side(w,a);C=[x for x in C if ok(x)];wt*=len(C);w=r.choice(C);a+=s=='L'
        S.append(wt);D[len(w)]=D.get(len(w),0)+1
    n=len(S);mu=sum(S)/n;sd=(sum((x-mu)**2 for x in S)/n/n)**.5
    print('rho',rho,'descents',n,'leaves about %.3g +- %.2g'%(mu,sd),'lengths',sorted(D.items()),'open at the end',len(bad),sorted(bad,reverse=True)[:4],'%.2fs each'%((time.time()-t0)/n),flush=True)
