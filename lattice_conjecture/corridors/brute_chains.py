"""Brute force over all pairs of strands up to 10 cells, all steps up and down, without the theory of chains.
A pair is kept if every cell has the wrong order for the same height offset c (n = quarter of c). Prints the least payment (30 is needed).
Written by the Lean formalization agent; it found that check_cells.py had left out steps up."""
import check_cells as C
L='ewnsud'; H='enws'
def ang(a,b): return (2*a+{0:0,1:1,3:-1}[(b-a)%4])%8
V={1:'u',-1:'d',0:''}
def word(hs,ds):
    w=H[hs[0]]
    for d,h in zip(ds,hs[1:]): w+=V[d]+H[h]
    return tuple(L.index(c) for c in w)
def run(maxN):
    out=[]
    for n in range(4):
        def isbad(j_ks,ds,h0s,h1s,j_kt,dt,h0t,h1t):
            Ms=2*j_ks+ds; Mt=2*j_kt+dt
            return Ms+n+((ang(h0s,h1s)-Ms-n)%4) >= Mt+n+((ang(h0t,h1t)-Mt-n)%4)
        def rec(s,t,ds,dt,ks,kt):
            j=len(ds)
            if j>=maxN: return
            for a in (-1,0,1):
                for b in (-1,0,1):
                    ks2,kt2=ks+a,kt+b
                    if not max(ks,ks2)<min(kt,kt2): continue
                    if (2*kt+b)-(2*ks+a)>=4: continue
                    hs,ht=s[-1],t[-1]
                    for x in range(4):
                        for y in range(4):
                            if (x-hs)%4==2 or (y-ht)%4==2: continue
                            if not isbad(ks,a,hs,x,kt,b,ht,y): continue
                            S,T,DS,DT=s+[x],t+[y],ds+[a],dt+[b]
                            ws,wt=word(S,DS),word(T,DT)
                            if not (C.ok(ws) and C.ok(wt)): continue
                            if x==y: rec(S,T,DS,DT,ks2,kt2)
                            elif a==0 and b==0 and kt-ks==1: out.append((ws,wt,DS,DT,n))
        # cell 0: diverging incoming, common outgoing e
        for i in range(4):
            for k in range(4):
                if i==k or i==2 or k==2: continue
                if isbad(0,0,i,0,1,0,k,0): rec([i,0],[k,0],[0],[0],0,1)
    return out
for N in range(2,11):
    out=run(N)
    m=99999; arg=None; cnt=0; upd=0
    for ws,wt,ds,dt,n in out:
        a,b=C.least(ws,True),C.least(wt,False)
        if a is None or b is None: continue
        cnt+=1
        ups = any(x==1 for x in dt) 
        if ups: upd+=1
        if a+b<m: m=a+b; arg=(ws,wt)
    fmt=lambda w:''.join(L[c] for c in w)
    print(N,cnt,'with t going up:',upd,'min payment',m,arg and (fmt(arg[0]),fmt(arg[1])),flush=True)
