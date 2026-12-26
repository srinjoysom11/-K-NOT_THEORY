import random,sys,itertools
from W import W
from axis import EU,runs
from multiprocessing import Pool
def ham(A,B,C,rng,flips):
    """random Hamiltonian cycle of 2A x 2B x 2C box: spanning-tree doubling then plaquette double flips"""
    adj={p:set() for p in itertools.product(range(2*A),range(2*B),range(2*C))}
    def link(p,q): adj[p].add(q);adj[q].add(p)
    def cut(p,q): adj[p].discard(q);adj[q].discard(p)
    # each 2x2x2 block: a fixed Hamiltonian cube cycle, random orientation; merge blocks by plaquette switches
    G=[(0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,1,1),(1,1,1),(1,0,1),(0,0,1)]
    for b in itertools.product(range(A),range(B),range(C)):
        pm=[0,1,2];rng.shuffle(pm);fl=[rng.randrange(2) for _ in 'abc']
        c=[tuple(2*b[i]+(g[pm[i]]^fl[i]) for i in range(3)) for g in G]
        for i in range(8): link(c[i-1],c[i])
    U=[(1,0,0),(0,1,0),(0,0,1)]; add=lambda p,u:tuple(x+y for x,y in zip(p,u))
    def comp(p):
        o=[p];pr=None;q=p
        while True:
            n=[x for x in adj[q] if x!=pr]; nx=n[0]; pr,q=q,nx
            if q==p: return o
            o.append(q)
    N=len(adj); pts=list(adj); done=0; sizes=1
    label={}
    def relabel():
        label.clear();k=0
        for p in pts:
            if p not in label:
                for q in comp(p): label[q]=k
                k+=1
        return k
    k=relabel(); it=0
    while done<flips or k>1:
        it+=1
        if it>400000: return None
        p=rng.choice(pts);u,v=rng.sample(U,2);a=p;b=add(p,u);c=add(b,v);d=add(p,v)
        if c not in adj: continue
        if b in adj[a] and d in adj[c] and d not in adj[a] and c not in adj[b]:
            same=label[a]==label[c]
            cut(a,b);cut(c,d);link(a,d);link(b,c); k2=relabel()
            if k2>max(k,2): cut(a,d);cut(b,c);link(a,b);link(c,d);relabel()
            else: k=k2; done+=1
    P=comp(pts[0]); assert len(P)==N; w=''
    M={(1,0,0):'e',(-1,0,0):'w',(0,1,0):'n',(0,-1,0):'s',(0,0,1):'u',(0,0,-1):'d'}
    for i in range(N): w+=M[tuple(y-x for x,y in zip(P[i],P[(i+1)%N]))]
    return w
def job(a):
    A,B,C,s,f=a; w=ham(A,B,C,random.Random(s),f)
    if not w: return None
    ws=[W(w,k) for k in range(3)]; L=len(w); 
    return (A,B,C),L,sum(ws)/L,sum(ws)-.75*L,min(ws)/L,sum(EU(w,k)[2] for k in range(3))/L,w
if __name__=='__main__':
    J=[(A,B,C,s,f) for (A,B,C) in((1,1,1),(1,1,2),(1,2,2),(2,2,2),(2,2,3)) for s in range(12) for f in(0,60)]
    from collections import defaultdict; R=defaultdict(list)
    with Pool(4) as p:
        for r in p.imap_unordered(job,J):
            if r:R[r[0]].append(r)
    for k in sorted(R): q=R[k]; m=max(q,key=lambda r:r[3]); print(k,m[1],'n',len(q),'max ratio %.3f'%max(r[2] for r in q),'max excess',m[3],'max minW/L %.3f'%max(r[4] for r in q),'corner dens %.2f'%m[5])
