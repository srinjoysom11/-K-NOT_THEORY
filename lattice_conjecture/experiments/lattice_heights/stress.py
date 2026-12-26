import random,sys,math
from W import *
from multiprocessing import Pool
V=dict(e=(1,0,0),w=(-1,0,0),n=(0,1,0),s=(0,-1,0),u=(0,0,1),d=(0,0,-1)); I={v:k for k,v in V.items()}; O=dict(zip('ewnsud','wesndu'))
def bfacf(w,steps,cap,rng,score=None):
    """length-changing walk preserving knot type, w list of letters"""
    p=[0,0,0]; 
    def verts(w):
        p=(0,0,0);o=[]
        for c in w: o.append(p); p=tuple(a+b for a,b in zip(p,V[c]))
        return o
    w=list(w); assert len(set(verts(w)))==len(w),'start'
    P=verts(w); S=set(P)
    for _ in range(steps):
        i=rng.randrange(len(w)); c=w[i]; d=rng.choice([x for x in 'ewnsud' if x!=c and x!=O[c]])
        n=len(w); a=P[i]; b=P[(i+1)%n]; dv=V[d]; a2=tuple(x+y for x,y in zip(a,dv)); b2=tuple(x+y for x,y in zip(b,dv))
        pr=w[i-1]; nx=w[(i+1)%n]
        A=(pr==O[d]); B=(nx==d)
        if A and B:
            if n<=4: continue
            # shrink: remove a,b
            new=[(w[j]) for j in range(n)]; 
            nw=[c if j==i else new[j] for j in range(n) if j!=(i-1)%n and j!=(i+1)%n]
            base=None
        elif A:
            if b2 in S: continue
            nw=w[:]; nw[i-1]=c; nw[i]=O[d]
        elif B:
            if a2 in S: continue
            nw=w[:]; nw[i]=d; nw[(i+1)%n]=c
        else:
            if n+2>cap or a2 in S or b2 in S or rng.random()>.55: continue
            nw=w[:i]+[d,c,O[d]]+w[i+1:]
        old=w;w=nw; P=verts(w); S=set(P)
        assert len(S)==len(w),(''.join(old),''.join(w),i,c,d,A,B)
    return ''.join(w)
def job(a):
    w,seed,steps,cap,name=a; rng=random.Random(seed); x=bfacf(w,steps,cap,rng); ws=[W(x,k) for k in range(3)]
    if None in ws: return None
    return sum(ws)-.75*len(x),min(ws)-len(x)/4,name,len(x),ws,x
if __name__=='__main__':
    import csv
    words={r['knot']:r['direction_word'] for r in csv.DictReader(open('../sc.csv'))}
    inv={r['knot']:int(r['arc_index']) for r in csv.DictReader(open('../inv.csv')) if r['arc_index']}
    jobs=[(w,0,0,999,k) for k,w in words.items()]
    start=dict(U='enws',**{k:words[k] for k in('3_1','4_1','5_1','8_19','9_1')})
    for k,w in start.items():
        for s in range(150): jobs.append((w,s,400+20*s,len(w)+2*(s%40),k+'~'))
    with Pool(4) as p: R=[r for r in p.map(job,jobs,8) if r]
    for nm in ['table','U~','3_1~','4_1~','5_1~','8_19~','9_1~']:
        q=[r for r in R if (r[2]==nm if nm!='table' else '~' not in r[2])]
        print(nm,len(q),'max sum-3L/4 =',max(q)[0],max(q)[2:],' max min-L/4 =',max(r[1] for r in q))
    print('contradictions',[r[2:5] for r in R if r[2].strip('~') in inv and min(r[4])<inv[r[2].strip('~')]-1e-9][:5])
    print('W=alpha on table',sum(min(r[4])<=inv[r[2]]+1e-9 for r in R if r[2] in inv),'of 249')
