"""Random skew repeating cells (lattice (a,0,0),(s,b,0),(t,u,c)): packing with no positive charge and an M edge with >=3 jogs? args seed secs volmin volmax persolve"""
import sys,itertools,random,time
from ortools.sat.python import cp_model
from exact_box import Box,hn
from exact_units import joints,sjogs,mids
V=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
class Tw(Box):
    def __init__(s,L,K=3):s.L=L;Box.__init__(s,(0,0,0),(L[0]-1,L[1]-1,L[2]-1),K)
    def red(s,q):
        a,b,c,ss,t,u=s.L;x,y,z=q;k=z//c;z-=k*c;y-=k*u;x-=k*t;k=y//b;y-=k*b;x-=k*ss;return x%a,y,z
    def mv(s,p,d):return s.red(Box.mv(s,p,d))
def words(B,S):
    inc=lambda p,d:S.Value(B.e(p,d));seen=set();out=[]
    for p in B.P:
        ds=[d for d in range(6) if inc(p,d)]
        if not ds or p in seen:continue
        q,d,w=p,ds[0],[]
        while 1:
            seen.add(q);w.append(d);q=B.mv(q,d)
            if q==p:break
            d=[z for z in range(6) if inc(q,z) and z!=d^1][0]
        out.append((p,w))
    return out
def check(B,W):
    """independent count: 4*cost bound: pairs - slack"""
    M=set();J={};sl=0
    for p,w in W:
        sl+=3*len(w)-joints(w);P=[]
        for c in w:P.append(p);p=B.mv(p,c)
        n=len(w)
        for i in range(n):
            a=w[i];q=P[i] if not a&1 else P[(i+1)%n]
            if w[i-1]==w[(i+1)%n]:
                if w[i-1]==a:M.add((q,a>>1))
                else:J[q,a>>1]=w[i-1]>>1
    pr=0
    for (q,A),b in J.items():
        for d in(1,-1):
            r=list(q);r[3-A-b]+=d;pr+=(B.red(r),A) in M
    return pr,sl,sum(len(w) for _,w in W)
def short_ok(L):
    a,b,c,s,t,u=L
    for i,j,k in itertools.product(range(-6,7),repeat=3):
        if (i,j,k)!=(0,0,0) and abs(i*a+j*s+k*t)+abs(j*b+k*u)+abs(k*c)<5:return False
    return True
if __name__=='__main__':
    random.seed(int(sys.argv[1]));T=float(sys.argv[2]);v0,v1=int(sys.argv[3]),int(sys.argv[4]);per=float(sys.argv[5]);t0=time.time();cnt={}
    while time.time()-t0<T:
        a,b,c=(random.randint(1,12) for _ in range(3))
        if not v0<=a*b*c<=v1:continue
        L=(a,b,c,random.randrange(a),random.randrange(a),random.randrange(b))
        if not short_ok(L):continue
        B=Tw(L);o=(0,0,0);B.m.Add(B.M(o,0)==1);js=[]
        for d in range(2,6):
            z=2*(3-(d>>1));js.append(sum(B.S(B.mv(o,d),0,y) for y in(z,z+1)))
        B.m.Add(sum(js)>=3)
        for p in B.P:
            for A in(0,2,4):
                ch=B.charge(p,A);B.m.Add(sum(k*v for k,v,t in ch if t=='M')<=0);B.m.Add(sum(k*v for k,v,t in ch if t!='M')<=0)
        S=cp_model.CpSolver();S.parameters.max_time_in_seconds=per;S.parameters.num_workers=1
        q=S.StatusName(S.Solve(B.m));cnt[q]=cnt.get(q,0)+1
        if q in('OPTIMAL','FEASIBLE'):
            W=words(B,S);print('FOUND',L,'pairs,slack,E',check(B,W),' '.join('%d,%d,%d:%s'%(p+(''.join('ewnsud'[c] for c in w),)) for p,w in W),flush=True)
    print('seed',sys.argv[1],cnt,flush=True)
