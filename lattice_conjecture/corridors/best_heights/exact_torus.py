"""Exact: least total charge  sum(slack) - pairs  over all packings of a torus (runs<=3, no reversals). args Na Nb Nc secs [force]"""
import sys,itertools
from ortools.sat.python import cp_model
V=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def short(K,Lm=11):
    """minimal words inside a box with two widths <=1 whose ends are neighbours (a shorter way exists)"""
    out=set()
    def ok(w):
        if len(w)>K and len(set(w[-K-1:]))==1:return False
        for A in range(3):
            h=[c for c in w if c>>1!=A]
            if len(h)>1 and w[-1]>>1!=A and h[-1]==h[-2]^1:return False
        return True
    def rec(w):
        for d in range(6):
            y=w+(d,)
            if not ok(y):continue
            stop=False
            for i in range(len(y)-2):                # suffixes
                v=y[i:];p=[sum(V[c][k] for c in v) for k in range(3)]
                pos=[(0,0,0)]
                for c in v:pos.append(tuple(pos[-1][k]+V[c][k] for k in range(3)))
                wd=sum(max(q[k] for q in pos)-min(q[k] for q in pos)<=1 for k in range(3))
                if wd>=2 and sum(map(abs,p))<=1:
                    stop=True
                    if i==0:out.add(y)
                    break
            if stop:continue
            pos=[(0,0,0)]
            for c in y:pos.append(tuple(pos[-1][k]+V[c][k] for k in range(3)))
            if sum(max(q[k] for q in pos)-min(q[k] for q in pos)<=1 for k in range(3))>=2 and len(y)<Lm:rec(y)
    for d in range(6):rec((d,))
    return out
class Mod:
    def __init__(s,N,K=3):
        s.N=N;s.K=K;s.m=cp_model.CpModel();s.x={};s.c={};s.P=[p for p in itertools.product(*map(range,N))]
        for p in s.P:
            for a in range(3):s.x[p,a]=s.m.NewBoolVar('')
        for p in s.P:
            u=s.m.NewBoolVar('');s.m.Add(sum(s.e(p,d) for d in range(6))==2*u)
        s.legal()
    def mv(s,p,d):return tuple((p[k]+V[d][k])%s.N[k] for k in range(3))
    def e(s,p,d):return s.x[(p if not d&1 else s.mv(p,d)),d>>1]
    def path(s,p,w):
        o=[]
        for d in w:o.append(s.e(p,d));p=s.mv(p,d)
        return o
    def legal(s):
        W=set()
        for d in range(6):W.add((d,)*(s.K+1))
        # reversal: d, k times +-A, -d   (k>=1)
        for d in range(6):
            for z in range(6):
                if z>>1!=d>>1:
                    for k in range(1,s.K+1):W.add((d,)+(z,)*k+(d^1,))
        W|=short(s.K)
        for w in W:
            for p in s.P:s.m.AddBoolOr([y.Not() for y in {id(v):v for v in s.path(p,w)}.values()])
    def AND(s,l):
        k=tuple(sorted({v.Index() for v in l}))
        if k in s.c:return s.c[k]
        y=s.m.NewBoolVar('');L=list({v.Index():v for v in l}.values())
        s.m.AddBoolOr([v.Not() for v in L]+[y])
        for v in L:s.m.AddImplication(y,v)
        s.c[k]=y;return y
    def terms(s,p0=None):
        """list of (coef,var,kind,anchor)"""
        o=[]
        for p in s.P:
            for a in range(0,6,2):
                q=s.mv(p,a);mid=s.AND([s.e(s.mv(p,a^1),a),s.e(p,a),s.e(q,a)]);o.append((1,mid,'M',(p,a)))
                for b in range(6):
                    if b>>1==a>>1:continue
                    # S: step b into p, a, step b out of q
                    S=s.AND([s.e(p,b^1),s.e(p,a),s.e(q,b)]);o.append((1,S,'S',(p,a)))
                    C=3-(a>>1)-(b>>1)
                    for d in(2*C,2*C+1):
                        r=s.mv(p,d);o.append((-1,s.AND([s.e(p,b^1),s.e(p,a),s.e(q,b),s.e(s.mv(r,a^1),a),s.e(r,a),s.e(s.mv(r,a),a)]),'P',(p,a)))
                    for n in range(6):
                        if n>>1 not in(a>>1,b>>1):o.append((1,s.AND([s.e(p,b),s.e(p,a),s.e(q,n)]),'T',(p,a)))
        # X: x p a x^ , each undirected window twice -> take x<x^1 start only
            for x in range(6):
                for u in range(6):
                    for a in range(6):
                        if len({x>>1,u>>1,a>>1})==3 and (u,a)<(a^1,u^1):o.append((-2,s.AND(s.path(p,(x,u,a,x^1))),'X',p))
        return o
    def read(s,sv):
        E={k for k,v in s.x.items() if sv.Value(v)};seen=set();out='%d %d %d'%s.N
        inc=lambda p,d:((p if not d&1 else s.mv(p,d)),d>>1) in E
        for p in s.P:
            ds=[d for d in range(6) if inc(p,d)]
            if not ds or p in seen:continue
            q,d,w=p,ds[0],''
            while 1:
                seen.add(q);w+='ewnsud'[d];q=s.mv(q,d)
                if q==p:break
                d=[z for z in range(6) if inc(q,z) and z!=d^1][0]
            out+=' %d %s'%((p[0]*s.N[1]+p[1])*s.N[2]+p[2],w)
        return out
if __name__=='__main__':
    N=tuple(map(int,sys.argv[1:4]));M=Mod(N);T=M.terms();M.m.Minimize(sum(c*v for c,v,_,_ in T))
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=float(sys.argv[4]);S.parameters.num_workers=int(sys.argv[5]) if len(sys.argv)>5 else 1
    r=S.Solve(M.m);print(N,S.StatusName(r),'least charge',S.ObjectiveValue(),'bound',S.BestObjectiveBound(),'%.0fs'%S.WallTime(),M.read(S)[:150],flush=True)
