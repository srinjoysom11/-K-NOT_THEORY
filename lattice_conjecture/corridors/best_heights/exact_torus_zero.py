"""Torus: is there a packing with no positive charge anywhere and a middle edge with >= DEG jogs? args Na Nb Nc DEG secs [workers]. A solution has cost above 3L/4."""
import sys,itertools
from ortools.sat.python import cp_model
from exact_box import Box,hn
class Tor(Box):
    def __init__(s,N,K=3):s.N=N;Box.__init__(s,(0,0,0),tuple(n-1 for n in N),K)
    def mv(s,p,d):
        q=Box.mv(s,p,d);return tuple(q[k]%s.N[k] for k in range(3))
    def path(s,p,w):
        return Box.path(s,p,w)
def word(B,S):
    inc=lambda p,d:S.Value(B.e(p,d));seen=set();N=B.N;out='%d %d %d'%N
    for p in B.P:
        ds=[d for d in range(6) if inc(p,d)]
        if not ds or p in seen:continue
        q,d,w=p,ds[0],''
        while 1:
            seen.add(q);w+='ewnsud'[d];q=B.mv(q,d)
            if q==p:break
            d=[z for z in range(6) if inc(q,z) and z!=d^1][0]
        out+=' %d %s'%((p[0]*N[1]+p[1])*N[2]+p[2],w)
    return out
if __name__=='__main__':
    N=tuple(map(int,sys.argv[1:4]));DEG=int(sys.argv[4]);B=Tor(N);o=(0,0,0);B.m.Add(B.M(o,0)==1);js=[]
    for d in range(2,6):
        z=2*(3-(d>>1));js.append(sum(B.S(B.mv(o,d),0,y) for y in(z,z+1)))
    B.m.Add(sum(js)>=DEG)
    for p in B.P:
        for a in(0,2,4):
            c=B.charge(p,a);M_=[(k,v) for k,v,t in c if t=='M'];ST=[(k,v) for k,v,t in c if t!='M']
            B.m.Add(sum(k*v for k,v in M_)<=0);B.m.Add(sum(k*v for k,v in ST)<=0)
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=float(sys.argv[5]);S.parameters.num_workers=int(sys.argv[6]) if len(sys.argv)>6 else 1
    q=S.Solve(B.m);print('torus',N,'deg',DEG,S.StatusName(q),'%.0fs'%S.WallTime(),flush=True)
    if q in(cp_model.OPTIMAL,cp_model.FEASIBLE):print(word(B,S))
