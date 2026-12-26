"""Open box. Charges: M (middle edge) 1-deg/2, S (jog) 1-deg/2, T 1-#X>=0. How much spare charge is forced near a middle edge with many jogs?"""
import sys,itertools
from ortools.sat.python import cp_model
from exact_torus import short,V
hn=lambda l:any(v is None for v in l)
class Box:
    def __init__(s,lo,hi,K=3):
        s.lo,s.hi=lo,hi;s.m=cp_model.CpModel();s.x={};s.c={};s.K=K
        s.P=list(itertools.product(*(range(a,b+1) for a,b in zip(lo,hi))));I=set(s.P)
        for p in s.P:
            for a in range(3):
                if s.mv(p,2*a) in I:s.x[p,a]=s.m.NewBoolVar('')
        for p in s.P:
            E=[s.e(p,d) for d in range(6)]
            if hn(E):s.m.Add(sum(y for y in E if y is not None)<=2)
            else:u=s.m.NewBoolVar('');s.m.Add(sum(E)==2*u)
        W=set(short(K))
        for d in range(6):
            W.add((d,)*(K+1))
            for z in range(6):
                if z>>1!=d>>1:
                    for k in range(1,K+1):W.add((d,)+(z,)*k+(d^1,))
        seen=set()
        for w in W:
            for p in s.P:
                L=s.path(p,w)
                if hn(L):continue
                k=tuple(sorted(y.Index() for y in L))
                if k not in seen:seen.add(k);s.m.AddBoolOr([y.Not() for y in L])
    def mv(s,p,d):return tuple(p[k]+V[d][k] for k in range(3))
    def e(s,p,d):return s.x.get((p if not d&1 else s.mv(p,d),d>>1))
    def path(s,p,w):
        o=[]
        for d in w:o.append(s.e(p,d));p=s.mv(p,d)
        return o
    def AND(s,l):
        if hn(l):return None
        k=tuple(sorted({v.Index() for v in l}))
        if k in s.c:return s.c[k]
        y=s.m.NewBoolVar('');s.m.AddBoolOr([v.Not() for v in l]+[y])
        for v in l:s.m.AddImplication(y,v)
        s.c[k]=y;return y
    def M(s,p,a):return s.AND([s.e(s.mv(p,a^1),a),s.e(p,a),s.e(s.mv(p,a),a)])
    def S(s,p,a,b):return s.AND([s.e(p,b^1),s.e(p,a),s.e(s.mv(p,a),b)])
    def charge(s,p,a):
        """2*charge of the edge from p in direction a (even letter) as list of (coef,var); None if the box is too small. also kinds"""
        q=s.mv(p,a);o=[];m=s.M(p,a)
        if m is None:return None
        o.append((2,m,'M'))
        for d in range(6):
            if d>>1==a>>1:continue
            r=s.mv(p,d);b=[z for z in range(6) if z>>1==3-(a>>1)-(d>>1)]
            for z in b:
                j=s.S(r,a,z);mm=s.M(r,a);sj=s.S(p,a,z)
                if j is None or mm is None or sj is None:return None
                o.append((-1,s.AND([m,j]),'M'));o.append((-1,s.AND([sj,mm]),'S'))
        for b in range(6):
            if b>>1==a>>1:continue
            o.append((2,s.S(p,a,b),'S'))
            for n in range(6):
                if n>>1 in(a>>1,b>>1):continue
                o.append((2,s.AND([s.e(p,b),s.e(p,a),s.e(q,n)]),'T'))
                # X windows containing this T: (x=b^1 , a , n , b)  and from the other end (n^1.. ) : strand ..b^1 into p, a, n out of q
                y=s.path(p,(a,n,b));o.append((-2,s.AND([s.e(p,b)]+y) if not hn(y) else None,'T'))
                y=s.path(q,(a^1,b,n));o.append((-2,s.AND([s.e(q,n)]+y) if not hn(y) else None,'T'))
        return None if any(v is None for _,v,_ in o) else o
    def show(s,sv):
        inc=lambda p,d:(lambda y:y is not None and sv.Value(y))(s.e(p,d))
        seen=set();out=[]
        ends=[p for p in s.P if sum(inc(p,d) for d in range(6))==1]
        for p in ends:
            if p in seen:continue
            w='';q=p;last=None
            while 1:
                seen.add(q);ds=[d for d in range(6) if inc(q,d) and d!=last]
                if not ds:break
                d=ds[0];w+='ewnsud'[d];q=s.mv(q,d);last=d^1
            out.append((p,w))
        return out
if __name__=='__main__':
    # middle edge at origin along x, with DEG jogs ; least spare charge (everything except debts) within distance r
    DEG,r=int(sys.argv[1]),int(sys.argv[2]);R=r+2
    B=Box((-R,-R,-R),(R+1,R,R));o=(0,0,0);B.m.Add(B.M(o,0)==1);js=[]
    for d in range(2,6):
        z=2*(3-(d>>1));js.append(sum(B.S(B.mv(o,d),0,y) for y in(z,z+1)))
    B.m.Add(sum(js)>=DEG);ob=[];n=0;ZERO=len(sys.argv)>4
    for p in B.P:
        for a in(0,2,4):
            mid=[p[k]+V[a][k]/2-(.5 if k==0 else 0) for k in range(3)]
            if max(map(abs,mid))>r:continue
            c=B.charge(p,a)
            if c is None:continue
            n+=1
            M_=[(k,v) for k,v,t in c if t=='M'];ST=[(k,v) for k,v,t in c if t!='M']
            if ZERO:
                B.m.Add(sum(k*v for k,v in M_)<=0);B.m.Add(sum(k*v for k,v in ST if 1)<=0);continue
            f=B.m.NewIntVar(0,2,'');B.m.Add(f>=sum(k*v for k,v in M_));ob.append(f)   # only positive part of M
            ob+=[k*v for k,v in ST]
    if not ZERO:B.m.Minimize(sum(ob))
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=float(sys.argv[3]);S.parameters.num_workers=2
    q=S.Solve(B.m);print('deg',DEG,'radius',r,'edges counted',n,S.StatusName(q),'2*spare',S.ObjectiveValue(),'bound',S.BestObjectiveBound(),'%.0fs'%S.WallTime())
    for l in B.show(S):print('  ',l)
