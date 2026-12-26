import itertools,math,sys
from fractions import Fraction as F
import numpy as np
from cyc import V,ax,sg,ok
add=lambda a,b:tuple(x+y for x,y in zip(a,b)); sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
def ang(p):  # direction in units of 1/4 half turn (45deg), mod 8
    return round(math.degrees(math.atan2(p[1],p[0]))/45)%8
def proj(s,A): return (s[(A+1)%3],s[(A+2)%3]),s[A]
# ---- conflict table: view z, polygon steps between even points, pairs of disjoint steps whose projections meet
STEPS=[s for s in itertools.product((-1,0,1),repeat=3) if sum(map(abs,s))==2]; STR=[tuple(2*x for x in v) for v in V]
def segint2(p,q,r,s):
    def o(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def on(a,b,c):return o(a,b,c)==0 and min(a[0],b[0])<=c[0]<=max(a[0],b[0]) and min(a[1],b[1])<=c[1]<=max(a[1],b[1])
    d=[o(p,q,r),o(p,q,s),o(r,s,p),o(r,s,q)]
    if d[0]*d[1]<0 and d[2]*d[3]<0:return True
    return on(p,q,r) or on(p,q,s) or on(r,s,p) or on(r,s,q)
def conflicts(S1,S2):
    """returns max over class sign of P(bad) for all relative positions; steps horizontal part nonzero"""
    out={}
    for s in S1:
        if s[:2]==(0,0):continue
        P=((0,0,0),s)
        for r in itertools.product(range(-4,5),repeat=3):
            if sum(r)%2:continue
            for t in S2:
                if t[:2]==(0,0):continue
                Q=(r,add(r,t))
                if set(P)&set(Q):continue
                # odd centre of straight steps is occupied too
                pc=[(s[0]//2,s[1]//2,s[2]//2)] if max(map(abs,s))==2 else []
                qc=[add(r,(t[0]//2,t[1]//2,t[2]//2))] if max(map(abs,t))==2 else []
                if set(pc)&set(qc):continue
                if not segint2(P[0][:2],P[1][:2],Q[0][:2],Q[1][:2]):continue
                # who is above: evaluate heights on the common point(s)
                m1=F(s[2],2);m2=r[2]+F(t[2],2)
                # sample common point: solve on fine grid
                sgn=set()
                for i in range(0,13):
                    x=(F(s[0]*i,12),F(s[1]*i,12));z=F(s[2]*i,12)
                    if t[0]!=0: u=(x[0]-r[0])/t[0]
                    else:u=(x[1]-r[1])/t[1]
                    if 0<=u<=1 and r[0]+u*t[0]==x[0] and r[1]+u*t[1]==x[1]:
                        dz=r[2]+u*t[2]-z; sgn.add((dz>0)-(dz<0))
                if len(sgn-{0})!=1 or 0 in sgn: out.setdefault('weird',[]).append((s,r,t,sgn));continue
                g=sgn.pop(); 
                if g<0:continue
                dk=(m2-m1)/2   # window shift
                for st in(1,-1):
                    d=(st*(ang(t[:2])-ang(s[:2])))%4
                    # h_t-h_s = d/4 + n, in (dk-1,dk+1); bad if <0 ; tie (d=0,value 0) counted bad
                    bad=F(0)
                    # exact expectation over c: h_s uniform in window
                    N=16;cnt=0
                    for j in range(N):
                        hs=F(2*j+1,2*N); y=hs+F(d,4)-dk; ht=y-math.floor(y)+dk
                        if ht-hs<=0:cnt+=1; assert ht-hs>-1
                    bad=F(cnt,N)
                    if bad:out.setdefault('bad',[]).append((s,r,t,st,bad))
    return out
if __name__=='__main__':
    for nm,a,b in(('diag-diag',STEPS,STEPS),('diag-straight',STEPS,STR),('straight-diag',STR,STEPS),('straight-straight',STR,STR)):
        o=conflicts(a,b);print(nm,'weird',len(o.get('weird',[])),o.get('weird',[])[:3],'bad',len(o.get('bad',[])),o.get('bad',[])[:4])
