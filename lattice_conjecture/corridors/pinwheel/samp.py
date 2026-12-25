
import sys,os,time,random
from samp0 import solve
T=tuple(map(int,sys.argv[1].split(',')));t0=time.time();random.seed(int(sys.argv[3]));N=0
while time.time()-t0<float(sys.argv[2]):
    st=random.random()<.5 and all(t%2==0 for t in T);r,x=solve(T,0,20,st)
    if r:print(*T,*['%d %s'%((p[0]*T[1]+p[1])*T[2]+p[2],w) for p,w in x[4]],flush=True)
