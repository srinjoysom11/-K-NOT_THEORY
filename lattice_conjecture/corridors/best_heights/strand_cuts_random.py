import sys,time,random
from strand_limit_unseen import rnd
import strand_cuts as cuts
r=rnd(9,14,int(sys.argv[4]));t0=time.time();C={N:0 for N in range(9,16)};n=0;late=[]
while time.time()-t0<float(sys.argv[3]):
    w=next(r);n+=1
    for N in C:
        v=cuts.best(w,N)
        if v<=float(sys.argv[5]):C[N]+=1;break
    else:late.append((round(v,3),w))
print('shapes',n,'first closed at N',C,'later',late,flush=True)
