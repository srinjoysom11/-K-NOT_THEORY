from hunt import *
import subprocess,os,random
env=dict(os.environ,STACK='1',STRICT='1',LAM='1')
t0=time.time();best=[]
for T in [tuple(map(int,x.split(','))) for x in sys.argv[2:]]:
    for st in(True,False):
        r,x=solve(T,0,float(sys.argv[1]),st)
        
        if not r:print(T,st,'none' if r is False else 'time out','after',x,'rounds, patterns',len(LEM),flush=True);continue
        a=[str(t) for t in T]
        for p,w in x[4]:a+=[str(p[0]*T[1]*T[2]+p[1]*T[2]+p[2]),w]
        o=subprocess.run(['./rule1']+a,env=env,capture_output=True,text=True).stdout.strip()
        print(T,st,'rounds',x[5],'patterns',len(LEM),o,' '.join(a[3:]),flush=True)
    if time.time()-t0>5000:break
