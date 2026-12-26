
import sys,random,math,subprocess,time,os
import hcost as h
sd,secs,dep=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]);random.seed(sd)
M=subprocess.Popen(['./mut'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
SD=[l.strip() for l in open(sys.argv[4]) if l.strip()];t0=time.time();top=0;n=0
while time.time()-t0<secs:
    cur=random.choice(SD);r=h.cost(cur,.3);f=r[0] if r and r[0] else 0;best=(f,cur);t1=time.time();run=min(240,secs/4)
    while time.time()-t1<run and time.time()-t0<secs:
        M.stdin.write('%d %d %.2f %d %s\n'%(random.randrange(10**9),random.choice([3,10,40,200]),-random.uniform(.3,2),dep,cur));M.stdin.flush();y=M.stdout.readline().strip()
        if y=='bad' or not y or y==cur:continue
        r=h.cost(y,.3);n+=1
        if not r or not r[0]:continue
        T=.03*(1-(time.time()-t1)/run)+1e-3
        if r[0]>=f or random.random()<math.exp((r[0]-f)/T):f=r[0];cur=y
        if f>best[0]:best=(f,cur)
    c=h.cost(best[1],15);print('%.4f'%c[0],'(quick %.4f)'%best[0],'E',c[1],'tried',n,'|',best[1],flush=True)
