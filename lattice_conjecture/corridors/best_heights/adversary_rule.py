# adversary against a fixed shared rule: rulefile seed secs out r seeds
import sys,random,math,time,subprocess,pickle,numpy as np
rf,sd,secs,out,r,sf=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),sys.argv[4],int(sys.argv[5]),sys.argv[6]
sys.argv=['x'];import shared_rule;from shared_rule import Pk,var,lin
R=pickle.load(open(rf,'rb'));x=np.zeros(200000);nx=0
def cost(l,mv,s=1):
    global nx
    try:p=Pk(l,r)
    except Exception:return None
    ks=list(var)
    for k in ks[nx:]:x[var[k]]=round(R.get(k,0))
    nx=len(ks)
    o=p.orders(x,mv,s)
    if not o:return None
    e=lambda c,f:c+sum(a*x[k] for k,a in lin(f));return sum(p.vert.values())+sum(.5*w*abs(e(c,f)) for w,c,f in o[0])+sum(w*max(0,e(c,f)) for w,c,f in o[1])
M=subprocess.Popen(['./mut_not_short'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True);random.seed(sd)
SD=[l.strip() for l in open(sf) if l.strip()];SD=[l for l in SD if len(l)<170 and max(map(int,l.split()[:3]))<=4];t0=time.time();n=0;F=open(out,'w')
while time.time()-t0<secs:
    cur=random.choice(SD);f=cost(cur,4000) or 0;best=(f,cur);t1=time.time();run=60
    while (u:=(time.time()-t1)/run)<1:
        M.stdin.write('%d %d %.2f 0 %s\n'%(random.randrange(10**9),random.choice([3,10,40,200]),-random.uniform(.3,2),cur));M.stdin.flush();y=M.stdout.readline().strip();w=y.split()[4::2]
        if not w or y==cur or any(all(v.count(p)==v.count(q) for p,q in('ew','ns','ud')) for v in w):continue
        c=cost(y,1500);n+=1
        if c is None:continue
        if c>best[0]-.03:c=cost(y,8000)
        if c>=f or random.random()<math.exp((c-f)/(.04*(1-u)+1e-3)):f=c;cur=y
        if f>best[0]:best=(f,cur)
    c=min(cost(best[1],60000,s) for s in(1,2));F.write('%.4f n %d | %s\n'%(c,n,best[1]));F.flush()
