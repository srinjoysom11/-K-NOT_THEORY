# adversary on the native kernel: seed secs dep seedfile. Anneals a packing to maximise cost/(3L/4) with heights within 1/2 of the window.
import sys,random,math,subprocess,time
sd,secs,dep=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]);random.seed(sd)
P=lambda a:subprocess.Popen(a,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
M=P(['./mut_not_short']);MODE=sys.argv[5]
H={k:P(['./heights_kernel','0.5','8',str(k),'1',MODE]) for k in(3000,30000,400000)}
def ask(p,s):p.stdin.write(s+'\n');p.stdin.flush();return p.stdout.readline().strip()
def cost(k,l):
    t=ask(H[k],l).split();return None if t[0]=='none' else float(t[0])
SD=[l.strip() for l in open(sys.argv[4]) if l.strip()];t0=time.time();n=0
while time.time()-t0<secs:
    cur=random.choice(SD);f=cost(30000,cur) or 0;best=(f,cur);t1=time.time();run=90
    while (u:=(time.time()-t1)/run)<1:
        y=ask(M,'%d %d %.2f %d %s'%(random.randrange(10**9),random.choice([3,10,40,200]),-random.uniform(.3,2),dep,cur))
        if y=='bad' or not y or y==cur or any(all(x.count(p)==x.count(q) for p,q in('ew','ns','ud')) for x in y.split()[4::2]):continue
        r=cost(3000,y);n+=1
        if r is None:continue
        T=.04*(1-u)+1e-3
        if r>best[0]-.02:r=cost(30000,y)
        if r>=f or random.random()<math.exp((r-f)/T):f=r;cur=y
        if f>best[0]:best=(f,cur)
    c=cost(400000,best[1]);print('%.4f'%c,'quick %.4f'%best[0],'n',n,'|',best[1],flush=True)
