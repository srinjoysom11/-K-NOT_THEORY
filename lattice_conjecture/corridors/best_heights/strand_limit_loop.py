"""Train / search for bad shapes / repeat. No shape is ever dropped: MX = largest value ever seen for a shape
(with any table), pool = the largest MX, and every round reports how many known shapes were really re-evaluated.
args: secs start-table prefix valuefile..."""
import subprocess,time,sys
T0=time.time();TT=float(sys.argv[1]);tab=sys.argv[2];pre=sys.argv[3];MX={}
def rd(f):
    for l in open(f):
        r,w=l.split()[:2]
        if float(r)>=0:yield w,float(r)
def add(D):
    for w,v in D.items():MX[w]=max(v,MX.get(w,0))
for f in sys.argv[4:]:add(dict(rd(f)))
add({w:1.02 for w in open('nk7').read().split()})
def ev(args):
    subprocess.run(['python3','gen.py',tab,*args],stdout=open(pre+'.gen','a'),stderr=subprocess.DEVNULL)
    return dict(rd('gen.'+'_'.join(args[1:]).replace('/','_')+'.out'))
def top(D):
    w=max(D,key=D.get);return '%d max %.4f %s above 1.0588: %d'%(len(D),D[w],w,sum(v>18/17 for v in D.values()))
# core: every shape whose limit is near the floor of a trained table; always in the pool
CORE=['e']+[w for f in ('gen.nk8.out','gen.lr.out') for w,v in rd(f) if v>1.022]
c=0
while time.time()-T0<TT:
    O=sorted(MX,key=MX.get,reverse=True);open(pre+'.pool','w').write('\n'.join(list(dict.fromkeys(CORE+[w for w in O if MX[w]>1.04][:320])))+'\n')
    n=pre+str(c);subprocess.run(['python3','sfit4.py',n,'0.5','3000',tab,pre+'.pool'],stdout=open(f'{pre}.fit{c}','w'),stderr=subprocess.DEVNULL);tab=f'sf.{n}.best'
    open(pre+'.all','w').write('\n'.join(O)+'\n');k=ev(['3600',pre+'.all'])
    print(n,'re-evaluated',len(k),'of',len(O),'|',top(k),'%.0fs'%(time.time()-T0),flush=True);add(k)
    open(pre+'.seed','w').write('\n'.join(sorted(k,key=k.get,reverse=True)[:60])+'\n')
    m=ev(['900','mut',pre+'.seed',str(300+c)]);r=ev(['300','rand','8','20',str(400+c)])
    print(n,'mutants',top(m),'| random',top(r),'%.0fs'%(time.time()-T0),flush=True);add(m);add(r);c+=1
