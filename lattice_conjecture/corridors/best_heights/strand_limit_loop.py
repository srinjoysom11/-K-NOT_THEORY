import subprocess,time,sys,glob,shutil
T0=time.time();TT=float(sys.argv[1]);tab='sf.k7.b1';V={}
def rd(f):
    for l in open(f):
        r,w=l.split();yield w,float(r)
for f in ('gen.nk8only.out','gen.rand_9_16_1.out'):V.update(rd(f))
short=open('nk7').read().split();V.update({w:1.02 for w in short if len(w)>=1})
c=0
def ev(args):
    subprocess.run(['python3','strand_limit_unseen.py',tab,*args],stdout=open('loop.gen','a'),stderr=subprocess.DEVNULL)
    return dict(rd('gen.'+'_'.join(args[1:]).replace('/','_')+'.out'))
while time.time()-T0<TT:
    P=sorted(V,key=V.get,reverse=True)[:90];open('lp.pool','w').write('\n'.join(P)+'\n')
    n=f'L{c}';subprocess.run(['python3','strand_limit_train.py',n,'0.5','1300',tab,'lp.pool'],stdout=open(f'loop.{n}','w'),stderr=subprocess.DEVNULL);tab=f'sf.{n}.best'
    open('lp.all','w').write('\n'.join(V)+'\n');V=ev(['900','lp.all'])
    open('lp.seed','w').write('\n'.join(sorted(V,key=V.get,reverse=True)[:60])+'\n')
    m=ev(['600','mut','lp.seed',str(100+c)]);r=ev(['300','rand','8','20',str(200+c)])
    print(n,'known shapes',len(V),'max %.4f %s'%max((v,w) for w,v in V.items()),'| mutants',len(m),'max %.4f %s'%max((v,w) for w,v in m.items()),'above 1.0588:',sum(v>18/17 for v in m.values()),'| random',len(r),'max %.4f %s'%max((v,w) for w,v in r.items()),'%.0fs'%(time.time()-T0),flush=True)
    V.update(m);V.update(r);c+=1
