
import sys,time,subprocess,os,random
import payments as surv
surv.SHOW=1;pool=sys.argv[2:];t0=time.time();N='new2.txt';open(N,'a').close();surv.OUT='price2.bin';k=0;KK,RR=int(os.environ['KK']),int(os.environ['RR'])
while time.time()-t0<float(sys.argv[1]):
    k+=1;v=surv.main(KK,RR,1,pool+[N])
    if v is None:break
    L=[l for l in surv.load(pool+[N])];random.shuffle(L)
    # seeds: half random survivors, half known bad packings
    B=[l.strip() for l in open('seeds.txt')];random.shuffle(B);open('sd.txt','w').write('\n'.join(L[:60]+B[:40])+'\n')
    env=dict(os.environ,DEP='4',PRICE='price2.bin');P=[subprocess.Popen(['./adversary',str(1000*k+j),'55','18','sd.txt'],env=env,stdout=subprocess.PIPE,text=True) for j in range(4)]
    R=[l for p in P for l in p.communicate()[0].split('\n') if l.startswith('paid')]
    R.sort(key=lambda l:-float(l.split()[1]));bad=[l for l in R if float(l.split()[1])>v+1e-5]
    print('ROUND',k,'value %.5f'%v,'| adversary best',R[0][:150] if R else None,'| added',len(bad),'| %.0fs'%(time.time()-t0),flush=True)
    open(N,'a').write(''.join(l+'\n' for l in bad))
