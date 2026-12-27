"""Lower rho step by step; refine only the words on the worst cycles of the cut rule. args table target maxsecs startN endN"""
import sys,subprocess,time,os
tab,target,TT,N0,N1=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]);T0=time.time()
os.environ.setdefault('EXE','./strr');F=['val9.txt','val10.txt'];rho=float(os.environ.get('RHO0','1.15'));seed=0
def files(N):return F+[f'val{k}.txt' for k in range(11,N+1) if os.path.exists(f'val{k}.txt')]
N=N0
while time.time()-T0<TT:
    seed+=1;r=subprocess.run(['./cut_rule',str(N),'C',str(rho),'5',os.environ.get('NC','1500'),str(seed)]+files(N),capture_output=True,text=True)
    if r.stdout.startswith('BOUNDED'):
        print('N%d'%N,r.stdout.strip(),r.stderr.split('\n')[0],'%.0fs'%(time.time()-T0),flush=True)
        if rho<=target+1e-9:print('TARGET REACHED',flush=True);break
        rho=max(target,rho-.01);continue
    if r.returncode or 'cycle' not in r.stderr:print('rule failed',r.returncode,r.stderr[-300:],flush=True);break
    w=r.stdout.split();print('N%d rho %.4f'%(N,rho),r.stderr.strip().replace('\n',' | '),'%.0fs'%(time.time()-T0),flush=True)
    if not w:
        if N==N1:print('stuck: all worst cycles are refined',flush=True);break
        N+=1;continue
    open('todo','w').write('\n'.join(w)+'\n')
    p=subprocess.run(['python3','strand_word_limits.py',tab,'todo',f'val{N}.txt'],capture_output=True,text=True)
    if p.returncode:print('lev failed',p.stderr[-500:],flush=True);break
