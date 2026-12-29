"""Refinement loop with longer views. Words on the worst cycles get, in turn: their own limits (stage 0),
limits over all extensions by one letter on both sides (stage 1), by two letters (stage 2).
args table N maxsecs rho1 rho2 ...   env NC, CAP. A rho is done only when the rule reports BOUNDED."""
import sys,subprocess,time,os,collections
tab,N,TT=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]);R=list(map(float,sys.argv[4:]));T0=time.time();seed=int(os.environ.get('SEED','0'))
F=[f'val{N}.txt',f'val{N}x1.txt',f'val{N}x2.txt'];from strand_shapes import norm
have=lambda f:{l.split()[0] for l in open(f) if l.endswith('\n')} if os.path.exists(f) else set()
while R and time.time()-T0<TT:
    seed+=1;fs=[f'val{k}.txt' for k in range(9,N)]+[f for f in F if os.path.exists(f)]
    r=subprocess.run(['./rule',str(N),'C',str(R[0]),os.environ.get('CAP','1.5'),os.environ.get('NC','200'),str(seed)]+fs,capture_output=True,text=True,env=dict(os.environ,CYC='1'))
    t='%.0fs'%(time.time()-T0)
    if r.returncode or 'states 0 ' in r.stderr:print('rule failed',r.returncode,r.stderr[-300:],flush=True);break
    if r.stdout.startswith('BOUNDED'):print('N%d'%N,r.stdout.strip(),t,flush=True);R.pop(0);continue
    C=collections.Counter(x for l in r.stderr.split('\n') if l.startswith('CYC') for x in set(l.split()[1:]));w=[x for x,_ in C.most_common()]
    H=[have(f) for f in F];S=[[x for x in w if x not in H[0]],[x for x in w if x in H[0] and x not in H[1]],[x for x in w if x in H[1] and x not in H[2]]]
    k=next((i for i in range(3) if S[i]),None)
    print('N%d rho %.4f unbounded, cycle words %d, stages %s, doing %s'%(N,R[0],len(w),[len(s) for s in S],k),t,flush=True)
    if k is None:print('stuck: all worst cycles have all three stages',flush=True);break
    # stage 0 and 1 can run in the same round
    for i in ([0,1] if k<2 else [2]):
        if not S[i]:continue
        open('todox','w').write('\n'.join(S[i][:(2400,300,30)[i]])+'\n') # most frequent first; keeps a round to a few minutes
        p=subprocess.run(['python3','strand_word_limits.py',tab,'todox',F[0]] if i==0 else ['python3','strand_word_limits_extended.py',tab,'todox',F[i],str(i)],capture_output=True,text=True)
        if p.returncode:print('failed',p.stderr[-400:],flush=True);sys.exit(1)
