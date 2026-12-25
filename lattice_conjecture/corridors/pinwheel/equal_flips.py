import subprocess,os
env=dict(os.environ,STACK='1',STRICT='1',LAM='1');V={'e':(1,0,0),'w':(-1,0,0),'n':(0,1,0),'s':(0,-1,0),'u':(0,0,1),'d':(0,0,-1)}
def cost(T,L):
    a=['./rule1',*map(str,T)]
    for s,w in L:a+=[str((s[0]*T[1]+s[1])*T[2]+s[2]),w]
    o=subprocess.run(a,env=env,capture_output=True,text=True).stdout;return float(o.split('hybrid ')[1].split()[0]),float(o.split('rule ')[1].split()[0])
def run(name,T,L,depth=6,cap=1500):
    ad=lambda p,c:tuple((a+b)%t for a,b,t in zip(p,V[c],T))
    L=tuple((((s//(T[1]*T[2])),s//T[2]%T[1],s%T[2]),w) for s,w in L)
    def key(L):
        E=set()
        for p,w in L:
            for c in w:q=ad(p,c);E.add(frozenset((p,q)));p=q
        return frozenset(E)
    E=sum(len(w) for _,w in L);seen={key(L)};fr=[L];c0=cost(T,L);best=c0;n=1;lv=[]
    for d in range(depth):
        nx=[]
        for S in fr:
            occ=set()
            for p,w in S:
                for c in w:occ.add(p);p=ad(p,c)
            for k,(p,w) in enumerate(S):
                # rotate so that every corner is inside
                for i in range(len(w)):
                    a,b=w[i-1],w[i]
                    if 'ewnsud'.index(a)//2=='ewnsud'.index(b)//2:continue
                    q=p
                    for c in w[:i-1] if i else w[:-1]:q=ad(q,c)      # vertex before the corner
                    x=ad(q,b)
                    if x in occ:continue
                    r=w[i-1:]+w[:i-1] if i else w[-1:]+w[:-1]
                    N=S[:k]+((q,b+a+r[2:]),)+S[k+1:];h=key(N)
                    if h in seen:continue
                    seen.add(h);nx.append(N)
                    if n<cap:n+=1;best=tuple(map(min,zip(best,cost(T,N))))
        lv.append(len(nx));fr=nx
        if not nx or n>=cap:break
    print(name,'E',E,'allowed',E/4,'X (best choice, rule) at start',c0,'after equal-length flips',best,'packings per level',lv,flush=True)
run('A',(4,4,4),[(0,'eennwwwddeeesswwwdde'),(1,'esswss'),(3,'ennwnn'),(4,'euuwuu'),(12,'eddwdd')])
run('B',(4,4,8),[(0,'eeddwwwnneeeddwwwsseeeddwwwnneeeddwwwsse'),(1,'esdwdnendwdnendwdnendwds'),(5,'endwdnendwdsesdwdnendwdn')])
run('C',(4,4,8),[(0,'eeunnuwwwnneeeuuwwwnneeeuuwwwsseeeunnuwwwsse'),(1,'esuwusesuwusesuwunenuwus'),(3,'esuwusesuwunenuwusesuwus')])
