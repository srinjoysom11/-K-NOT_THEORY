import itertools,sys,re
def words(N,K=3):
    o=set()
    for w in itertools.product('en',repeat=N):
        s=''.join(w)
        if len(set(s))==2 and max(len(m) for m in re.findall('e+|n+',s*3)[1:-1])<=K:o.add(min(s[i:]+s[:i] for i in range(N)))
    return sorted(o)
def layer(N,w,z,Nz,flip,sh):
    a=w.count('e');out=[];seen=set()
    for k in range(N):
        if k in seen:continue
        s='';j=k
        while j not in seen:seen.add(j);s+=w;j=(j+a)%N
        x,y=k,(-k)%N
        if flip:y=(-y)%N;s=s.replace('n','s')
        x=(x+sh[0])%N;y=(y+sh[1])%N;out.append('%d %s'%((x*N+y)*Nz+z,s))
    return out
for N in map(int,sys.argv[1:]):
    W=words(N)
    for u in W:
        for v in W:
            for fl in(0,1):
                for sh in range(N):print(N,N,2,' '.join(layer(N,u,0,2,0,(0,0))+layer(N,v,1,2,fl,(sh,0))))
