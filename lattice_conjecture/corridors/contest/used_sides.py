import sys,subprocess,surv2 as s
from collections import Counter
def can(w):
    b=None
    for x in(w,[c^1 for c in w[::-1]]):
        mp={};k=[]
        for c in x:
            if c>>1 not in mp:mp[c>>1]=(len(mp),c&1)
            a,o=mp[c>>1];k.append('ewnsud'[2*a+((c&1)^o)])
        k=''.join(k);b=k if b is None or k<b else b
    return b
for name,fs in(('normal form (4 moves)',"a471 a472 a473 b81 b82 b83 b84 new2.txt".split()),('violators',None)):
    P=list(s.load(fs)) if fs else [l.strip() for l in open('all')]
    O=subprocess.run(['./sidesu'],input='\n'.join(P)+'\n',capture_output=True,text=True).stdout.split('\n');H=Counter();W=Counter();n3=[]
    for l in O:
        if not l:continue
        a,b=l.split('|');k=[z.split(':') for z in b.split()]
        for u,w in k:
            H[int(u)]+=1
            if int(u)>2:W[u+' '+can(['ewnsud'.index(c) for c in w])]+=1
        h=sum(int(u)>2 for u,w in k)
        if h:n3.append((h,a.strip()))
    print(name,len(P),'packings; straight joints by used sides',dict(sorted(H.items())),'| packings with >2:',len(n3));print('   words',W.most_common(12))
    if fs:
        for z in sorted(n3,reverse=True)[:12]:print('   ',z)
