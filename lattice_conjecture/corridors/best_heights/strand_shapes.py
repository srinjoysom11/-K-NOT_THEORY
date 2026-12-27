import sys,itertools
V={'e':(1,0,0),'w':(-1,0,0),'n':(0,1,0),'s':(0,-1,0),'u':(0,0,1),'d':(0,0,-1)};L='ewnsud'
def norm(w):
    m={};o='';k=0
    for c in w:
        i=L.index(c)
        if i not in m:m[i]=2*k;m[i^1]=2*k+1;k+=1
        o+=L[m[i]]
    return o
def ok(w):
    for i in range(1,len(w)):
        mid=None
        for j in range(i-1,-1,-1):
            a,b=L.index(w[j]),L.index(w[i])
            if a==b^1:return 0
            if a==b:break
            if mid is None:mid=a//2
            elif mid!=a//2:break
    for i in range(len(w)):
        p=[0]*3;lo=[0]*3;hi=[0]*3
        for k in range(1,12):
            if i+k>len(w):break
            v=V[w[i+k-1]]
            for q in range(3):p[q]+=v[q];lo[q]=min(lo[q],p[q]);hi[q]=max(hi[q],p[q])
            if sum(hi[q]-lo[q]<=1 for q in range(3))<2:break
            if k>=3 and sum(map(abs,p))==1:return 0
    return 1
def canon(w):
    c=[]
    for v in (w,''.join(L[L.index(c)^1] for c in reversed(w))):
        for i in range(len(w)):c.append(norm(v[i:]+v[:i]))
    return min(c)
if __name__=='__main__':
    S=set();cur=['']
    for n in range(1,int(sys.argv[1])+1):
        cur=[w+c for w in cur for c in L if norm(w+c)==w+c and ok(w+c)]
        for w in cur:
            d=[sum(V[c][q] for c in w) for q in range(3)]
            if not any(d):continue
            if any(n%k==0 and w==w[:k]*(n//k) for k in range(1,n)):continue
            W=w*(24//n+2)
            if not ok(W):continue
            p=(0,0,0);P={p};g=1
            for c in W:
                p=tuple(a+b for a,b in zip(p,V[c]))
                if p in P:g=0;break
                P.add(p)
            if g:S.add(canon(w))
    print('\n'.join(sorted(S,key=lambda s:(len(s),s))))
