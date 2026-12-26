import sys
D=dict(e=(1,0,0),w=(-1,0,0),n=(0,1,0),s=(0,-1,0),u=(0,0,1),d=(0,0,-1))
def dbl(N,S,k):
    M=[k[i]*N[i] for i in range(3)];seen=set();out=[]
    for s,w in S:
        p0=(s//(N[1]*N[2]),s//N[2]%N[1],s%N[2])
        for i in range(k[0]):
            for j in range(k[1]):
                for l in range(k[2]):
                    p=(p0[0]+i*N[0],p0[1]+j*N[1],p0[2]+l*N[2])
                    if p in seen:continue
                    q=p;W=''
                    while 1:
                        for c in w:seen.add(q);W+=c;q=tuple((a+b)%m for a,b,m in zip(q,D[c],M))
                        if q==p:break
                    out.append('%d %s'%((p[0]*M[1]+p[1])*M[2]+p[2],W))
    return ' '.join(map(str,M))+' '+' '.join(out)
