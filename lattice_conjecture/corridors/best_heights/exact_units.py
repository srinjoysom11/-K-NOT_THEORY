"""checks: joints = 1/4 sum over edges, views of max(|v+v'|,|t+t'|); slack = 3L - 4J ; crossings = jogs bab beside the middle of aaa"""
import subprocess,os,sys
from collections import Counter
import subprocess,os
from collections import Counter,defaultdict
env=dict(os.environ,RC='2')
def data(F):
    o=subprocess.run(['./strand_shares','data'],stdin=open(F),capture_output=True,text=True,env=env).stdout.split('\n');i=0
    while i<len(o):
        if not o[i].startswith('P'):i+=1;continue
        t=o[i].split(None,3);m,k=int(t[1]),int(t[2]);yield t[3],list(map(float,o[i+1].split())),[l.split() for l in o[i+2:i+2+k]];i+=2+k

V=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def cr(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def joints(w):
    n=len(w);t=0
    for A in range(3):
        h=[i for i in range(n) if w[i]>>1!=A];m=len(h)
        if not m:continue
        ver=[];ta=[]
        for k in range(m):    # cell between h[k] and h[k+1]
            i,j=h[k],h[(k+1)%m];g=(j-i-1)%n if m>1 else n-1
            ver.append(sum(V[w[(i+1+u)%n]][A] for u in range(g)));ta.append(cr(V[w[i]],V[w[j]])[A])
        t+=sum(max(abs(ver[k-1]+ver[k]),abs(ta[k-1]+ta[k])) for k in range(m))
    return t
def sjogs(w):n=len(w);return sum(w[i-1]==w[(i+1)%n] and w[i]!=w[i-1] for i in range(n))
def mids(w):n=len(w);return sum(w[i-1]==w[i]==w[(i+1)%n] for i in range(n))
def parse(l):
    t=l.split();N=tuple(map(int,t[:3]));S=[]
    for a,w in zip(t[3::2],t[4::2]):
        a=int(a);p=(a//(N[1]*N[2]),a//N[2]%N[1],a%N[2]);w=['ewnsud'.index(c) for c in w];P=[]
        for c in w:P.append(p);p=tuple((p[k]+V[c][k])%N[k] for k in range(3))
        S.append((P,w))
    return N,S
def crossings(N,S):
    M={};J={}
    for s,(P,w) in enumerate(S):
        n=len(w)
        for i in range(n):
            a=w[i];p=P[i] if not a&1 else P[(i+1)%n];k=(p,a>>1)
            if w[i-1]==a==w[(i+1)%n]:M[k]=(s,i)
            elif w[i-1]==w[(i+1)%n]:J[k]=(s,i,w[i-1]>>1)
    out=[]
    for (p,A),(s,i,B) in J.items():
        for d in(1,-1):
            C=3-A-B;q=list(p);q[C]=(q[C]+d)%N[C];x=M.get((tuple(q),A))
            if x:out.append((s,i,x[0],x[1]))
    return out
if __name__=='__main__':
    mis=0;cm=Counter();sl=Counter();n=0;ex={}
    for nm,x,c in data(sys.argv[1]):
        N,S=parse(nm);n+=1
        for i,(P,w) in enumerate(S):
            j=joints(w);mis+=abs(j-4*x[2*i+1])>1e-6;d=3*len(w)-j-sjogs(w)-mids(w)
            if d not in sl:ex[d]=nm.split()[4+2*i]
            sl[d]+=1
        D=len(c)-len(crossings(N,S));cm[D]+=1
        if D and ('c',D) not in ex:ex['c',D]=nm[:120]
    print(n,'packings; joint formula wrong on',mis,'strands; (4*crossing cost)-(jog/run pairs):',dict(cm));print('slack - jogs - middles:',sorted(sl.items()));print(ex)
