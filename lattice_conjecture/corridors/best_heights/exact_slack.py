from exact_units import *
import re,sys
def types(w):
    n=len(w)
    if len(set(w))==1:return None
    s=next(i for i in range(n) if w[i]!=w[i-1]);w=w[s:]+w[:s];R=[]
    for c in w:
        if R and R[-1][0]==c:R[-1][1]+=1
        else:R.append([c,1])
    m=len(R);long_=sum(k-2 for _,k in R if k>1);S=T=X=0
    for i in range(m):
        p,(a,k),q=R[i-1][0],R[i],R[(i+1)%m]
        if k==1:
            if p==q[0]:S+=1
            else:T+=1
            if q[1]==1 and R[(i+2)%m][0]==p^1:X+=1
    return long_,S,T,X
if __name__=='__main__':
    bad=n=0;neg=0;mn=9
    for f in sys.argv[1:]:
        for l in open(f):
            for w in l.split()[4::2]:
                w=['ewnsud'.index(c) for c in w];t=types(w)
                if t is None or any(w[i-1]==w[i]^1 for i in range(len(w))):continue
                # reversals
                rv=False
                for A in range(3):
                    h=[c for c in w if c>>1!=A];rv|=any(h[i-1]==h[i]^1 for i in range(len(h)))
                if rv:continue
                n+=1;s=t[0]+t[1]+t[2]-2*t[3];d=3*len(w)-joints(w)-s
                if d:
                    bad+=1
                    if bad<5:print(d,t,l.strip()[:90],w)
                mn=min(mn,t[2]-2*t[3])
    print('strands',n,'formula wrong',bad,'least T-2X',mn)
