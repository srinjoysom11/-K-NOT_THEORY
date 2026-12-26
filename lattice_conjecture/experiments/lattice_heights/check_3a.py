"""Checks the explicit heights in the proof of 6a <= L+C, on polygons without a,b,-a. Exact arithmetic (all heights doubled)."""
import sys
AX='ewnsud';D={'e':(0,1),'w':(0,-1),'n':(1,1),'s':(1,-1),'u':(2,1),'d':(2,-1)}
def check(w):
    n=len(w);O=dict(zip('ewnsud','wesndu'))
    if any(w[(i+2)%n]==O[w[i]] for i in range(n)):return None
    tot=0
    for A in range(3):
        X,Y=(A+1)%3,(A+2)%3
        st=next(i for i in range(n) if w[i]!=w[i-1]);u=w[st:]+w[:st]
        # sticks: maximal straight runs, with position
        p=[0,0,0];sticks=[];i=0
        while i<n:
            j=i
            while j<n and u[j]==u[i]:j+=1
            a,g=D[u[i]];q=p[:];q[a]+=g*(j-i);sticks.append((a,g,p[:],q));p=q;i=j
        hor=[s for s in sticks if s[0]!=A]
        m=len(sticks);cost2=0
        for par in(0,1):
            for g in(1,-1):
                def H(s,e):
                    k=s[2][A];matched=((k+par)%2==0)==(s[0]==X)
                    return k+par+(0 if matched else e*g)      # doubled height
                for s in hor:
                    for e in(1,-1): assert H(s,e)%2==(0 if s[0]==X else 1)
                # order at perpendicular sticks whose closed projections meet
                for s in hor:
                    for t in hor:
                        if s[0]==X and t[0]==Y and s[2][A]!=t[2][A]:
                            lo,hi=sorted((s[2][X],s[3][X]));l2,h2=sorted((t[2][Y],t[3][Y]))
                            if lo<=t[2][X]<=hi and l2<=s[2][Y]<=h2:
                                for e in(1,-1):assert (H(s,e)<H(t,e))==(s[2][A]<t[2][A]) and H(s,e)!=H(t,e)
                for i in range(m):
                    s=sticks[i]
                    if s[0]==A:continue
                    t=sticks[(i+1)%m]
                    if t[0]==A:
                        t=sticks[(i+2)%m]
                    l=t[2][A]-s[2][A]
                    Dp,Dm=H(t,1)-H(s,1),H(t,-1)-H(s,-1)
                    if s[0]==t[0]: T=[0] if s[1]==t[1] else [2,-2]
                    else: T=[(1 if s[0]==X else -1)*s[1]*t[1]]
                    if T==[2,-2]:
                        assert abs(l)>=2
                        # jog height: odd (doubled) value between the ends, above all lower and below all upper sticks through the site
                        site=[t[2][X],t[2][Y]];k,k1=sorted((s[2][A],t[2][A]))
                        for e in(1,-1):
                            a,b=sorted((H(s,e),H(t,e)));ok=False
                            for j in range(a+1,b,1):
                                if j%2!=(1 if s[0]==X else 0):continue
                                good=True
                                for v in hor:
                                    if v[0]!=s[0] or v is s or v is t:continue
                                    o=Y if v[0]==X else X
                                    lo,hi=sorted((v[2][v[0]],v[3][v[0]]))
                                    c0=site[0] if v[0]==X else site[1]; c1=site[1] if v[0]==X else site[0]
                                    if v[2][o]==c1 and lo<=c0<=hi:
                                        z=v[2][A];assert z<k or z>k1
                                        if (z<k and H(v,e)>=j) or (z>k1 and H(v,e)<=j):good=False
                                ok|=good
                            assert ok,(w,A)
                    cs={abs(Dp-x)+abs(Dm+x) for x in T};assert len(cs)==1
                    if l: assert cs=={2*abs(l)//1} or cs=={2*abs(l)},(l,cs)
                    cost2+=cs.pop()
        tot+=cost2          # sum over 4 choices of (|X|+|Y|) doubled => cost = cost2/4/2/2
    L=n;C=sum(w[i]!=w[i-1] for i in range(n));assert tot==8*(L+C),(tot,L,C)
    return L,C
bad=0;ok=0;names=[]
for ln in open('tab.txt'):
    nm,a,w=ln.split();r=check(w)
    if r is None:bad+=1;continue
    L,C=r;ok+=1;assert 6*int(a)<=L+C
    if C<=L/2:names.append(nm)
print('table polygons checked',ok,'skipped',bad,'with C<=L/2',len(names))
