"""Explicit periodic packing: straight strands X at (y,z) even; staircases eenn in the planes z odd, staircases eeuu in the planes y odd.
Exact cost of the cutting rule: turning and least number of wrong crossings, by brute force, per edge."""
from adv import *
M=4;LEN=36                                                    # periods in y,z ; length in x
S=[]                                                          # (start, word)
for j in range(-M,M+1):
    for k in range(-M,M+1):S.append(((-6,2*j,2*k),(0,)*(LEN+12)))
R=range(-14,30)
for k in range(-M,M):
    for a in R:S.append(((3*a+2*k-2*(-M),-2*M,2*k+1),(0,0,2,2)*(2*M)))       # row y=2j: x = 3a+2k+2(j+M)..+2
for j in range(-M,M):
    for a in R:S.append(((3*a+2*j+1-2*(-M),2*j+1,-2*M),(0,0,4,4)*(2*M)))
def path(s,w):
    p=[s]
    for c in w:p.append(add(p[-1],V[c]))
    return p
P=[path(*x) for x in S];n=sum(map(len,P));u=len({p for q in P for p in q})
# choose the relative shift of the two families so that they are disjoint
A=[q for q,(s,w) in zip(P,S) if 4 not in w];B=[q for q,(s,w) in zip(P,S) if 4 in w];SA=[x for x in S if 4 not in x[1]];SB=[x for x in S if 4 in x[1]];occ={p for q in A for p in q};print('first families disjoint',len(occ)==sum(map(len,A)))
for sh in range(3):
    if not any((p[0]+sh,p[1],p[2]) in occ for q in B for p in q):break
else:raise SystemExit('no shift works')
print('shift',sh);S=SA+[((s[0]+sh,s[1],s[2]),w) for s,w in SB]
print('strand words allowed:',all(allowed(w[:7]) and not boxbad(w[:7]) for _,w in S))
inside=lambda p:6<=p[0]<24 and -4<=p[1]<4 and -4<=p[2]<4      # 6 periods in x (3 each), 4 in y, 4 in z
E=C=0
for s,w in S:
    p=path(s,w)
    for i in range(1,len(w)):
        if inside(p[i]):E+=1;C+=w[i]!=w[i-1]
print('vertices inside',E,'of',18*8*8,'corners per edge',C/E)
rot=[(1,2,0),(2,0,1),(0,1,2)];tot=0.;T=0.
ax=lambda c,r:[2*r.index(c>>1)+(c&1)][0]
for r in rot:                                                 # new coordinate i = old coordinate r[i]
    U=[]
    for q,(s,w) in enumerate(S):
        s2=tuple(s[i] for i in r);w2=tuple(ax(c,r) for c in w);pc,_=openpieces(w2,s2)
        U+=[x[:8]+(q,) for x in pc]
        ps=pc
        for a,b in zip(ps,ps[1:]):
            if a[6]=='V' or b[6]=='V':continue
            o=[0,0,0];o[r[0]],o[r[1]],o[r[2]]=a[0][0],a[0][1],int(a[3])
            if inside(o):
                d=lambda x:ANG[(sgn(x[4][0]-x[2][0]),sgn(x[4][1]-x[2][1]))];dl=abs(a[1]-b[1]);T+=max(dl/2,cd(d(a),d(b))/4)-dl/2
    near=lambda c,h:(lambda o:all(l<=v<h2 for v,l,h2 in zip(o,(3,-7,-7),(27,7,7))))([dict(zip(r,(c[0],c[1],h)))[i] for i in range(3)])
    U=[x for x in U if near(x[0],x[1])]
    def flt(p,q):return True
    cellsum=0.
    import ver
    code2=code.replace("ch.append((val,any(z[9]<1 or z[9]>z[10]-2 or z[11] for x in comp for z in P2[x][:2])))","ch.append((val,[(P2[x][0][0],P2[x][0][1]) for x in comp]))")
    exec(compile(code2,'w2','exec'),ver.__dict__)
    t,mx,ch=ver.wrong_f(U,flt)
    for v,L in ch:
        fr=sum(inside([int(np.floor(dict(zip(r,(c[0],c[1],h)))[i])) for i in range(3)]) for c,h in L)/len(L);cellsum+=v*fr
    print('axis',r[2],'wrong crossings inside',round(cellsum,3),'worst chain',mx);tot+=cellsum
X=(T+tot)/E;print('T per edge %.4f  F per edge %.4f  sum %.4f (1/4 is the limit for slope 4)'%(T/E,tot/E,X))
r_,t_=(.5+X)/3,(1+C/E)/6;print('rule alone gives slope %.4f ; first theorem gives %.4f ; share of the first theorem needed for slope 4: %.3f'%(1/r_,1/t_,(r_-.25)/(r_-t_) if r_>.25 else 0))
