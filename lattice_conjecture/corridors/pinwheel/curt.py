"""Curtain lemma (5_2 paper, Lemma 3.8): a, s1..sk, -a with si perpendicular to a and all points behind it free => not shortest."""
V={'e':(1,0,0),'w':(-1,0,0),'n':(0,1,0),'s':(0,-1,0),'u':(0,0,1),'d':(0,0,-1)};OP=dict(zip('ewnsud','wesndu'))
def curtains(T,L,kmax=40):
    ad=lambda p,c:tuple((a+b)%t for a,b,t in zip(p,V[c],T));occ=set()
    L=[((s//(T[1]*T[2]),s//T[2]%T[1],s%T[2]),w) for s,w in L]
    for p,w in L:
        for c in w:occ.add(p);p=ad(p,c)
    free=[];alls=0;least=99
    for p0,w in L:
        n=len(w);p=p0
        for i in range(n):
            for W in (w,):
                a=W[i];q=ad(p,a);b=0;k=0
                while k<kmax:
                    c=W[(i+1+k)%n]
                    if c==OP[a]:
                        if k:alls+=1;least=min(least,b);free+= [W[i]+''.join(W[(i+1+j)%n] for j in range(k))+c] if b==0 else []
                        break
                    if c==a:break
                    if k:b+=ad(q,OP[a]) in occ          # interior point v_{i+j}-a, 2<=j<=k
                    q=ad(q,c);k+=1
            p=ad(p,w[i])
    # corners whose fourth point is free
    fl=0
    for p,w in L:
        for i in range(len(w)):
            a,b=w[i-1],w[i]
            if a!=b:fl+=ad(ad(p,OP[a]),b) not in occ
            p=ad(p,b)
    return alls,least,free,fl
if __name__=='__main__':
    P={'A':((4,4,4),[(0,'eennwwwddeeesswwwdde'),(1,'esswss'),(3,'ennwnn'),(4,'euuwuu'),(12,'eddwdd')]),
     'B':((4,4,8),[(0,'eeddwwwnneeeddwwwsseeeddwwwnneeeddwwwsse'),(1,'esdwdnendwdnendwdnendwds'),(5,'endwdnendwdsesdwdnendwdn')]),
     'C':((4,4,8),[(0,'eeunnuwwwnneeeuuwwwnneeeuuwwwsseeeunnuwwwsse'),(1,'esuwusesuwusesuwunenuwus'),(3,'esuwusesuwunenuwusesuwus')]),
     'packing 3/11 J25':((3,3,3),[(0,'uwwdswuuwsddssuwsddswu'),(3,'uuu')]),'J34':((4,3,3),[(0,'nnuneddndenuesseu'),(4,'wndnnwdsddswuuwsd')])}
    for k,(T,L) in P.items():
        a,l,f,fl=curtains(T,L);print(k,'curtains',a,'least number of points behind',l,'open curtains',f[:4],'corners with free fourth point',fl)
