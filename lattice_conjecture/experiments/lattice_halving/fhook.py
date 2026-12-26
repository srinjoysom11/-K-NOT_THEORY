import sys
from fcc import *
def turnv(s1,s2):  # turn in quarter half-turns in (-4..4]; 
    d=(ang(s2)-ang(s1))%8
    return d if d<=4 else d-8
def vcost(st,A):
    """st = 3 consecutive steps (prev,cur,next); charge for the joint prev|cur, and full cost if cur vertical; units 1/4"""
    a,b,c=st;pa,ra=proj(a,A);pb,rb=proj(b,A);pc,rc=proj(c,A)
    va,vb,vc=(p==(0,0) for p in(pa,pb,pc))
    if vb:
        s=1 if rb>0 else -1
        if not va and not vc:
            return max(abs(F(ra+rc+2*rb)),abs(turnv(pa,pc)))   # lam=(ra/2+rb+rc/2)/2 -> in quarters: ra+2rb+rc
        x=2*abs(rb)
        if not va:x+=s*ra
        if not vc:x+=s*rc
        return F(x)
    if va:return F(0)
    return F(max(abs(ra+rb),abs(turnv(pa,pb))))
def run(n,mixes,loads):
    W=[()]
    for _ in range(n):W=[w+(c,) for w in W for c in range(6) if ok(w+(c,))]
    ix={w:i for i,w in enumerate(W)};U=[];Z=[];C=[];S=[];K=[];memo={}
    for w in W:
        for c in range(6):
            x=w+(c,)
            if x[1:] in ix and ok(x):
                m=(n+1-6)//2;y=x[m:m+6]
                if y not in memo:
                    st=[add(V[y[i]],V[y[i+1]]) for i in(0,2,4)]
                    memo[y]=int(sum(vcost(st,A) for A in range(3)))
                U.append(ix[w]);Z.append(ix[x[1:]]);C.append(memo[y]);S.append(int(y[2]==y[3])*4+int(y[2]==y[3] and y[1]^1==y[4]));K.append(1 if y[2]!=y[3] else 0)
    u,v,C,S,K=map(lambda a:np.array(a,dtype=np.int64),(U,Z,C,S,K));print('states',len(W),'steps',len(u),flush=True)
    # alpha <= sum over i of C/(4*3*2) = C/24 per edge, + load*S ; axis bound (1+K)/6
    for wd,ld in itertools.product(mixes,loads):
        den=96*wd.denominator*ld.denominator
        c=np.array([int(den*(wd*(F(int(a),24)+ld*F(int(s),4))+(1-wd)*F(1+int(k),6))) for a,s,k in zip(C,S,K)],dtype=np.int64)
        def pos(P,Q):
            d=np.zeros(len(W),dtype=np.int64);par=np.full(len(W),-1);cc=c*Q-P
            for it in range(100000):
                val=d[u]+cc;nd=d.copy();np.maximum.at(nd,v,val);imp=nd>d
                if not imp.any():return None
                h=np.where((val==nd[v])&imp[v])[0];par[v[h]]=h;d=nd
                if it%10==9:
                    for s0 in np.where(imp)[0][:40]:
                        seen={};x=s0;path=[]
                        while par[x]>=0 and x not in seen:seen[x]=len(path);path.append(par[x]);x=u[par[x]]
                        if x in seen:
                            q=path[seen[x]:][::-1];return F(int(c[q].sum()),len(q)),''.join('ewnsud'[W[u[e]][0]] for e in q)
        r=(F(0),'')
        while True:
            z=pos(r[0].numerator,r[0].denominator)
            if z is None:break
            r=z
        a=r[0]/den;print('weight',wd,'straight load',ld,'alpha <=',a,'L => Len >=',1/a,round(float(1/a),4),r[1][:40],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),[F(1),F(1,2)],[F(0),F(1,2),F(1),F(2)])
