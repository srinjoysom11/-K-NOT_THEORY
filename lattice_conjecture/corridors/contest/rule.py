# one uniform rule: an edge of type w at distance d<=R from a joint with >2 used sides pays tau(w,d) to it. Edge by edge on all known packings, with payments f, potentials, chain rows, two-sides rows.
import sys,subprocess,itertools,time,numpy as np
import payments as s
from cell_lp import *
from collections import Counter
import zlib
HOLD=None
def hash_(a):return zlib.crc32(a.encode())
def can7(w):
    b=None
    for x in(w,tuple(c^1 for c in w[::-1])):
        mp={};k=[]
        for c in x:
            if c>>1 not in mp:mp[c>>1]=(len(mp),c&1)
            a,o=mp[c>>1];k.append(2*a+((c&1)^o))
        k=tuple(k);b=k if b is None or k<b else b
    return b
def main(K,r,R,tr,FS,FE=''):
    t0=time.time();CL.clear();g=G(7);F=dict(np.load('../feat.npz'));n=len(g.W);ix={tuple(e):i for i,e in enumerate(g.E)};EI=[];I=[];J=[];q=0
    base=(.5+F['T'])/3
    for i,e in enumerate(g.E):
        c=[]
        for m in AX:
            v=tuple(m[k] for k in e)
            for x in(v,mir(v)):
                k=cellclass(x,r)
                if k is not None:c.append(cid(k))
        for z in(sorted({tuple(sorted(z)) for z in itertools.combinations(c,2)}) if e[3]==e[4] else [tuple(c)]):
            EI.append(i);I+=[q]*len(z);J+=z;q+=1
    m=q;P=list(s.load(FS));O=[l for l in subprocess.run(['./edges'],input='\n'.join(P)+'\n',capture_output=True,text=True).stdout.split('\n') if l]
    test=[];TA={};rowsT=[];pk=[]                                    # rows of packings: (edge index, payments, transfers)
    for l in O:
        a,b,c=l.split('|');N=tuple(map(int,a.split()[:3]));z=b.split();V=[int(q) for q in z[::2]];W=[tuple(map(int,q)) for q in z[1::2]]
        if any(w not in ix for w in W):continue
        c=list(map(int,c.split()));pay=[[] for _ in W];us=Counter()
        for e,q,p in zip(c[::3],c[1::3],c[2::3]):
            k=6 if p<46656 else 7;p-=0 if k==6 else 46656;y=[]
            for _ in range(k):y.append(p%6);p//=6
            y=y[::-1];pay[e].append(cid(tuple(y[3-r:len(y)-3+r])));us[e]+=(k==6)
        pos=[(q//(N[1]*N[2]),q//N[2]%N[1],q%N[2]) for q in V];D=lambda i,j:sum(min(abs(p-q),m-abs(p-q)) for p,q,m in zip(pos[i],pos[j],N))
        T=[Counter() for _ in W];ex=[i for i,w in enumerate(W) if w[3]==w[4] and us[i]>2]
        for i in ex:
            for j in range(len(W)):
                if j in ex:continue
                d=D(i,j)
                if d<=R:
                    w=can7(W[j]);w=w if tr==7 else w[1:6] if tr==5 else w[2:5];w=can7(w)
                    if 'u' in FE:w=(w,len(pay[j]))
                    if 's' in FE:w=(w,us[i])
                    if 'p' in FE:
                        ax=W[i][3]>>1;df=[min((x-y)%m,(y-x)%m) for x,y,m in zip(pos[i],pos[j],N)];o=sorted(df[k] for k in range(3) if k!=ax);w=(w,df[ax],tuple(o),W[j][3]>>1==ax)
                    k=TA.setdefault((w,d),len(TA));T[j][k]+=1;T[i][k]-=1
        if HOLD is not None and hash_(a)%3==HOLD and ex:test.append((len(rowsT),len(W),a))
        pk.append((a,len(W)));
        for i,w in enumerate(W):rowsT.append((ix[w],pay[i],T[i]))
    rows,ny=e1.build(K,r) if False else __import__('cell_lp').build(K,r);rows=sorted(rows);nc=len(CL);nt=len(TA);M=m+len(rowsT);off={k for s0,L,_ in test for k in range(s0,s0+L)}
    ro=list(I);co=list(J);va=[1/3]*len(I);E=EI+[a for a,_,_ in rowsT]
    for k,(a,p,T) in enumerate(rowsT):
        ro+=[m+k]*len(p);co+=p;va+=[1/3]*len(p)
        for t,c in T.items():ro.append(m+k);co.append(nc+ny+n+t);va.append(float(c))
    E=np.array(E);rr=np.arange(M);nv=nc+ny+n+nt+1
    ro+=list(rr)+list(rr);co+=list(nc+ny+np.array(g.u)[E])+list(nc+ny+np.array(g.v)[E]);va+=[1.]*M+[-1.]*M
    ro+=list(range(m,M));co+=[nv-1]*(M-m);va+=[-1.]*(M-m)     # s : violation allowed on packing rows
    b=[.25-base[a] for a in E]
    for a,(y,side,x) in enumerate(rows):
        for c in x:ro.append(M+a);co.append(c);va.append(-1.)
        ro.append(M+a);co.append(nc+y);va.append(1. if side==0 else -1.);b.append(-.25 if side else 0.)
    A=csr_matrix((va,(ro,co)),shape=(M+len(rows),nv));ob=np.zeros(nv);ob[-1]=1;ob[nc+ny+n:-1]=1e-4
    b2=np.array(b);b2[[m+k for k in off]]+=100.  # held-out rows are free
    Q=linprog(ob,A_ub=A,b_ub=b2,bounds=[(0,None)]*(nc+ny)+[(None,None)]*n+[(0,None)]*(nt+1),method='highs-ipm',options=dict(time_limit=100))
    print('K',K,'r',r,'R',R,'payer seen by',tr,'letters',FE,'| packings',len(pk),'rows',M-m,'transfer types',nt,'| worst violation per edge',None if Q.x is None else round(Q.x[-1],5),'(0 = one rule works) %.0fs'%(time.time()-t0),flush=True)
    if test and Q.x is not None:
        y=Q.x.copy();y[-1]=0;v=(A@y-np.array(b))[m:M];bad=[max(v[s0:s0+L]) for s0,L,_ in test];tot=[v[s0:s0+L].clip(0).sum() for s0,L,_ in test]
        print('   HELD OUT: %d packings with pinwheels not used for the fit; %d of them broken, worst edge %.4f, worst total %.4f'%(len(test),sum(z>1e-6 for z in bad),max(bad),max(tot)),flush=True)
    return Q.x
if __name__=='__main__':
    K,r=int(sys.argv[1]),int(sys.argv[2])
    HOLD=int(__import__('os').environ.get('HOLD','0'))
    for z in sys.argv[3:]:
        R,tr,fe=z.split(',');R=int(R);tr=int(tr);main(K,r,R,tr,['survivors.txt'],fe)
