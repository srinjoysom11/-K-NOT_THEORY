# payments that cover all chains AND balance on the surviving packings. A side of a joint pays only if the neighbour strand on that side shares an edge there.
import sys,time,os,numpy as np
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import cell_lp as e1
from cell_lp import *
import itertools
VX=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)];LT='ewnsud'
def load(files):
    out={}
    for f in files:
        for l in open(f):
            T=l.split()
            if not T or l[0]=='#' or 'torus' not in T:continue
            i=T.index('torus')+1;x=float(T[T.index('X')+1]);out[' '.join(T[i:])]=x
    return out
OUT=None;SHOW=5
def dump(g,F,x,r):
    # tables: base cost of an edge by its 7 letters (-1: forbidden) ; payment by class word in the view (6 letters flat joint, 7 letters run 1)
    B=np.full(6**7,-1.,np.float32)
    def ix(w):
        k=0
        for c in w:k=6*k+c
        return k
    for i,e in enumerate(g.E):B[ix(e)]=(.5+F['T'][i])/3
    P6=np.zeros(6**6,np.float32);P7=np.zeros(6**7,np.float32)
    for e in g.E:
        for m in AX:
            v=tuple(m[c] for c in e)
            for y in(v,mir(v)):
                k=cellclass(y,3)
                if k is not None:(P6 if len(k)==6 else P7)[ix(k)]=x[cid(k[3-r:len(k)-3+r])]
    with open(OUT,'wb') as f:f.write(B.tobytes()+P6.tobytes()+P7.tobytes())
def main(K,r,graph,files):
    t0=time.time();CL.clear();g=G(7);F=dict(np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','feat.npz')));ix={tuple(e):i for i,e in enumerate(g.E)};n=len(g.W)
    PK=load(files);import subprocess;FT={a.split(' |')[0]:[int(q) for q in a.split('|')[1].split()] for a in subprocess.run(['./feat'],input='\n'.join(PK)+'\n',capture_output=True,text=True).stdout.split('\n') if a}
    rowsP=[];skip=0;names=[]
    for l,X in PK.items():
        T=l.split();N=tuple(map(int,T[:3]));S=[(int(a),b) for a,b in zip(T[3::2],T[4::2])]
        add=lambda p,d:tuple((a+b)%m for a,b,m in zip(p,VX[d],N));edge=set();V=[];ok=True
        for s,w in S:
            p=(s//(N[1]*N[2]),s//N[2]%N[1],s%N[2]);w=[LT.index(c) for c in w];L=len(w)
            for i,c in enumerate(w):
                win=tuple(w[(i+k)%L] for k in range(-3,4));V.append((p,win));q=add(p,c);edge.add((p,c));edge.add((q,c^1));p=q
        base=0;pay=[]
        for p,win in V:
            if win not in ix:ok=False;break
            base+=(.5+F['T'][ix[win]])/3
        for p in FT[l]:
            k=6 if p<46656 else 7;p-=0 if k==6 else 46656;z=[]
            for _ in range(k):z.append(p%6);p//=6
            z=z[::-1];pay.append(cid(tuple(z[3-r:len(z)-3+r])))
        if not ok:skip+=1;continue
        rowsP.append((base/len(V),pay,len(V)));names.append((l,X))
    print('packings',len(rowsP),'skipped (forbidden word)',skip)
    I=[];J=[];A=[];RH=[];q=0
    if graph:
        for i,e in enumerate(g.E):
            c=[]
            for m in AX:
                v=tuple(m[k] for k in e)
                for x in(v,mir(v)):
                    k=cellclass(x,r)
                    if k is not None:c.append(cid(k))
            for z in(sorted({tuple(sorted(z)) for z in itertools.combinations(c,2)}) if e[3]==e[4] else [tuple(c)]):
                I+=[q]*len(z);J+=z;A.append(i);RH.append(.25-(.5+F['T'][i])/3);q+=1
    m=q;rows,ny=e1.build(K,r);nc=len(CL);k=len(rowsP)
    B=[]
    if m:
        A=np.array(A);u=np.array(g.u)[A];v=np.array(g.v)[A];rr=np.arange(m)
        B.append(hstack([csr_matrix((np.full(len(I),1/3),(I,J)),shape=(m,nc)),csr_matrix((m,ny)),coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[rr,rr],np.r_[u,v])),shape=(m,n)),csr_matrix((m,1))]))
    ii=[];jj=[];vv=[]
    for a,(b,p,L) in enumerate(rowsP):ii+=[a]*len(p);jj+=p;vv+=[1/3/L]*len(p)
    B.append(hstack([csr_matrix((vv,(ii,jj)),shape=(k,nc)),csr_matrix((k,ny+n)),csr_matrix(-np.ones((k,1)))]))
    ro=[];co=[];va=[];rows=sorted(rows);rh=[]
    for a,(y,side,x) in enumerate(rows):
        for c in x:ro.append(a);co.append(c);va.append(-1.)
        ro.append(a);co.append(nc+y);va.append(1. if side==0 else -1.);rh.append(-.25 if side else 0.)
    nv=nc+ny+n+1;B.append(csr_matrix((va,(ro,co)),shape=(len(rows),nv)))
    b=np.r_[RH,[-a[0] for a in rowsP],rh];ob=np.zeros(nv);ob[-1]=1
    Q=linprog(ob,A_ub=vstack(B).tocsr(),b_ub=b,bounds=[(0,None)]*(nv-1)+[(None,None)],method='highs-ipm',options=dict(time_limit=90))
    if Q.x is None:print(Q.message);return None
    print('K',K,'r',r,'two-side rows' if graph else 'packings only','largest cost per edge with best payments %.5f (need .25)'%Q.x[-1],'%.0fs'%(time.time()-t0))
    if OUT:dump(g,F,Q.x,r)
    global SOL;SOL=(g,F,Q.x,nc,ny,n)
    s=[(sum(Q.x[c] for c in p)/3/L+bb,nm) for (bb,p,L),nm in zip(rowsP,names)]
    for z,nm in sorted(s,reverse=True)[:SHOW]:print('   %.4f true cost %.4f'%(z,nm[1]/sum(len(x) for x in nm[0].split()[4::2])),nm[0][:110])
    return Q.x[-1]
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4:])
