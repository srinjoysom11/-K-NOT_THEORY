"""Best integer heights and sideways orders for the all-cut curve of a periodic packing (MILP, one per view).
Relaxed: the sideways order is chosen pair by pair (no transitivity), and only pairs with level distance <= ZMAX are ordered."""
import sys,time,itertools,numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import coo_matrix
VX=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)];LT='ewnsud';ZMAX=int(__import__('os').environ.get('ZM','5'));KB=8;BM=12.;import os,math,multiprocessing as mp;TL=float(os.environ.get('TL','20'))
def parse(l):
    T=l.split();N=tuple(map(int,T[:3]));out=[]
    for s,w in zip(T[3::2],T[4::2]):
        s=int(s);p=(s//(N[1]*N[2]),s//N[2]%N[1],s%N[2]);out.append((p,[LT.index(c) for c in w]))
    return N,out
def view(N,S,A,tl=None,windows=False):
    tl=tl or TL
    B=((A+1)%3,(A+2)%3);nz=N[A];cells=[];joints=[];loose=[];vert=0          # cell: (site, zbase, zspan, face_in, zin, face_out, zout, q lift)
    face=lambda d:{(1,0):0,(0,1):1,(-1,0):2,(0,-1):3}[(VX[d][B[0]],VX[d][B[1]])]
    for p,w in S:
        L=len(w);P=[list(p)]
        for c in w:P.append([a+b for a,b in zip(P[-1],VX[c])])
        W=[a-b for a,b in zip(P[-1],P[0])];h=[i for i in range(L) if w[i]>>1!=A]
        if not h:vert+=abs(W[A])//nz;continue
        first=len(cells);m=len(h);rev=[]
        for a in range(m):
            i,j=h[a],h[(a+1)%m];wr=L if (a+1)==m else 0
            q0=P[i+1];z0=q0[A];q1=P[j] if not wr else [x+y for x,y in zip(P[j],W)];z1=q1[A];fi=(face(w[i])+2)%4;fo=face(w[j])
            cells.append(dict(site=(q0[B[0]]%N[B[0]],q0[B[1]]%N[B[1]]),fi=fi,fo=fo,zi=z0,zo=z1,rev=fi==fo));
        idx=[k for k in range(first,len(cells)) if not cells[k]['rev']]
        if not idx:                                                  # only climbs and reversals: a vertical line at one face
            vert+=abs(W[A])//nz;loose+=list(range(first,len(cells)));continue
        for a,k in enumerate(idx):
            k2=idx[(a+1)%len(idx)];cnt=(k2-k-1)%m if len(idx)>1 else m-1
            if cnt>1:raise ValueError('double reversal')
            joints.append((k,k2,W[A]//nz if a+1==len(idx) else 0,first+(k-first+1)%m if cnt else None))
    act=[c for c in cells];XY={0:(1,0),1:(0,1),2:(-1,0),3:(0,-1)}
    for c in cells:
        if c['rev']:continue
        d=(XY[c['fo']][0]-XY[c['fi']][0],XY[c['fo']][1]-XY[c['fi']][1]);c['a']=int(round(np.arctan2(d[1],d[0])/(np.pi/4)))%8
    nv=[0];lo=[];hi=[];ob=[];integ=[];R=[];lb=[]
    def var(l,h,c=0.,i=1):lo.append(l);hi.append(h);ob.append(c);integ.append(i);nv[0]+=1;return nv[0]-1
    def con(terms,b):R.append(terms);lb.append(b)                   # sum >= b
    rb={}
    for n_,(i,j,_,rv) in enumerate(joints):
        if rv is not None:rb[n_]=var(0,1)
    od={};tot=[];KV=[]
    for sg in(1,-1):
        S_=var(1,nz);k={i:var(-KB,KB) for i,c in enumerate(cells) if not c['rev']}
        ob[S_]+=.5*vert;KV.append((sg,S_,k))
        for n_,(i,j,q,rv) in enumerate(joints):
            t=(cells[j]['a']-cells[i]['a'])%8;t=t if t<=4 or rv is not None else t-8
            # H_j + S q - H_i - sg t ; H = sg a/4 + k  (H of the unwrapped piece)
            const=sg*(cells[j]['a']-cells[i]['a'])/4-sg*t/4;T=[(k[j],1.),(k[i],-1.),(S_,float(q))]
            if n_ in rb:T.append((rb[n_],2.*sg))                    # t=1 or t=-1
            y=var(0,200,.5,0);con([(y,1.)]+[(a,-b) for a,b in T],const);con([(y,1.)]+T,-const)
        by={}
        for i,c in enumerate(cells):
            if not c['rev']:by.setdefault(c['site'],[]).append(i)
        for site,I in by.items():
            for i in I:
                for j in I:
                    ci,cj=cells[i],cells[j];li,hi_=sorted((ci['zi'],ci['zo']));lj,hj=sorted((cj['zi'],cj['zo']))
                    for m in range(-60,60):
                        if not(lj+m*nz>hi_ and lj+m*nz-hi_<=ZMAX):continue
                        # i below j+m
                        fs=[(ci['fi'],ci['zi']),(ci['fo'],ci['zo'])];ft=[(cj['fi'],cj['zi']+m*nz),(cj['fo'],cj['zo']+m*nz)];sh=[]
                        for f,zs in fs:
                            for g_,zt in ft:
                                if f==g_:
                                    x,y_=site;s_=1
                                    if f==2:x=(x-1)%N[B[0]];s_=-1
                                    if f==3:y_=(y_-1)%N[B[1]];s_=-1
                                    key=(sg,x,y_,f%2,zs%nz,zt-zs)
                                    if key not in od:od[key]=var(0,1)
                                    sh.append((f,od[key],s_))
                        dH=[(k[j],1.),(k[i],-1.),(S_,float(m))];base=sg*(cj['a']-ci['a'])/4;p=None
                        for bits in itertools.product((0,1),repeat=len(sh)):
                            e={}                                       # position on the circle of the lower strand's point relative to the upper's
                            off={f:(1 if (b==1)==(s_==1) else -1) for (f,_,s_),b in zip(sh,bits)}
                            ps=[f+.1*off.get(f,0) for f,_ in fs];pt=[f for f,_ in ft];lo_,hi2=min(ps),max(ps);cr=sum(lo_<x<hi2 for x in pt)==1
                            if not cr:continue
                            if len(sh)==2:
                                ccw=off[sh[0][0]]>0;ang=(ci['a']-cj['a'])%4;assert ang==0;need=(1 if ccw==(sg==1) else 0)
                            else:need=1e-3
                            p=var(0,20,1.,0) if p is None else p;T=[(p,1.)]+dH;b0=need-base if len(sh)==2 else math.ceil(-base+1e-6)
                            # active only if the orders are as in bits
                            for (f,v,s_),b in zip(sh,bits):
                                if b:T.append((v,-BM));b0-=BM
                                else:T.append((v,BM))
                            con(T,b0)
    # consistent orders at every face, reversals keep their two edges together, sense of a U-turn = order of its edges
    def fk(site,f):
        x,y=site;s_=1
        if f==2:x=(x-1)%N[B[0]];s_=-1
        if f==3:y=(y-1)%N[B[1]];s_=-1
        return x,y,f%2,s_
    ed={}
    for c_ in cells:
        x,y,f,s_=fk(c_['site'],c_['fo']);ed.setdefault((x,y,f),set()).add(c_['zo']%nz)
    def rel(sg,F,z1,z2):                                             # variable: 1 if lower edge is ahead of the upper one ; z1<z2
        key=(sg,)+F+(z1%nz,z2-z1)
        if key not in od:od[key]=var(0,1)
        return od[key]
    for sg in(1,-1):
        for F,Zs in ed.items():
            Zl=sorted(z+q*nz for z in Zs for q in range(0,ZMAX//nz+2))
            for a in Zl:
                if a>=nz:break
                up=[z for z in Zl if a<z<=a+ZMAX]
                for b,c_ in itertools.combinations(up,2):
                    x,y,w_=rel(sg,F,a,b),rel(sg,F,b,c_),rel(sg,F,a,c_);con([(w_,1.),(x,-1.),(y,-1.)],-1.);con([(x,1.),(y,1.),(w_,-1.)],0.)
        for n_,rv in [(n_,J_[3]) for n_,J_ in enumerate(joints)]+[(None,q) for q in loose]:
            if rv is None:continue
            c_=cells[rv];x,y,f,s_=fk(c_['site'],c_['fi']);F=(x,y,f);zi,zo=c_['zi'],c_['zo'];l_,h_=min(zi,zo),max(zi,zo)
            o_=rel(sg,F,l_,h_)                                       # exit ahead (ccw in this cell) <=> right turn <=> rb=1
            ahead_is_exit=(zo<zi);pos=ahead_is_exit==(s_==1)          # o_=1: lower ahead in positive sense
            T=[(o_,1.),(rb[n_],-1. if pos else 1.)] if n_ is not None else None;b=0. if pos else 1.
            if n_ is not None:con(T,b);con([(q,-e) for q,e in T],-b)
            for z in ed[F]:
                for q in range(-ZMAX//nz-2,ZMAX//nz+3):
                    z2=z+q*nz
                    if z2<l_ and h_-z2<=ZMAX:p1,p2=rel(sg,F,z2,l_),rel(sg,F,z2,h_)
                    elif z2>h_ and z2-l_<=ZMAX:p1,p2=rel(sg,F,l_,z2),rel(sg,F,h_,z2)
                    else:continue
                    con([(p1,1.),(p2,-1.)],0.);con([(p2,1.),(p1,-1.)],0.)
    r=[];c=[];v=[]
    for a,T in enumerate(R):
        for x,y in T:r.append(a);c.append(x);v.append(y)
    A_=coo_matrix((v,(r,c)),shape=(len(R),nv[0])).tocsr();lb=np.array(lb)-1e-7;lo=np.array(lo,float);hi=np.array(hi,float);ob=np.array(ob);integ=np.array(integ)
    con_=LinearConstraint(A_,lb,np.inf)
    def solve(fix,x,tl_):
        l,h=lo.copy(),hi.copy()
        for q in fix:l[q]=h[q]=round(x[q])
        Q=milp(ob,constraints=con_,bounds=Bounds(l,h),integrality=integ,options=dict(time_limit=tl_,mip_rel_gap=0));
        if Q.x is None and os.environ.get('DBG'):print('  no solution: view',A,Q.status,Q.message[:90],flush=True)
        return (Q.fun,Q.x) if Q.x is not None else (None,None)
    hs=[q for _,S_,k in KV for q in [S_]+list(k.values())];os_=list(od.values())+list(rb.values());best=(1e9,None);first=[]
    rng=np.random.default_rng(A);t0=time.time();it=0
    while time.time()-t0<tl:
        x=np.zeros(nv[0]);ph=it/8. if it<8 else rng.random();lam=.5 if it<8 else None
        for sg,S_,k in KV:
            if it<8 or best[1] is None or it%3==0:
                x[S_]=nz//2 if nz%2==0 else nz//2+(sg>0)
                for i,q in k.items():m=(cells[i]['zi']+cells[i]['zo'])/2*x[S_]/nz;x[q]=math.ceil(ph+m-sg*cells[i]['a']/4-1e-9)
            else:                                                    # kick
                x[S_]=best[1][S_]
                for i,q in k.items():x[q]=best[1][q]+(rng.integers(-1,2) if rng.random()<.25 else 0)
        f0=1e9;x=np.clip(x,lo,hi)
        while 1:
            f,y=solve(hs,x,25)
            if y is None:break
            if it<8 and f0==1e9:first.append(f)
            g_,z=solve(os_,y,25)
            if z is None or g_>f0-1e-6:break
            f0=g_;x=z
        if f0<best[0]:best=(f0,x)
        it+=1
        if it>=8 and best[0]>1e8:break
    return best[0],[int(best[1][q[1]]) for q in KV] if best[1] is not None else None,(np.mean(first) if first else None,it)
if __name__=='__main__':
    pool=mp.Pool(3);f,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
    for l in open(f).read().split('\n')[a:b]:
        if not l.strip():continue
        N,S=parse(l);E=sum(len(w) for _,w in S);r=pool.starmap(view,[(N,S,A) for A in range(3)]);U=sum(x[0] for x in r) if all(x and x[0] is not None for x in r) else None;D=0
        print('E',E,'limit',.75*E,'| best heights',None if U is None or U>1e8 else round(U,2),'| per view',[(round(float(x[0]),2),round(float(x[2][0]),2)) if x and x[2][0] is not None else None for x in r],'shifts',[x[1] if x else None for x in r],'| ratio alpha/L',None if U is None else round(U/3/E,4),'|',l[:70],flush=True)
