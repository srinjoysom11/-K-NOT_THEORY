"""shared rule, reversals allowed. orders by ord.cpp for the current heights, offsets by LP. args: file r M rounds moves"""
import os,sys,time,subprocess,numpy as np
from concurrent.futures import ThreadPoolExecutor
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
import shared as sh
from shared import parse,viewword,ang,FX,FY,rho,var
L6='ewnsud'
def dbl(N,S,A):
    if N[A]%2==0:return N,S
    M=list(N);M[A]*=2;M=tuple(M);out=[];occ=set()
    for p,w in S:
        for s in(0,1):
            q=list(p);q[A]+=s*N[A];q=tuple(q)
            if q in occ:continue
            ww=[]
            while 1:
                ww+=w;r=list(q)
                for c in w:
                    occ.add(tuple(a%b for a,b in zip(r,M)))
                    for u in range(3):r[u]+=sh.V[c][u]
                q2=tuple(a%b for a,b in zip(r,M))
                if len(ww)>len(w) or q2==tuple(a%b for a,b in zip(p[:A]+(p[A]+s*N[A],)+p[A+1:],M)):break
                q=q2
            q=list(p);q[A]+=s*N[A];out.append((tuple(q),ww))
    return M,out
def cells(N,S,A,r):
    C=[]
    for p0,w in S:
        vw=viewword(w,A);l=len(w);h=[i for i in range(l) if vw[i]<4]
        if not h:continue
        z=[p0[A]]
        for c in vw:z.append(z[-1]+(c==4)-(c==5))
        W=z[-1]-z[0];m=len(h)
        for t in range(m):
            i,j=h[t],h[(t+1)%m];wr=W if t+1==m else 0;gap=(j-i-1)%l if m>1 else l-1
            fi,fo=(vw[i]+2)%4,vw[j]
            C.append(None if fi==fo else dict(a=ang(fi,fo),w=tuple(vw[(i+u)%l] for u in range(-r,gap+2+r)),zz=z[i+1]+z[j]+wr))
    return C
class Pk:
    def __init__(s,l,r):
        N,S=parse(l);s.l=l;s.E=sum(len(w) for _,w in S);s.V=[]
        for A in range(3):
            M,T=dbl(N,S,A);C=cells(M,T,A,r);E=sum(len(w) for _,w in T)
            txt=' '.join(map(str,M))+' '+' '.join('%d %s'%((p[0]*M[1]+p[1])*M[2]+p[2],''.join(L6[c] for c in w)) for p,w in T)
            H=[[[None if c is None else rho(c,q+c['zz'],sg) for c in C] for sg in(1,-1)] for q in range(4)]
            s.V.append((A,M[A]//2,txt,H,1/(.75*E)/4))          # E = edges of the (doubled) cell, so weights are per edge
    def orders(s,x,mv,sd):
        out=[];p=subprocess.Popen(['./orders'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True);inp=''
        for A,Z,txt,H,w in s.V:
            inp+='%d %d %d %d 4\n%s\n'%(mv,sd,A,Z,txt)
            for q in range(4):
                for g in(0,1):inp+=' '.join('0' if h is None else str(h[0]+int(round(h[2]*x[h[1]] if h[1] is not None else 0))) for h in H[q][g])+' '
                inp+='\n'
        o=p.communicate(inp)[0].split('END\n')
        J=[];P=[]
        for (A,Z,txt,H,w),t in zip(s.V,o):
            t=t.split('\n')
            if t[0]=='BAD':return None
            vert=int(t[0].split()[2]);s.vert=getattr(s,'vert',{});s.vert[A]=vert*Z*4*w
            for u in t[2:]:
                if not u:continue
                a=u.split();ph,g,i,j,q,n=map(int,a[1:]);hi,hj=H[ph][g][i],H[ph][g][j];d=hj[0]-hi[0]+q*Z
                f=((hj[1],hj[2]),(hi[1],-hi[2]))
                if a[0]=='J':J.append((w,d+n,f))
                else:P.append((w,n-d,tuple((v,-c) for v,c in f)))
        return J,P
def lin(f):
    d={}
    for v,c in f:
        if v is not None and c:d[v]=d.get(v,0)+c
    return tuple(sorted((k,v) for k,v in d.items() if v))
NT=int(sys.argv[6]) if len(sys.argv)>6 else 10**9
def main(F,r,M,rounds,mv,quiet=0):
    PK=[]
    for l in open(F):
        if l.strip():PK.append(Pk(l.strip(),r))
    nv=len(var);x=np.zeros(nv);best=9;bm=9;t0=time.time();res=None
    print('packings',len(PK),'variables',nv,flush=True)
    for it in range(rounds+1):
        with ThreadPoolExecutor(4) as ex:O=list(ex.map(lambda p:p.orders(x,mv,it+1),PK))
        ok=[i for i,o in enumerate(O) if o];val=np.full(len(PK),np.nan);agg={};con=np.zeros(len(PK))
        for i in ok:
            v=sum(PK[i].vert.values());con[i]=v
            for t,W in(('j',O[i][0]),('c',O[i][1])):
                for w,c,f in W:
                    d=lin(f);e=c+sum(a*x[k] for k,a in d);v+=.5*w*abs(e) if t=='j' else w*max(0,e)
                    ww=.5*w if t=='j' else w
                    if i>=NT:continue
                    if not d:con[i]+=ww*(abs(c) if t=='j' else max(0,c))
                    elif t=='j' or c+sum(abs(a) for _,a in d)*M>0:g=agg.setdefault((t,c,d),{});g[i]=g.get(i,0)+ww
            val[i]=v
        mx=np.nanmax(val[:NT]);ok=[i for i in ok if i<NT]
        if len(val)>NT:print('   held out: max %.4f above 1: %d of %d mean %.4f'%(np.nanmax(val[NT:]),(val[NT:]>1.0005).sum(),np.isfinite(val[NT:]).sum(),np.nanmean(val[NT:])))
        if it==0:first=val
        print('   round',it,'max %.4f above 1: %d mean %.4f'%(mx,(val[:NT]>1.0005).sum(),np.nanmean(val[:NT])),'%.0fs'%(time.time()-t0),flush=True)
        mm=np.nanmean(val[:NT])
        if mx<best-1e-6 or (mx<best+1e-6 and mm<bm-1e-6):best=min(best,mx);bm=mm;res=(val,x.copy())
        if it==rounds:break
        n=nv;I=[];K=[];X=[];B=[];P=[{} for _ in PK]
        def row(d,b):
            for k,v in d.items():I.append(len(B));K.append(k);X.append(v)
            B.append(b)
        for (t,c,d),ps in agg.items():
            row({**dict(d),n:-1.},-c)
            if t=='j':row({**{k:-v for k,v in d},n:-1.},c)
            for p,w in ps.items():P[p][n]=w
            n+=1
        lam=n;n+=1;ob=np.zeros(n);ob[lam]=1
        # minimise the maximum, but do not reward going below .97 for the extreme packing: penalise the sum of excesses over .9
        ex0=n;n+=len(ok);ob=np.r_[ob,np.full(len(ok),1./len(ok))]
        for u,p in enumerate(ok):
            row({**P[p],lam:-1.},-con[p]);row({**P[p],ex0+u:-1.},.9-con[p])
            for k,v in P[p].items():ob[k]+=.02/len(ok)*v
        Q=linprog(ob,A_ub=csr_matrix((X,(I,K)),shape=(len(B),n)),b_ub=B,bounds=[(-M,M)]*nv+[(0,None)]*(n-nv),method='highs');assert Q.status==0,Q.message
        x=Q.x[:nv];print('      LP max %.4f, non-integer offsets %d of %d'%(Q.x[lam],(abs(x-np.round(x))>1e-6).sum(),(abs(x)>1e-6).sum()),flush=True)
    v,x=res;print('r',r,'M',M,'| window max %.4f mean %.4f -> shared rule max %.4f mean %.4f'%(np.nanmax(first),np.nanmean(first),np.nanmax(v),np.nanmean(v)))
    for i in np.argsort(-np.nan_to_num(v))[:6]:print('  %.4f (window %.4f)'%(v[i],first[i]),PK[i].l[:110])
    import pickle;pickle.dump({k:float(x[i]) for k,i in var.items() if i<len(x) and abs(x[i])>1e-9},open(os.environ.get('RULE','rule.pkl'),'wb'))
    return PK,x
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]))
