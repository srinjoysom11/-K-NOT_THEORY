"""joint optimisation: strands choose offsets, LP chooses payments. Parity grids so that no two adjacent-level curves tie."""
from corr import cycwords,rot,ang2,cdf
from core import *
import sys,math
from multiprocessing import Pool
import os
GR=eval(os.environ.get("GR","([-3/8,-1/8,1/8,3/8],[-.46,-.25,0.,.25,.46])"))
SD=[(1,0),(0,1),(-1,0),(0,-1)]
def P(s,o):return (.5*s[0]+(o if s[0]==0 else 0),.5*s[1]+(o if s[1]==0 else 0))   # absolute offset
S8=[lambda p,i=i:((p[1],p[0]) if i&4 else p)[0]*(1-2*(i&1)) for i in range(8)]
def sym(i,p):
    x,y=(p[1],p[0]) if i&4 else p
    return (x*(1-2*(i&1)),y*(1-(i&2)))
rd=lambda a:(round(a[0],3)+0.,round(a[1],3)+0.)
KEYS={}
from functools import lru_cache
@lru_cache(None)
def var(kind,par,p,q,fp=0,fq=0):
    """H: chord p-q at level parity par, fp/fq = 1 if the neighbour strand on this side cannot share the side at p/q.
       T: far end p, near end q (level parity par of the near end), fq flag at the near end"""
    c=[]
    for i in range(8):
        a,b=rd(sym(i,p)),rd(sym(i,q));c.append((a,b,fp,fq))
        if kind=='H':c.append((b,a,fq,fp))
    return KEYS.setdefault((kind,par)+min(c),len(KEYS))
def adir(p,q):return ang2((q[0]-p[0],q[1]-p[1]))
def cross(a,b,c,d):
    o=lambda p,q,r:(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    return o(a,b,c)*o(a,b,d)<0 and o(c,d,a)*o(c,d,b)<0
def ccost(kind,a,b,c,d):
    if not cross(a,b,c,d):return 0.
    psi=abs(adir(a,b)-adir(c,d))%1;psi=min(psi,1-psi)
    return max(0,(.5 if kind=='HH' else .25)-psi)
# ---- pair constraints
def build():
    G={}                                                  # potential at a shared side, A even level strand, B odd ; moving direction s
    def g(s,oA,oB):
        # symmetric: rotate s to (1,0), reflect so that oA>0
        b=None
        for i in range(8):
            t=sym(i,s)
            if t==(1,0):
                a,c=sym(i,P(s,oA)),sym(i,P(s,oB));z=(round(a[1],3)+0.,round(c[1],3)+0.)
                if b is None or z>b:b=z
        return G.setdefault(b,len(G))
    C=[]                                                  # rows: (dict var->coef, dict g->coef, cost) meaning sum f + g.. >= cost
    neg=lambda s:(-s[0],-s[1])
    E,Od=GR
    sides=[(a,b) for a in SD for b in SD if a!=b]
    def row(vs,gs,c):C.append((tuple(sorted(vs)),tuple(sorted(gs)),round(c,9)))
    F2=[(0,0),(0,1),(1,0),(1,1)]
    for a0,a1 in sides:
        for b0,b1 in sides:
            if not(a0==b1 or a1==b0):
              for fa in F2:
                for fb in F2:
                    if a0==b0 and (fa[0] or fb[0]) or a1==b1 and (fa[1] or fb[1]):continue
                    for x0 in E:
                        for x1 in E:
                            pa,qa=P(a0,x0),P(a1,x1);va=var('H',0,pa,qa,*fa)
                            for y0 in Od:
                                for y1 in Od:
                                    pb,qb=P(b0,y0),P(b1,y1);vb=var('H',1,pb,qb,*fb);c=ccost('HH',pa,qa,pb,qb);gs=[]
                                    if a0==b0:gs.append((g(neg(a0),x0,y0),1))
                                    if a1==b1:gs.append((g(a1,x1,y1),-1))
                                    if gs or c:row([va,vb],gs,c)
            # A = T piece, near end at side a1 (level next to B), parity par ; B = H of the other parity
            if a1!=b0:
              for par in(0,1):
                for fa in(0,1):
                  for fb in F2:
                    sh=a1==b1
                    if sh and (fa or fb[1]):continue
                    for x0 in GR[1-par]:
                        for x1 in GR[par]:
                            pa,qa=P(a0,x0),P(a1,x1);va=var('T',par,pa,qa,0,fa)
                            for y0 in GR[1-par]:
                                for y1 in GR[1-par]:
                                    pb,qb=P(b0,y0),P(b1,y1);vb=var('H',1-par,pb,qb,*fb);c=ccost('TH',pa,qa,pb,qb)
                                    o=(x1,y1) if par==0 else (y1,x1)
                                    if sh:row([va,vb],[(g(a1,*o),-1)],c);row([va,vb],[(g(neg(a1),*o),1)],c)
                                    elif c:row([va,vb],[],c)
    # A ends at a long vertical run (or a run where it is trimmed): B alone in the cell
    for b0,b1 in sides:
        for pb_ in(0,1):
            for fb in F2:
                if fb[1]:continue
                for y0 in GR[pb_]:
                    for y1 in GR[pb_]:
                        vb=var('H',pb_,P(b0,y0),P(b1,y1),*fb)
                        for x in GR[1-pb_]:
                            o=(x,y1) if pb_ else (y1,x)
                            row([vb],[(g(b1,*o),-1)],0.);row([vb],[(g(neg(b1),*o),1)],0.)
    return sorted(set(C)),len(G)
# ---- word side
def stages(w,A,par):
    n=len(w);h=[((V[c][(A+1)%3]),(V[c][(A+2)%3])) for c in w];lev=[];z=par
    for c in w:
        if h[len(lev)]==(0,0):lev.append(None);z+=V[c][A]
        else:lev.append(z%2)
    hz=[i for i in range(n) if h[i]!=(0,0)]
    return h,lev,hz,(z-par)%2
def price(w,f):
    """returns mean (T,count vector) at argmin, over axes, average over parity. f: array of payments per side (paid twice)"""
    n0=len(w);tot=0.;T=0.;cnt=np.zeros(len(KEYS))
    for A in range(3):
        if not any(c>>1!=A for c in w):continue
        for par in(0,1):
            ww=w
            if stages(w,A,0)[3]:ww=w*2
            h,lev,hz,_=stages(ww,A,par);n=len(ww);m=len(hz)
            ps=[]
            for j in range(m):
                i,i2=hz[j],hz[(j+1)%m];l=(i2-i-1)%n if m>1 else n-1
                Oa,Ob=GR[lev[i]],GR[lev[i2]];ph=np.full((len(Oa),len(Ob)),np.nan);vv=np.full(ph.shape+(2,),-1);pe,ne=ww[(i-1)%n],ww[(i2+1)%n];up=2*A;bl=[(int(pe==up+1),int(ne==up)),(int(pe==up),int(ne==up+1))];vs=V[ww[(i+1)%n]][A]
                for x,o in enumerate(Oa):
                    for y,q in enumerate(Ob):
                        a=P((-h[i][0],-h[i][1]),o);b=P(h[i2],q)
                        if abs(a[0]-b[0])+abs(a[1]-b[1])>1e-9:ph[x,y]=adir(a,b)
                        if l==0:vv[x,y]=[var('H',lev[i],a,b,*bl[0]),var('H',lev[i],a,b,*bl[1])]
                        elif l==1:
                            # above: near end = upper end ; below: near end = lower end
                            up_,dn_=((lev[i2],a,b,0,bl[0][1]),(lev[i],b,a,0,bl[1][0])) if vs>0 else ((lev[i],b,a,0,bl[0][0]),(lev[i2],a,b,0,bl[1][1]))
                            vv[x,y]=[var('T',*up_),var('T',*dn_)]
                ps.append((l,ph,vv,np.where(vv>=0,f[vv],0.).sum(-1)))
            M=[];TT=[]
            for j in range(m):
                l1,p1,v1,c1=ps[j];l2,p2,_,_=ps[(j+1)%m];t=cdf(p1[:,:,None],p2[None]);t=np.maximum(0,np.where(np.isnan(t),0,t)-l1/4-l2/4)
                TT.append(t);M.append(t+c1[:,:,None])
            a,b,_=M[0].shape;S0=a*b;D=np.full((S0,a,b),np.inf);D[np.arange(S0),np.repeat(np.arange(a),b),np.tile(np.arange(b),a)]=0;ptr=[]
            for j in range(m):
                Q=D[:,:,:,None]+M[j][None];k=Q.argmin(axis=1);D=np.take_along_axis(Q,k[:,None],1)[:,0];ptr.append(k)
            R=D.reshape(S0,S0);s=int(np.argmin(np.diag(R)));tot+=R[s,s]/2/len(ww)*1.
            y,z=divmod(s,b)
            for j in range(m-1,-1,-1):
                x=int(ptr[j][s,y,z]);T+=TT[j][x,y,z]/2/len(ww)
                for q in ps[j][2][x,y]:
                    if q>=0:cnt[q]+=1/2/len(ww)
                y,z=x,y
    return tot,T,cnt
def wk(a):return price(*a)
