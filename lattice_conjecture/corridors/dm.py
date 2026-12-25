"""delta-modes: xi+ only; strands choose corridor curves knowing the cut angle d. xi- = mirror words."""
import os,sys,math,time,pickle,itertools
import numpy as np
from corr import cycwords,rot,canon
from core import V,linprog,coo_matrix
from multiprocessing import Pool
GR=eval(os.environ.get('GR','([-3/8,-1/8,1/8,3/8],[-.27,0.,.27])'))
DS=eval(os.environ.get('DS','[.03,-.03,.09,-.09,.15,-.15,.21,-.21]'));nD=len(DS)
SD=[(1,0),(0,1),(-1,0),(0,-1)]
def P(s,o):return (.5*s[0]+(o if s[0]==0 else 0),.5*s[1]+(o if s[1]==0 else 0))
r3=lambda a:(round(a[0],3)+0.,round(a[1],3)+0.)
def neg(p):return (-p[0]+0.,-p[1]+0.)
def an(p,q):return math.atan2(q[1]-p[1],q[0]-p[0])/math.pi
def H(phi,k,d):
    lo=d+k/2;return lo+((phi-lo)%1)
KEYS={};KC={}
def var(kind,par,p,q,fp=0,fq=0):
    """kind Ha,Hb: H chord paying for the neighbour above/below. Tl: T near end q=lower end, chooses low; Th: near end q = upper end, chooses high. par=parity of near level"""
    a=(kind,par,p,q,fp,fq);v=KC.get(a)
    if v is not None:return v
    p_,q_=r3(p),r3(q);c=[(p_,q_,fp,fq),(neg(p_),neg(q_),fp,fq)]
    if kind[0]=='H':c+=[(q_,p_,fq,fp),(neg(q_),neg(p_),fq,fp)]
    v=KC[a]=KEYS.setdefault((kind,par)+min(c),len(KEYS));return v
def cross(a,b,c,d):
    o=lambda p,q,r:(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    return o(a,b,c)*o(a,b,d)<0 and o(c,d,a)*o(c,d,b)<0
def build():
    G={}
    def g(low,s,oL,oU):                                    # lower strand parity low; moving direction s ; absolute offsets
        if s in((-1,0),(0,-1)):s=neg(s);oL,oU=-oL,-oU;s=(int(s[0]),int(s[1]))
        return G.setdefault((low,s,round(oL,3)+0.,round(oU,3)+0.),len(G))
    R={}
    def row(a,b,gi,go,c):                                  # f_a+f_b+g_in-g_out>=c   (index -1 = absent)
        k=(a,b,gi,go);R[k]=tuple(c)
    Z=(0,)*nD;F2=[(0,0),(0,1),(1,0),(1,1)];sides=[(a,b) for a in SD for b in SD if a!=b]
    for low in(0,1):
        GL,GU=GR[low],GR[1-low]
        for a0,a1 in sides:
            for b0,b1 in sides:
                if a0==b1 or a1==b0:continue
                for x0 in GL:
                    for x1 in GL:
                        pa,qa=P(a0,x0),P(a1,x1);fa_=an(pa,qa)
                        for y0 in GU:
                            for y1 in GU:
                                pb,qb=P(b0,y0),P(b1,y1);cr=cross(pa,qa,pb,qb);c=Z
                                if cr:fb_=an(pb,qb);c=tuple(int(H(fa_,low,d)>H(fb_,low+1,d)) for d in DS)
                                gi=g(low,neg(a0) and (-a0[0],-a0[1]),x0,y0) if a0==b0 else -1
                                go=g(low,a1,x1,y1) if a1==b1 else -1
                                if gi<0 and go<0 and not any(c):continue
                                for fa in F2:
                                    if a0==b0 and fa[0] or a1==b1 and fa[1]:continue
                                    for fb in F2:
                                        if a0==b0 and fb[0] or a1==b1 and fb[1]:continue
                                        row(var('Ha',low,pa,qa,*fa),var('Hb',1-low,pb,qb,*fb),gi,go,c)
        # T pieces: levels k,k+1 (k parity low) ; low option against H strand at k-1 (parity 1-low), near end = lower end a1
        for a0,a1 in sides:
            for b0,b1 in sides:
                if a1==b0:continue
                for x0 in GR[1-low]:
                    for x1 in GR[low]:
                        pa,qa=P(a0,x0),P(a1,x1);ft=an(pa,qa)
                        for y0 in GR[1-low]:
                            for y1 in GR[1-low]:
                                pb,qb=P(b0,y0),P(b1,y1);cr=cross(pa,qa,pb,qb);fb_=an(pb,qb);sh=a1==b1
                                cl=ch=Z
                                if cr:
                                    cl=tuple(int(H(ft,low,d)<H(fb_,low-1,d)) for d in DS)          # low option, B at level low-1
                                if sh or any(cl):
                                    for fa in(0,1):
                                        for fb in F2:
                                            if sh and(fa or fb[1]):continue
                                            a,b=var('Tl',low,pa,qa,0,fa),var('Ha',1-low,pb,qb,*fb)
                                            if sh:
                                                row(a,b,-1,g(1-low,a1,y1,x1),cl);row(a,b,g(1-low,(-a1[0],-a1[1]),y1,x1),-1,cl)
                                            else:row(a,b,-1,-1,cl)
                                # high option: T between levels k-1 (parity 1-low) and k (parity low); near end = upper end a1 at level parity low; B at level k+1
                                if cr:
                                    base=low-1                                                       # lower level of T
                                    ch=tuple(int(hi(ft,base,d)>H(fb_,low+1,d)) for d in DS)
                                if sh or any(ch):
                                    for fa in(0,1):
                                        for fb in F2:
                                            if sh and(fa or fb[1]):continue
                                            a,b=var('Th',low,pa,qa,0,fa),var('Hb',1-low,pb,qb,*fb)
                                            if sh:
                                                row(a,b,-1,g(low,a1,x1,y1),ch);row(a,b,g(low,(-a1[0],-a1[1]),x1,y1),-1,ch)
                                            else:row(a,b,-1,-1,ch)
        # lone strand in the cell, partner ends at the shared side
        for b0,b1 in sides:
            for me in(0,1):                                 # me=0: the lone strand is the lower one
                pr=low if me==0 else 1-low
                for y0 in GR[pr]:
                    for y1 in GR[pr]:
                        for f0 in(0,1):
                            v=var('Ha' if me==0 else 'Hb',pr,P(b0,y0),P(b1,y1),f0,0)
                            for x in GR[1-pr]:
                                o=(y1,x) if me==0 else (x,y1)
                                row(v,-1,-1,g(low,b1,*o),Z);row(v,-1,g(low,(-b1[0],-b1[1]),*o),-1,Z)
    K=np.array(list(R.keys()));C=np.array(list(R.values()),float);return K,C,len(G)
def lowh(phi,k,d):                                          # heights of a T piece between k and k+1: value in [d+k/2, +1)
    return H(phi,k,d)
def hi(phi,k,d):return H(phi,k,d)+1
# --- word price for all modes at once
def lister(w,A,par,d_i,f,sense,ch):
    """pieces as arrays"""
def prep(w,A,par):
    n=len(w);h=[((V[c][(A+1)%3]),(V[c][(A+2)%3])) for c in w];lev=[];z=par
    for c in w:
        lev.append(z);z+=V[c][A]
    hz=[i for i in range(n) if h[i]!=(0,0)];up=2*A;m=len(hz);ps=[];lift=[]
    for j in range(m):
        i,i2=hz[j],hz[(j+1)%m];l=(i2-i-1)%n if m>1 else n-1
        k=lev[i];k2=k+sum(V[w[(i+q)%n]][A] for q in range(1,l+1));Oa,Ob=GR[k%2],GR[k2%2]
        pe,ne=w[(i-1)%n],w[(i2+1)%n];bl=[(int(pe==up+1),int(ne==up)),(int(pe==up),int(ne==up+1))]
        s0=(-h[i][0],-h[i][1]);s1=h[i2];L=[]
        for x,o in enumerate(Oa):
            for y,q in enumerate(Ob):
                a,b=P(s0,o),P(s1,q)
                if l==0:L.append((x,y,an(a,b),'H',k,var('Ha',k%2,a,b,*bl[0]),var('Hb',k%2,a,b,*bl[1]),0))
                elif l==1:
                    kl=min(k,k2);ang=an(a,b)
                    lo_=('Tl',kl%2)+((a,b,0,bl[1][1]) if k2==kl else (b,a,0,bl[1][0]))
                    hi_=('Th',(kl+1)%2)+((a,b,0,bl[0][1]) if k2==kl+1 else (b,a,0,bl[0][0]))
                    L.append((x,y,ang,'L',kl,var(*lo_),-1,0));L.append((x,y,ang,'h',kl,var(*hi_),-1,0))
                else:
                    kl=min(k,k2)
                    if s0==s1:
                        t=(-s0[1],s0[0])                    # direction along the side, +-
                        for sg in(1,-1):
                            # moving out through the side: entering moving direction h[i]=-s0 ; turning left (sg=+1) by 1 passes direction rot(h[i])
                            dirv=(-h[i][1]*sg,h[i][0]*sg);disp=(b[0]-a[0])*dirv[0]+(b[1]-a[1])*dirv[1]
                            if disp>-1e-9:
                                for e in range(l-1):L.append((x,y,an((0,0),dirv),'V',kl+1+2*0+e,-1,-1,sg))
                    else:
                        for e in range(l-1):L.append((x,y,an(a,b),'V',kl+1+e,-1,-1,0))
        ps.append(L)
    return ps,z-par
def tdiff(a,b):
    t=(b[None,:]-a[:,None])%2;return np.where(t>1,t-2,t)
_PC={}
def compiled(w,A,par,sense):
    k=(w,A,par,sense)
    if k in _PC:return _PC[k]
    ps,net=prep(w,A,par);out=[]
    for L in ps:
        L=[q for q in L if q[7] in(0,sense)]
        x=np.array([q[0] for q in L]);y=np.array([q[1] for q in L]);ph=np.array([q[2] for q in L]);v1=np.array([q[5] for q in L]);v2=np.array([q[6] for q in L])
        hs=np.array([[ (H(q[2],q[4],d) if q[3] in 'HL' else H(q[2],q[4],d) if q[3]=='V' else H(q[2],q[4],d)+1) for q in L] for d in DS])
        mid=np.zeros((nD,len(L)),bool)
        for a,q in enumerate(L):
            if q[3]=='L':                                    # value in the safe half: no payment
                for i,d in enumerate(DS):mid[i,a]=hs[i,a]>=d+q[4]/2+.5
            if q[3]=='h':
                for i,d in enumerate(DS):
                    if hs[i,a]>=d+q[4]/2+1.5:mid[i,a]=True;hs[i,a]=1e3        # not useful / not allowed
        out.append((x,y,ph,v1,v2,hs,mid))
    J=[]
    for j in range(len(out)):
        a=out[j];b=out[(j+1)%len(out)];t=tdiff(a[2],b[2]);bad=a[1][:,None]!=b[0][None]
        D=b[5][:,None,:]-a[5][:,:,None]
        if j==len(out)-1:D=D+net/2
        M=.5*np.abs(D-t[None]);M=np.where(bad[None],1e6,M);J.append(M.astype(np.float32))
    _PC[k]=(out,J);return _PC[k]
def price(w,f,nK):
    """f[mode][var]. returns per mode total mean and count vectors (both parities, senses averaged, 3 axes)"""
    n0=len(w);tot=np.zeros(nD);cn=np.zeros((nD,nK),np.float32)
    for A in range(3):
        if all(c>>1==A for c in w):tot+=.25;continue
        rev=False;h=[c>>1!=A for c in w]
        hz=[i for i in range(n0) if h[i]]
        for j in range(len(hz)):
            if len(hz)>0 and w[hz[j]]==w[hz[(j+1)%len(hz)]]^1:rev=True
        for sense in((1,-1) if rev else(1,)):
            for par in(0,1):
                odd=sum(V[c][A] for c in w)%2;ww=w*2 if odd else w
                if odd and par:continue
                wt=(1/2 if not odd else 1)/(2 if rev else 1)/len(ww)
                out,J=compiled(ww,A,par,sense)
                pay=[]
                for x,y,ph,v1,v2,hs,mid in out:
                    c=np.where(v1>=0,f[:,v1],0)+np.where(v2>=0,f[:,v2],0);pay.append(np.where(mid,0,c))
                m=len(out);n1=len(out[0][0])
                D=np.full((nD,n1,n1),1e6,np.float32);D[:,range(n1),range(n1)]=0;ptr=[]
                for j in range(m):
                    M=J[j]+pay[j][:,:,None]                 # mode,a,b
                    Q=D[:,:,:,None]+M[:,None];k=Q.argmin(2);D=np.take_along_axis(Q,k[:,:,None],2)[:,:,0].astype(np.float32);ptr.append(k)
                for i in range(nD):
                    dg=np.diagonal(D[i]);s=int(np.argmin(dg));tot[i]+=float(dg[s])*wt;b=s
                    for j in range(m-1,-1,-1):
                        a=int(ptr[j][i,s,b]);x,y,ph,v1,v2,hs,mid=out[j]
                        if not mid[i,a]:
                            if v1[a]>=0:cn[i,v1[a]]+=wt
                            if v2[a]>=0:cn[i,v2[a]]+=wt
                        b=a
    return tot,cn
def mirror(w):return tuple(c^1 if c<2 else c for c in w)
def wk(a):
    w,nK=a;t1,c1=price(w,FF,nK);t2,c2=price(mirror(w),FF,nK);return t1+t2,c1+c2
FF=None
def setf(f):
    global FF;FF=f
