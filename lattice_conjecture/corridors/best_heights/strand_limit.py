"""LP bound for the contacts of one periodic strand. All neighbour configurations, periodic or not, are covered (average over shifts)."""
import sys,os,subprocess,numpy as np,time
from collections import defaultdict
from scipy.sparse import csr_matrix
import highspy
V=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1));Lt='ewnsud'
ST=[(1<<a)|(1<<b) for a in range(6) for b in range(a)]
def lpsolve(ob,I,K,X,lo,up,n):  # max ob x, x>=0
    A=csr_matrix((X,(I,K)),shape=(len(up),n)).tocsc();h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
    m=highspy.HighsLp();m.num_col_=n;m.num_row_=len(up);m.col_cost_=-np.asarray(ob);m.col_lower_=np.zeros(n);m.col_upper_=np.ones(n);m.row_lower_=np.asarray(lo);m.row_upper_=np.asarray(up);m.a_matrix_.format_=highspy.MatrixFormat.kColwise;m.a_matrix_.start_=A.indptr;m.a_matrix_.index_=A.indices;m.a_matrix_.value_=A.data
    h.passModel(m);h.run();return np.array(h.getSolution().col_value),-h.getInfo().objective_function_value
class Bin:
    def __init__(s,tab):s.p=subprocess.Popen(['./strand_limit','I'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,env=dict(os.environ,RULE=tab) if tab else dict(os.environ))
    def ask(s,q):
        s.p.stdin.write(q+'\n');s.p.stdin.flush();o=[]
        while 1:
            l=s.p.stdout.readline().rstrip()
            if l=='end':return o
            if not l and s.p.poll() is not None:raise RuntimeError(q)
            o.append(l)
def bound(b,w,want=False):
    o=b.ask(w);tj=float(o[0].split()[2]);js=[l for l in o[1:] if l[0]!='p'];P=[]
    for l in o:
        if l[0]=='p':
            t=l.split();P.append((int(t[1]),int(t[2]),int(t[3]),float(t[4]),[tuple(map(int,t[5+4*q:9+4*q])) for q in range(5)]))
    n=len(w);pos=[(0,0,0)]
    for c in w:pos.append(tuple(a+b_ for a,b_ in zip(pos[-1],V[Lt.index(c)])))
    D=pos[-1]
    ax=max(range(3),key=lambda q:abs(D[q]))
    def red(p):
        k=p[ax]//D[ax];return tuple(p[q]-k*D[q] for q in range(3))
    on={red(p) for p in pos}
    pts={};nv=len(P);ob=[p[3] for p in P];I=[];K=[];X=[];lo=[];up=[]
    def row(d,l,u):
        i=len(up)
        for k,v in d.items():I.append(i);K.append(k);X.append(v)
        lo.append(l);up.append(u)
    def pt(p):
        nonlocal nv
        if p not in pts:pts[p]=nv;nv+=15;ob.extend([0]*15)
        return pts[p]
    G=defaultdict(dict)
    for j,(i,c,k,v,q) in enumerate(P):
        for x,y,z,m in q:
            r=red((x+pos[i][0],y+pos[i][1],z+pos[i][2]));full=m&64
            if full:G[i,c,(x,y,z),'s',m&63][j]=1.;pt(r)
            else:G[i,c,(x,y,z),'e',m&63][j]=1.;pt(r)
    for (i,c,p,kd,m),d in G.items():
        r=red(tuple(p[q]+pos[i][q] for q in range(3)));a=pts[r];d=dict(d)
        if kd=='s':d[a+ST.index(m)]=-1.
        else:
            # same edge known through complete states of this contact at this point also uses up y
            for (i2,c2,p2,k2,m2),d2 in ((g,G[g]) for g in list(G) if g[0]==i and g[1]==c and g[2]==p and g[3]=='s'and g[4]&m):
                for j in d2:d[j]=1.
            for s,x in enumerate(ST):
                if x&m:d[a+s]=-1.
        row(d,-np.inf,0.)
    for p,a in pts.items():
        row({a+s:1. for s in range(15)},-np.inf,1.)
        for e in range(6):
            q=red(tuple(p[k]+V[e][k] for k in range(3)))
            if q in on:
                row({a+s:1. for s,x in enumerate(ST) if x>>e&1},0.,0.)
            elif q in pts and e%2==0:
                d=defaultdict(float)
                for s,x in enumerate(ST):
                    if x>>e&1:d[a+s]+=1
                    if x>>(e^1)&1:d[pts[q]+s]-=1
                row(d,0.,0.)
    x,v=lpsolve(ob,I,K,X,lo,up,nv);m=.75*n;res=(tj+v)/m
    if not want:b.p.stdin.write('q\n')
    if not want:return res,tj/m,len(P),x,P
    pc=[(x[j],b.ask('f %d %d %d'%P[j][:3])) for j in np.nonzero(x[:len(P)]>1e-6)[0]]
    b.p.stdin.write('q\n');return res,tj/m,js,pc
if __name__=='__main__':
    b=Bin(sys.argv[1] if sys.argv[1]!='-' else None)
    for w in sys.stdin.read().split():
        t=time.time();r,j,n,x,P=bound(b,w);print(w,'%.6f joints %.4f pieces %d fractional %d %.1fs'%(r,j,n,((x[:n]>1e-6)&(x[:n]<1-1e-6)).sum(),time.time()-t),flush=True)
