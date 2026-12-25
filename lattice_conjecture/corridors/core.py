import itertools,sys,numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
src=open(''+__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../arc_index/check_words.py').read().rsplit('\nmain()',1)[0];exec(src)
def boxbad(w):
    """subword with end points at distance 1, inside a 1x1xm (or thinner) box, not a single edge"""
    n=len(w);p=[(0,0,0)]
    for c in w:p.append(add(p[-1],V[c]))
    for i in range(n+1):
        for j in range(i+3,n+1,2):
            if sum(abs(p[i][k]-p[j][k]) for k in range(3))==1:
                ext=sorted(max(q[k] for q in p[i:j+1])-min(q[k] for q in p[i:j+1]) for k in range(3))
                if ext[1]<=1:return True
    return False
def words(n,box=True):
    W=[()]
    for _ in range(n):W=[w+(c,) for w in W for c in range(6) if allowed(w+(c,)[-n:]) and not(box and boxbad(w+(c,)))]
    return W
class G:
    def __init__(s,n,box=True):
        s.E=words(n,box);s.W=sorted({e[:-1] for e in s.E}|{e[1:] for e in s.E});ix={w:i for i,w in enumerate(s.W)}
        s.u=np.array([ix[e[:-1]] for e in s.E]);s.v=np.array([ix[e[1:]] for e in s.E])
    def lp(s,costs):
        """min over convex mixes of costs of max mean; costs list of arrays over arcs"""
        n=len(s.W);k=len(costs);m=len(s.E);r=np.arange(m)
        R=np.concatenate([r]*k+[r,r,r]);C=np.concatenate([np.full(m,j) for j in range(k)]+[k+s.u,k+s.v,np.full(m,k+n)])
        X=np.concatenate([np.asarray(c,float) for c in costs]+[np.ones(m),-np.ones(m),-np.ones(m)])
        A=coo_matrix((X,(R,C)),shape=(m,k+n+1)).tocsr()
        Q=linprog([0]*(k+n)+[1],A_ub=A,b_ub=np.zeros(m),A_eq=coo_matrix(([1.]*k,([0]*k,range(k))),shape=(1,k+n+1)).tocsr(),b_eq=[1],bounds=[(0,None)]*k+[(0,None)]*n+[(None,None)],method='highs')
        assert Q.status==0,Q.message
        return Q.fun,Q.x[:k],-Q.ineqlin.marginals
    def cyc(s,fl):
        """a cycle in the support of the dual flow, following largest arcs"""
        out={}
        for i in np.argsort(fl):
            if fl[i]>1e-9:out[s.u[i]]=i
        y=s.u[int(np.argmax(fl))];seen={};path=[]
        while y in out and y not in seen:seen[y]=len(path);path.append(out[y]);y=s.v[out[y]]
        return ''.join('ewnsud'[s.E[i][0]] for i in path[seen.get(y,0):])

def best_cycle(g,c,eps=1e-6):
    """max mean cycle by Howard policy iteration (max over arcs out of u)"""
    n=len(g.W);c=np.asarray(c,float)
    order=np.lexsort((-c,g.u));pol=np.full(n,-1)
    for i in order[::-1]:pol[g.u[i]]=i
    val=np.full(n,-9.);h=np.zeros(n)
    for it in range(300):
        nxt=np.where(pol>=0,g.v[pol],-1);state=np.zeros(n,int);eta=np.full(n,-9.);bias=np.zeros(n);best=(-9,None)
        for s in range(n):
            path=[];x=s
            while x>=0 and state[x]==0:state[x]=1;path.append(x);x=nxt[x]
            if x>=0 and state[x]==1:
                k=path.index(x);cy=path[k:];m=c[pol[cy]].mean();eta[x]=m;bias[x]=0
                if m>best[0]:best=(m,[pol[y] for y in cy])
                b=0.
                for y in cy[:0:-1]:
                    b=c[pol[y]]-m+bias[nxt[y]];eta[y]=m;bias[y]=b
                for y in cy:state[y]=2
                path=path[:k]
            for y in path[::-1]:
                z=nxt[y]
                if z>=0:eta[y]=eta[z];bias[y]=c[pol[y]]-eta[z]+bias[z]
                state[y]=2
        q=eta[g.v]
        bu=np.full(n,-9.);np.maximum.at(bu,g.u,q);imp=bu>eta+1e-10
        cand=q>=bu[g.u]-1e-10
        w=np.where(cand,c-q+bias[g.v],-1e9)
        bw=np.full(n,-1e9);np.maximum.at(bw,g.u,w);imp2=imp|(bw>bias+1e-9)
        if not imp2.any():break
        for i in np.where(cand&(w>=bw[g.u]-1e-12)&imp2[g.u])[0]:pol[g.u[i]]=i
    return best[0],''.join('ewnsud'[g.E[i][0]] for i in best[1])
