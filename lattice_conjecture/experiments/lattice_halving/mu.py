import pay as PM
from pay import *
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def cost(a,b,c,A,mu):
    (pa,ra),(pb,rb),(pc,rc)=view(a,A),view(b,A),view(c,A);va,vb,vc=pa==(0,0),pb==(0,0),pc==(0,0);h=mu/2
    if not vb:return F(0) if va else max(h*abs(ra+rb),F(turn(pa,pb),4))
    if not va and not vc:return max(h*abs(ra+2*rb+rc),F(turn(pa,pc),4))
    s=sgn(rb);return h*(2*abs(rb)+(0 if va else s*ra)+(0 if vc else s*rc))
def total(w,mu):
    a,b,c=(add(V[w[i]],V[w[i+1]]) for i in(0,2,4));t=sum(cost(a,b,c,A_,mu) for A_ in range(3))
    s=w[2]==w[3];hk=s and w[1]^1==w[4]
    return (t+(4*(1-mu)/2 if s else 0)+((1-mu)/2 if hk else 0))/6
E_=PM.A
MU=[F(1,2)+F(k,24) for k in range(0,13)]
AL=[[total(w,m) for w in E_] for m in MU]+[[F(2-int(w[2]==w[3]),6) for w in E_]]
def lp(cols):
    # min t : sum_k q_k al_k(e) + d(u)-d(v) <= t, q>=0 sum 1
    n=len(W);k=len(cols);m=len(E_);r=[];c_=[];x=[]
    for j,cl in enumerate(cols):
        r+=range(m);c_+=[j]*m;x+=[float(AL[cl][i]) for i in range(m)]
    r+=list(range(m))*2;c_+=[k+int(q) for q in u]+[k+int(q) for q in v];x+=[1.]*m+[-1.]*m
    r+=range(m);c_+=[k+n]*m;x+=[-1.]*m
    R=linprog([0]*(k+n)+[1],A_ub=coo_matrix((x,(r,c_)),shape=(m,k+n+1)).tocsr(),b_ub=[0]*m,A_eq=coo_matrix(([1.]*k,([0]*k,range(k))),shape=(1,k+n+1)).tocsr(),b_eq=[1],bounds=[(0,None)]*k+[(None,None)]*n+[(None,None)],method='highs')
    return R.fun,R.x[:k]
if __name__=='__main__':
    for j,m in enumerate(MU):
        a,q=lp([j,len(MU)]);b,_=lp([j]);print('mu',m,'alone',round(1/b,4),'with axis',round(1/a,5),q.round(4),flush=True)
    a,q=lp(list(range(len(AL))));print('all mixed',1/a,q.round(4))
