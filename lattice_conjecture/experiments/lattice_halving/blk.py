from mu import *
def cyc(q):
    x=['ewnsud'.index(c) for c in q];n=len(x);ws=[tuple(x[(i+j)%n] for j in range(6)) for i in range(n)]
    p=(0,0,0);seen={p};ok=True
    for c in x*6:
        p=add(p,V[c]);ok&=p not in seen;seen.add(p)
    S=sum(w[2]==w[3] for w in ws);h=sum(w[2]==w[3] and w[1]^1==w[4] for w in ws)
    H=sum(total(w,F(1,2)) for w in ws)/n;Ax=F(2*n-S,6*n)
    T=H-(F(S)+F(h,4))/6/n
    print(q,'open self-avoiding',ok,'| halved',H,round(float(1/H),3),'| halved, straight free',T,round(float(1/T),3),'| axis',Ax,round(float(1/Ax),3))
for q in('uwsdes','dseendwssednwwsdennw','wsdeeuswddesuwwdseuu','wddeeuuw','e'):cyc(q)
