import cell_lp as e1,sys
from cell_lp import *
from collections import Counter,defaultdict
def dual(x,show=14):
    g,Q,A1,A2,rows,m=e1.LAST;y=-Q.ineqlin.marginals;fl=y[:m].copy();out=defaultdict(list)
    for i in np.where(fl>1e-7)[0]:out[g.u[i]].append(i)
    cyc=Counter()
    for _ in range(400):
        best=[i for i in np.where(fl>1e-6)[0]]
        if not best:break
        i=max(best,key=lambda i:fl[i]);u=g.u[i];seen={};path=[]
        while u not in seen:
            seen[u]=len(path);c=[j for j in out[u] if fl[j]>1e-9]
            if not c:path=None;break
            j=max(c,key=lambda j:fl[j]);path.append(j);u=g.v[j]
        if path is None:fl[i]=0;continue
        cy=path[seen[u]:];f=min(fl[j] for j in cy)
        for j in cy:fl[j]-=f
        s=[g.E[j][0] for j in cy];n=len(s);b=None
        for r in range(n):
            t=s[r:]+s[:r]
            for z in(t,[c^1 for c in t[::-1]]):
                mp={};k=[]
                for c in z:
                    if c>>1 not in mp:mp[c>>1]=(len(mp),c&1)
                    a,o=mp[c>>1];k.append('ewnsud'[2*a+((c&1)^o)])
                k=''.join(k)
                if b is None or k<b:b=k
        cyc[b]+=f*n
    for k,v in cyc.most_common(show):print('  %-14s %.4f'%(k,v))
if __name__=='__main__':
    x=run(6,2);dual(x)
    g,Q,A1,A2,rows,m=e1.LAST;y=-Q.ineqlin.marginals[m:]
    inv={v:''.join('ewnsud'[c] for c in k) for k,v in CL.items()}
    for i in np.argsort(-y)[:16]:print('  %.4f chain %d side %d'%(y[i],rows[i][0],rows[i][1]),[inv[c] for c in rows[i][2]])
