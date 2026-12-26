import numpy as np, itertools
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
D=dict(e=(0,1),w=(0,-1),n=(1,1),s=(1,-1),u=(2,1),d=(2,-1))
def sticks(w,ax):
    """horizontal sticks w.r.t. axis ax: list of dict(type 0/1, level, line, lo, hi, dirsign)"""
    st=[D[c] for c in w]; n=len(st); h,k=[(1,2),(2,0),(0,1)][ax]   # right-handed (h,k,ax)
    r=next(i for i in range(n) if st[i][0]!=st[i-1][0]); st=st[r:]+st[:r]
    p=[0,0,0]; out=[]; 
    for i,(a,s) in enumerate(st):
        q=p[:]; q[a]+=s
        if a!=ax:
            t=0 if a==h else 1
            if out and not brk and out[-1]['t']==t: out[-1]['q']=q
            else: out.append(dict(t=t,s=s,p=p,q=q,z=p[ax]))
            brk=False
        else: brk=True
        if i==0 and a==ax: brk=True
        p=q
    for o in out:
        c=h if o['t']==0 else k; e=k if o['t']==0 else h
        o['lo'],o['hi']=sorted((o['p'][c],o['q'][c])); o['line']=o['p'][e]
    return out
def solve(S,sgnU):
    """min over H+,H- ; returns cost"""
    m=len(S); tau=[]
    for j in range(m):
        a,b=S[j],S[(j+1)%m]
        if a['t']==b['t']: tau.append(0 if a['s']==b['s'] else sgnU.get(j,1))
        else: # left turn=+1/2
            tau.append(.5*(a['s']*b['s'] if a['t']==0 else -a['s']*b['s']))
    cons=set()
    for i in range(m):
        for j in range(m):
            a,b=S[i],S[j]
            if a['t']==0 and b['t']==1 and a['z']!=b['z'] and a['lo']<=b['line']<=a['hi'] and b['lo']<=a['line']<=b['hi']:
                cons.add((i,j) if a['z']<b['z'] else (j,i))
    tot=0; off=[.5*o['t'] for o in S]; sol=[]
    for sg in (1,-1):
        # H=off+n ; min 1/2 sum |H_{j+1}-H_j - sg*tau|
        R=[];C=[];V=[];B=[]; r=0
        def add(cs,b):
            nonlocal r
            for c,v in cs: R.append(r);C.append(c);V.append(v)
            B.append(b); r+=1
        for j in range(m):
            k=(j+1)%m; c0=off[k]-off[j]-sg*tau[j]
            if k==j: add([(m+j,-1)],-abs(c0)); continue
            add([(k,1),(j,-1),(m+j,-1)],-c0); add([(k,-1),(j,1),(m+j,-1)],c0)
        for (i,j) in cons: add([(i,1),(j,-1)],off[j]-off[i]-.5)
        A=coo_matrix((V,(R,C)),shape=(r,2*m))
        res=linprog([0]*m+[.5]*m,A_ub=A.tocsr(),b_ub=B,bounds=[(None,None)]*m+[(0,None)]*m,method='highs-ds')
        assert res.status==0,res.message
        tot+=res.fun; sol.append(res.x[:m])
    return tot
def W(w,ax):
    S=sticks(w,ax); m=len(S)
    if m<2: return None
    U=[j for j in range(m) if S[j]['t']==S[(j+1)%m]['t'] and S[j]['s']!=S[(j+1)%m]['s']]
    sg={j:1 for j in U}; best=solve(S,sg); imp=True
    while imp:
        imp=False
        for j in U:
            sg[j]*=-1; c=solve(S,sg)
            if c<best-1e-9: best=c; imp=True
            else: sg[j]*=-1
    return best
if __name__=='__main__':
    import csv,sys
    words={r['knot']:r['direction_word'] for r in csv.DictReader(open('../sc.csv'))}
    inv={r['knot']:int(r['arc_index']) for r in csv.DictReader(open('../inv.csv')) if r['arc_index']}
    viol=[];contra=[];tight=0;rows=[]
    for k,w in list(words.items())[:int(sys.argv[1])]:
        if k not in inv: continue
        ws=[W(w,a) for a in range(3)]; a=inv[k]; L=len(w)
        rows.append((k,L,a,ws)); 
        if min(ws)<a-1e-9: contra.append((k,a,ws))
        if sum(ws)>.75*L-3+1e-9: viol.append((k,L,ws))
        tight+=min(ws)<a+1e-9
    for r in rows[:14]: print(r)
    print('n',len(rows),'contradictions',contra[:9],len(contra)); print('sum W > 3L/4-3:',len(viol),viol[:5]); print('W=alpha for',tight)
    print('max of min W -(L/4-1)',max(min(r[3])-(r[1]/4-1) for r in rows))
