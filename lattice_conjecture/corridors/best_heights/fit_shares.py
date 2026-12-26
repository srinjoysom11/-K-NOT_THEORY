"""fit shares: python3 fit_shares.py poolfile RC outtable. min lambda s.t. every strand: joints + shares <= lambda*3L/4"""
import sys,subprocess,os,numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
F,RC,O=sys.argv[1:4];env=dict(os.environ,RC=RC);env.pop('TABLE',None)
o=subprocess.run(['./strand_shares','data'],stdin=open(F),capture_output=True,text=True,env=env).stdout.split('\n');i=0;V={};R={};sg0=0
while i<len(o):
    if not o[i].startswith('P'):i+=1;continue
    t=o[i].split(None,3);m,k=int(t[1]),int(t[2]);x=list(map(float,o[i+1].split()));rows=[[x[2*c+1],{}] for c in range(m)]
    for l in o[i+2:i+2+k]:
        a,b,c,key,s=l.split();a,b,c,s=int(a),int(b),float(c),int(s)
        if s==0:rows[a][0]+=c/2;rows[b][0]+=c/2;continue
        v=V.setdefault(key,len(V))
        for st,sn in((a,s),(b,-s)):   # share of st: h if sn>0 else 1-h
            d=rows[st][1]
            if sn>0:d[v]=d.get(v,0)+c
            else:rows[st][0]+=c;d[v]=d.get(v,0)-c
    for c in range(m):
        if sum(map(abs,rows[c][1].values()))+rows[c][0]>.6*.75*x[2*c]:
            L=.75*x[2*c];q=(round(rows[c][0]/L,6),tuple(sorted((v,round(w/L,6)) for v,w in rows[c][1].items() if abs(w)>1e-9)));R.setdefault(q,t[3])
    i+=2+k
Q=list(R);n=len(V);I=[];J=[];X=[];B=[]
for r,(c,d) in enumerate(Q):
    for v,w in d:I.append(r);J.append(v);X.append(w)
    I.append(r);J.append(n);X.append(-1.);B.append(-c)
r=len(Q)                                                 # deviation from 1/2, small weight
for v in range(n):
    for s in(1,-1):I+=[r,r];J+=[v,n+1+v];X+=[s,-1.];B.append(s*.5);r+=1
ob=np.r_[np.zeros(n),1,np.full(n,1e-3/max(n,1))]
S=linprog(ob,A_ub=csr_matrix((X,(I,J)),shape=(r,2*n+1)),b_ub=B,bounds=[(0,1)]*n+[(0,None)]+[(0,1)]*n,method='highs');assert S.status==0
y=-S.ineqlin.marginals[:len(Q)];print('RC',RC,'classes',n,'strand rows',len(Q),'LAMBDA/(3/4) %.5f'%S.x[n],'shares moved',sum(abs(S.x[:n]-.5)>1e-6))
for k in np.argsort(-y)[:6]:
    if y[k]>1e-6:print('  %.4f'%y[k],R[Q[k]][:130])
with open(O,'w') as f:
    for k,v in V.items():
        if abs(S.x[v]-.5)>1e-7:f.write('%s %.7f\n'%(k,S.x[v]))
