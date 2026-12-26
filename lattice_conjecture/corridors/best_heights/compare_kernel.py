import re,subprocess
from concurrent.futures import ThreadPoolExecutor
L=[];pk=[]
for f,q in(('ar0','aq.00'),('ar1','aq.01')):
    r=[m for l in open(f) if (m:=re.match(r'E (\d+) allowed (\S+) .*?: \[([^\]]*)\]',l))]
    L+=[(int(m[1]),[float(x)/float(m[2]) for x in m[3].split(',')]) for m in r];pk+=[l.strip() for l in open(q)][:len(r)]
def go(a):
    o=[]
    for d in('0','0.5'):
        s=subprocess.run(['./heights_kernel',d,'8','100000','1'],input=a+'\n',capture_output=True,text=True);t=s.stdout.split();o.append((None,0,s.stderr) if t[0]=='none' else (float(t[0]),int(t[2]),s.stderr))
    return o
with ThreadPoolExecutor(3) as ex:R=list(ex.map(go,pk))
print(len(pk),'packings; none:',sum(r[1][0] is None for r in R),'drift warnings',sum('drift' in x[2] for r in R for x in r))
print('edge count mismatch (doubling ratios):',{l[0]/r[1][1] for r,l in zip(R,L) if r[1][1]})
for q,nm in((0,'delta 0'),(1,'delta 1/2')):
    D=[(round(r[q][0]-l[1][q],4),p[:70]) for r,l,p in zip(R,L,pk) if r[q][0] is not None]
    ev=[d for d in D if all(int(x)%2==0 for x in d[1].split()[:3])]
    for n,X in(('all',D),('even cells',ev)):print(nm,n,len(X),'equal',sum(abs(d[0])<1e-3 for d in X),'better',sum(d[0]<-1e-3 for d in X),'worse',sum(d[0]>1e-3 for d in X),'| best',min(X)if X else'','| worst',max(X)if X else'')
    v=sorted((r[q][0] for r in R if r[q][0] is not None),reverse=True);print('   native cost/allowed top',v[:5])
