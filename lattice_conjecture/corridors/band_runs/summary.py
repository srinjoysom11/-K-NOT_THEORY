"""Summary of one batch. arg: folder. Every word with excess above 0 is checked again with the exact Python cost (at most 40 words)."""
import sys,glob,os,subprocess
from collections import defaultdict
K=[];U=[];N=defaultdict(list);S=[];Bv=[];fl=glob.glob(sys.argv[1]+'/*.txt')
for f in fl:
    for l in open(f):
        t=l.split()
        if t[0]=='K':K.append((float(t[3]),t[1],int(t[2]),int(t[4]),t[5],int(t[7])))
        elif t[0]=='U':U.append((float(t[3]),t[1],int(t[2]),int(t[2]),t[4],0))
        elif t[0]=='N':
            for q in t[3:]:a,b=q.split(':');N[int(a)-int(t[2])].append((float(b),t[1]))
        elif t[0]=='B':Bv.append((float(t[2]),t[1],int(t[3]),t[4]))
        elif t[0]=='SKIP':S.append(l.strip())
print('batch',sys.argv[1],'files',len(fl),'knots',len(K),'skipped',len(S),'knots without any move',[k[1] for k in K if k[5]==0])
def show(n,X):
    X.sort(reverse=True);print(n,': above 0:',sum(x[0]>0 for x in X),' equal 0:',sum(x[0]==0 for x in X),' of',len(X))
    for x in X[:30]:print('  %.4f %s L0 %d L %d %s'%x[:5])
if U:show('TOP (updown)',U)
show('K (max: largest; min and updown: smallest reached)',K)
print('by length minus stored length: number, largest, knot');[print('  +%d %d %.4f %s'%(d,len(v),*max(v))) for d,v in sorted(N.items())]
Bv.sort(reverse=True);print('one view: above 0:',sum(b[0]>0 for b in Bv));[print('  %.4f %s L %d %s'%b) for b in Bv[:10]]
W=[x[4] for x in U+K if x[0]>0][:40]
if W:print('Python check of words above 0:');print(subprocess.run([sys.executable,os.path.join(os.path.dirname(os.path.abspath(__file__)),'check_eval.py'),'x','-'],input='\n'.join(W),capture_output=True,text=True).stdout)
