import subprocess,itertools
from concurrent.futures import ThreadPoolExecutor
H=[l.strip() for l in open('hs')]
def go(a):
    m,d=a;r=[]
    for sd in ((1,2,3,4,5,6) if m==1 else (1,)):
        o=subprocess.run(['./heights_kernel',d,'8','20000',str(sd),str(m)],input='\n'.join(H)+'\n',capture_output=True,text=True).stdout.split('\n')
        r.append([float(l.split()[0]) if l and l[0]!='n' else 9e9 for l in o[:len(H)]])
    return r
NM={0:'optimised',1:'random (mean of 6)',2:'level +',3:'level -',4:'checker a',5:'checker b',6:'face c',7:'face d'}
J=[(m,d) for d in('0.5','2') for m in NM]
with ThreadPoolExecutor(4) as ex:R=dict(zip(J,ex.map(go,J)))
for j in J:
    r=R[j];v=[sum(x)/len(x) for x in zip(*r)];b=[min(x) for x in zip(*r)];ok=[x for x in v if x<1e3]
    print('delta',j[1],'%-20s'%NM[j[0]],'mean %.3f max %.3f above 1: %d  no-value %d | eeuunn-type max %.3f'%(sum(ok)/len(ok),max(ok),sum(x>1.0005 for x in ok),len(v)-len(ok),max(x for x,h in zip(v,H) if 'nuuwwnnuuwwn' in h)),('best-of-6 max %.3f'%max(b)) if len(r)>1 else '',[H[i][:60] for i in sorted(range(len(v)),key=lambda i:-v[i]) if v[i]<1e3][:2])
