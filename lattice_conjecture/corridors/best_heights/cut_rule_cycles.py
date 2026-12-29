import subprocess,os,sys
N,rho=sys.argv[1],sys.argv[2];fs=[f for f in ('val9.txt','val10.txt','val11.txt','val12.txt','val12x1.txt','val12x2.txt','val13.txt','val13x1.txt') if os.path.exists(f) and (f[3:5]!='13' or N=='13')]
r=subprocess.run(['./rulem',N,'C',rho,'1.5','1500','4']+fs,capture_output=True,text=True,env=dict(os.environ,CYC='1',MIX='0.25'))
ref={l.split()[0] for f in fs for l in open(f) if len(l.split()[0])==int(N)}
C={}
for l in r.stderr.split('\n'):
    if l.startswith('CYC'):
        c=l.split()[1:];C[frozenset(c)]=c
print(N,rho,'BOUNDED' if r.stdout.startswith('BOUNDED') else [l for l in r.stderr.split('\n') if 'cycle words' in l],len(C),'distinct cycles; fully refined:',sum(k<=ref for k in C))
sys.path.insert(0,'../nr');src=open('spell.py').read().split('for a in sys.argv')[0];exec(src)
for k,c in sorted(C.items(),key=lambda x:len(x[1])):
    if k<=ref:
        w=spell(c,6*len(c)+60);print(len(c),period(w) if isinstance(w,str) else 'broken',c[:2])
