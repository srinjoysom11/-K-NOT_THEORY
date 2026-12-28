"""Summary of the knot sets in a folder. Counts are compared with published_counts.txt; the worst words are checked again with the exact Python cost."""
import sys,glob,os,subprocess
from collections import defaultdict,Counter
H=os.path.dirname(os.path.abspath(__file__));pub={l.split()[0]:(int(l.split()[1]),int(l.split()[2])) for l in open(H+'/published_counts.txt') if l[0]!='#'}
T=Counter();R=defaultdict(list);C=Counter();cmpl=[];part=[];low=[];ch=[]
for f in glob.glob(sys.argv[1]+'/*.ks'):
    for l in open(f):
        t=l.split()
        if t[0] in('SHORTER','BAD'):print(l.strip());continue
        if t[0]=='SET':
            nm,L,po=t[1],int(t[3]),int(t[8]);T['knots']+=1;T[t[4]]+=1;T['classes']+=int(t[6]);T['polygons']+=po
            if nm in pub:(cmpl if pub[nm]==(L,po) else part).append(f'{nm} {po}/{pub[nm][1]}'+('' if pub[nm][0]==L else ' LENGTH!'))
        elif t[0].startswith('L+') and 'sum:' in t:
            i=t.index('sum:');j=t.index('view:');d=t[0];C[d]+=int(t[5]);R[d].append((float(t[j+2]),int(t[j+4]),t[1],t[-1],float(t[i+4]),int(t[i+6]),t[i+7],float(t[i+2])))
print(dict(T));print('complete against published counts:',cmpl);print('not complete:',part)
for d in sorted(C,key=lambda d:(int(''.join(c for c in d if c.isdigit())),d)):
    X=R[d];v=max(X);s=max(X,key=lambda x:x[4]);print(f"{d}: tested {C[d]} | one view: above 0 {sum(x[1] for x in X)}, largest {v[0]} {v[2]}, knots at the largest {sum(x[0]==v[0] for x in X)} | sum: above 0 {sum(x[5] for x in X)} in {len({x[2] for x in X if x[5]})} knots, largest {s[4]} {s[2]}");ch+=[v[3],s[6]]
print('shortest length, knots whose smallest sum excess is above 0:',[x[2] for x in R['L+0'] if x[7]>0])
print('Python check of the worst words (one view, then sum, for each line above):');r=subprocess.run([sys.executable,H+'/check_eval.py','x','-'],input='\n'.join(ch),capture_output=True,text=True);print(r.stdout,r.stderr[-300:])
