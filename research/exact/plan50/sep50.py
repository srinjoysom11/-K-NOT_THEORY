import csv
from math import gcd
from quandle_counts import diagram, count
W={};Ln={}
for r in csv.DictReader(open('primes_le50_verified.tsv'),delimiter='\t'): W[r['knot']]=r['word'];Ln[r['knot']]=int(r['length'])
for r in csv.DictReader(open('composites_le9_annealed.csv')):
    if int(r['best_length'])<=50: W[r['knot']]=r['word'];Ln[r['knot']]=int(r['best_length'])
W['0_1']='eennwwss';Ln['0_1']=0
Q=[(n,t) for n in range(3,48) for t in range(2,n) if gcd(t,n)==1]
C={}
for k,w in W.items():
    na,rels=diagram(w); C[k]={q:count(na,rels,*q) for q in Q}
def S(k,q): return {C[k][q],C[k][(q[0],pow(q[1],-1,q[0]))]}
bad=[]
for K in W:
  if Ln[K]<46: continue
  for t in W:
    if Ln[t]<Ln[K] and not any(S(K,q).isdisjoint(S(t,q)) for q in Q):
      bad.append((K,Ln[K],t,Ln[t]))
for b in bad: print('NOT separated by 1-dim Alexander quandles n<48:',*b)
print('targets',sum(1 for K in W if Ln[K]>=46),'pairs unseparated',len(bad))
