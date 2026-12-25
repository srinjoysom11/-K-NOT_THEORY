"""Test of T + F + C/6 <= L/3 with the real wrong crossings F (brute force) on stored polygons. If it held for all shortest polygons, 4 alpha <= Len would follow. It fails for infinite strands (strand_mix_limit.py)."""
from ver import *
def one(a):
    nm,w=a;n=len(w);T=F=0.
    for A in range(3):
        ps=pieces(w,A);F+=wrong(ps)[0];T+=tcost(ps)
    T-=n/2;C=sum(w[i]!=w[i-1] for i in range(n));return nm,n,C,T,F,n/3-T-F-C/6
if __name__=='__main__':
    R=os.path.dirname(os.path.abspath(__file__))+'/../../handoff/experiments/' if 0 else __import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../handoff/experiments/'
    W=[(r['knot'],tuple('ewnsud'.index(c) for c in r['direction_word'])) for r in csv.DictReader(open(R+'sc.csv'))]
    W=[x for x in W if not any(x[1][i]^1==x[1][i-2] for i in range(len(x[1])))]
    with Pool(3) as p:r=p.map(one,W,chunksize=4)
    r.sort(key=lambda x:x[5]);print(len(r),'polygons; violations',sum(x[5]<-1e-6 for x in r));print('least room L/3-T-F-C/6:')
    for x in r[:6]:print('  %s L=%d C=%d T=%.2f F=%.2f room %.3f'%x)
    print('least room per edge %.4f'%min(x[5]/x[1] for x in r))
