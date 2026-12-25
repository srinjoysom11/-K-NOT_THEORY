"""Tests of the cell payments of check_cells.py against the brute-force cost of adv.py / ver.py."""
import adv,adv2,check_cells as Q,sys
from multiprocessing import Pool
def pay(w,side,x=None):
    v=w if side==1 else Q.mir(w);q=0
    hz=[j for j in range(1,len(v)-1) if v[j]<4]
    for j,k in zip(hz,hz[1:]):
        if k==j+1:q+=Q.PAY.get(tuple(v[j-1:j+3]),0)
        elif k==j+2:q+=Q.PAY.get(tuple(v[j-1:j+4]),0)
    return q/120
def run1(a):
    m=(adv,adv2)[a[0]];m.paytoward=pay;return m.run((a[1],50))
if __name__=='__main__':
    S=int(sys.argv[1])
    with Pool(3) as p:r=p.map(run1,[(0,S),(1,S+1),(1,S+2)])
    for n,(a,b,w,c) in zip(('random','descending','descending'),r):print(n,'pairs',a,'with conflict',b,'largest cost - payment %.6f'%w[0],w[1])
