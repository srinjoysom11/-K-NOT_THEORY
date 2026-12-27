"""Words without reversals, self-avoiding, up to the 48 symmetries. args N"""
import sys
from strand_shapes import ok,norm,V,L
def ext(cur):
    for w in cur:
        for c in L:
            x=w+c
            if norm(x)!=x or not ok(x):continue
            p=(0,0,0);S={p}
            for a in x:p=tuple(i+j for i,j in zip(p,V[a]));S.add(p)
            if len(S)==len(x)+1:yield x
if __name__=='__main__':
    cur=['']
    for n in range(1,int(sys.argv[1])+1):cur=list(ext(cur));open(f'words{n}','w').write('\n'.join(cur)+'\n');print(n,len(cur),flush=True)
