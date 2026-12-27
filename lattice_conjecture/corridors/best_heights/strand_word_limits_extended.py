"""Sharper limits for a word x of N letters: every strand through x runs through some l+x+r, so the
maximum over all extensions of the limit of the same block with the longer view is a limit for x.
args table wordfile outfile K (letters added on each side). Output format as lev.py."""
import sys,os

from multiprocessing import Pool
from strand_limit import V,Lt
from strand_shapes import ok,norm
B=None;TAB=sys.argv[1]
def sa(x):
    p=(0,0,0);S={p}
    for a in x:p=tuple(i+j for i,j in zip(p,V[Lt.index(a)]));S.add(p)
    return len(S)==len(x)+1
def exts(x,K):
    X=[x]
    for _ in range(K):X=[l+y+r for y in X for l in 'ewnsud' for r in 'ewnsud' if ok(l+y+r) and sa(l+y+r)]
    return X
import strand_word_limits as lev
def job(t):
    lev.TAB=TAB;x,y,c=t;return x,lev.vals(y,c)[1]
if __name__=='__main__':
    K=int(sys.argv[4]);out=sys.argv[3];ws=open(sys.argv[2]).read().split();done=set()
    if os.path.exists(out):done={l.split()[0] for l in open(out) if l.endswith('\n')}
    T=[];cnt={};best={}
    for x in dict.fromkeys(ws):
        if x in done:continue
        E=exts(x,K)
        if E:cnt[x]=len(E);T+=[(x,y,3+K) for y in E]
    with Pool(4) as p,open(out,'a') as f:
        for x,v in p.imap_unordered(job,T,chunksize=2):
            best[x]=v if x not in best else [max(a,b) for a,b in zip(best[x],v)];cnt[x]-=1
            if not cnt[x]:f.write(x+' '+' '.join('%.6f'%q for q in best.pop(x))+'\n');f.flush()
