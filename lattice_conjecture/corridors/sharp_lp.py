import cell_lp as e1, sys, time
from cell_lp import *
def turn(a,b):                                    # +1 left, -1 right, 0 straight ; order e n w s
    i,j=RO.index(a),RO.index(b);d=(j-i)%4;return {0:0,1:1,3:-1,2:2}[d]
def cellsof(w):
    """cells inside the word: (index of in-edge, index of out-edge, run, turn)"""
    h=[i for i,c in enumerate(w) if c<4];return [(a,b,b-a-1,turn(w[a],w[b])) for a,b in zip(h,h[1:])]
def sharp(w,a,b):
    """step 1, for the cell between edges a and b; None if the word is too short to decide"""
    cs=cellsof(w);k=[q for q,c in enumerate(cs) if c[0]==a][0];l,t=cs[k][2:]
    if t not in(1,-1) or l>1:return False
    und=False
    for q,out in((k-1,w[:a][::-1]),(k+1,w[b+1:])):
        if 0<=q<len(cs):
            L,T=cs[q][2:]
            good=(L==0 and T==0) or (L==1 and T==t) if l==0 else not(L==0 and T==-t)
            if not good:return False
        else:                                       # neighbour cell not complete in the word: only vertical letters seen, or nothing
            n=len(out)
            if l==0:
                if n>=2:return False                 # run of two or more
                und=True
            elif n==0:und=True                      # a visible vertical letter means run>=1, harmless
    return None if und else True
CTX=2
def build(K,r,only_step1=True):
    rows=set();ny=0;kept=0
    for s,t,en in chains(K):
        R=[]
        for W,side in((s,0),(t,1)):
            seen=set()
            for w in contexts(W,CTX,CTX):
                if only_step1:
                    a0,b0=CTX,CTX+len(W)-1
                    if any(sharp(w,a,b) for a,b,l,tt in cellsof(w) if a>=a0 and b<=b0):continue
                v=mir(w) if side else w
                seen.add(tuple(sorted(cid(x) for x in cells(v,CTX,W,en,r))))
            R.append((side,seen))
        if all(x[1] for x in R):                       # both strands possible
            kept+=1
            for side,seen in R:
                for x in seen:rows.add((ny,side,x))
            ny+=1
    print('chains that can cost:',kept,flush=True);return rows,ny
if __name__=='__main__':
    K,r=int(sys.argv[1]),int(sys.argv[2])
    e1.build=lambda K,r:build(K,r,sys.argv[3]=='1')
    x=e1.run(K,r)
    if x is not None:
        import cell_dual as cd;cd.dual(x)
        g,Q,A1,A2,rows,m=e1.LAST;y=-Q.ineqlin.marginals[m:];inv={v:''.join('ewnsud'[c] for c in k) for k,v in CL.items()}
        for i in np.argsort(-y)[:10]:print('  %.4f chain %d side %d'%(y[i],rows[i][0],rows[i][1]),[inv[c] for c in rows[i][2]])
        for c in np.argsort(-x[2:2+len(CL)])[:14]:
            if x[2+c]>1e-7:print('   pay',inv[c],round(x[2+c]/x[0]*120,3))
