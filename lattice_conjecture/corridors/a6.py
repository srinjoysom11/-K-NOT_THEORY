from rules import *
import sys
def dirn(p,q):return ang((p[0]+q[0],p[1]+q[1]))
def feat(e):
    """7 edges, centre 3. exact per-axis features. T split; TC = charged ends of half-level pieces"""
    r=dict(T=0.,S=0,Z1=0,Z2=0,Z3=0,TC=0)
    for A in range(3):
        h=[H2(c,A) for c in e];hz=[p!=(0,0) for p in h]
        if hz[3]:
            if hz[2] and hz[4]:r['T']+=cd(dirn(h[2],h[3]),dirn(h[3],h[4]))/4      # turn at the middle of edge 3 inside a level
            if h[3]==h[4] and (h[2]==h[3] or h[5]==h[4]):r['S']+=1
            if hz[2] and h[2]!=h[3]:
                m=1
                while 3+m<7 and h[3+m]==h[3]:m+=1
                if 3+m<7 and h[3+m]==h[2] and m<=3:r['Z%d'%m]+=1
        elif hz[2] and hz[4]:                                                   # vertical run of length 1
            pt=dirn(h[2],h[4])
            for x,y in((1,2),(5,4)):
                if hz[x]:
                    d=cd(dirn(h[x],h[y]),pt);r['T']+=max(0,d/4-.25);r['TC']+=(d==1)
                # neighbour of the half-level piece is another half-level piece: joint has |dlevel|=1/2+... handled below
        # joint between two vertical runs around the single edge 3: pieces of adjacent runs
        if hz[3] and not hz[2] and not hz[4]:
            up=V[e[2]][A];dn=V[e[4]][A]
            L1=hz[1];L2=hz[5]
            if L1 and L2:                                                       # both runs have length 1: levels k-1/2 and k+1/2 (same sense) or equal (opposite sense)
                if h[1]==(-h[3][0],-h[3][1]) or h[5]==(-h[3][0],-h[3][1]):raise SystemExit('aba')
                d=cd(dirn(h[1],h[3]),dirn(h[3],h[5]))/4;dl=1 if up==dn else 0
                r['T']+=max(dl/2,d)-dl/2
                # when the sense is opposite the levels k+-1/2 coincide: the leg down to level k is not needed, the baseline 1/4+1/4 is saved
                if dl==0:r['T']-=.5
            elif L1 or L2:                                                      # other run long: enough height to absorb
                pass
    return r
if __name__=='__main__':
    g=G(7);C=np.array([e[3]!=e[4] for e in g.E]);t1=(1+C)/6
    Fe=[feat(e) for e in g.E];F={k:np.array([float(x[k]) for x in Fe]) for k in Fe[0]}
    np.savez('feat.npz',**F)
    for a in(1/24,1/16,1/12):
        z=lambda m:max(0,.25-(m+1)*a)
        for tc in(0,1/16,1/8):
            c=(.5+F['T']+2*(a*F['S']+sum(z(m)*F['Z%d'%m] for m in(1,2,3)))+tc*F['TC'])/3
            t,q,fl=g.lp([c,t1]);m,cy=best_cycle(g,q[0]*c+q[1]*t1);print('a %.4f tc %.4f'%(a,tc),'slope %.5f'%(1/t),q.round(4),'%.5f'%(1/m),cy,flush=True)
