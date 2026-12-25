from rules import *
import sys
# rule 1 (diagonal at corners), refined charges. window 7, centre 3 ; vertex 3|4
def feat(e):
    r=dict(S=0,Z1=0,Z2=0,Z3=0);
    for A in range(3):
        h=[H2(c,A) for c in e];hz=[p!=(0,0) for p in h]
        if hz[3] and h[3]==h[4]:
            if h[2]==h[3] or h[5]==h[4]:r['S']+=1
        if hz[3] and hz[2] and h[2]!=h[3]:
            m=1
            while 3+m<7 and h[3+m]==h[3]:m+=1
            if 3+m<7 and h[3+m]==h[2] and m<=3:r['Z%d'%m]+=1
    return r
g=G(7);C=np.array([e[3]!=e[4] for e in g.E]);t1=(1+C)/6
T=np.array([costs(e,1)[0] for e in g.E]);Fe=[feat(e) for e in g.E];F={k:np.array([x[k] for x in Fe]) for k in Fe[0]}
def col(a):
    z=lambda m:max(0,.25-(m+1)*a);return (.5+T+2*(a*F['S']+sum(z(m)*F['Z%d'%m] for m in(1,2,3))))/3
if __name__=='__main__':
    for a in(1/24,1/20,1/16,1/14,1/12,1/10,1/8):
        for nm,cs in(('alone',[col(a)]),('mix',[col(a),t1])):
            t,q,fl=g.lp(cs);m,cy=best_cycle(g,sum(x*y for x,y in zip(q,cs)));print('a %.4f'%a,nm,'slope %.5f'%(1/t),q.round(4),'%.5f'%(1/m),cy,flush=True)
