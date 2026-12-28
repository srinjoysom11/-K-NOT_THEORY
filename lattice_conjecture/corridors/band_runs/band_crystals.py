"""Width-1 Band cost per edge of the periodic crystals of file 20 (side 4), each view separately, no closing of the net flux. Unit L/4 for one view: above 1 for all three views would
break the one-view statement for large polygons that contain much of the crystal. Reversal jogs are not constrained, so values are at most the true ones."""
import sys,os
H=os.path.dirname(os.path.abspath(__file__));t=open(os.path.join(H,'..','sharp_band','scan_all_closed_W.py')).read();t=t[:t.index('max_closed_sr = 0.0;')]
a="    net_q_ax = abs(";assert t.count(a)==1
t=t.replace("def W_closed_asymptotic_bound(","def band(",1).replace("net_q_ax))","0))").replace("s_coeff = 0.5 * (vert_wraps + net_q_ax)","s_coeff = 0.5 * vert_wraps")
i=t.index("    tot = 0.0\n    for sg in (1, -1):");j=t.index("def check_word_inf")
body=t[i:j]
body=body.replace("    tot = 0.0\n    for sg in (1, -1):","    vals={}\n    for sg in (1, -1):")
k=body.index("        res = linprog(")
body=body[:k]+'''        for p in (0,1):
            for g in (1,-1):
                bd=[]
                for o,f in zip(all_sticks,off):
                    z=o['z_can']
                    if (z+p+o['t'])%2==0: a_,b_=sorted((.5*(z+p),.5*(z+p)+g))
                    else: a_=b_=.5*(z+p+g)
                    bd.append((a_-f,b_-f))
                res=linprog([0.0]*m_tot+[s_coeff]+[0.5]*nj,A_ub=A.tocsr(),b_ub=B,bounds=bd+[(nz/2,nz/2)]+[(0.0,None)]*nj,method='highs-ds')
                if res.status!=0: return None
                vals[sg,p,g]=res.fun
    return sum(vals.values())/4,min(vals[1,p,g] for p in(0,1) for g in(1,-1))+min(vals[-1,p,g] for p in(0,1) for g in(1,-1))

'''
t=(t[:i]+body+t[j:]).replace('        return 0.0\n','        return 0.0,0.0\n');exec(t)
def job(c):
    w,N,comps=c;E=sum(len(x) for _,x in comps);r=[band(N,N,N,comps,a) for a in range(3)]
    if None in r:return w,None
    return w,E,[4*x[0]/E for x in r],[4*x[1]/E for x in r]
def crystals(N):
    for w,dr in words:
        k=next((k for k in range(1,7) if all(k*d%N==0 for d in dr)),None)
        if k is None or k*len(w)>28:continue
        wf=w*k
        if not valid_torus(N,N,N,[(0,wf)]):continue
        c=[]
        for s0 in range(N**3):
            if valid_torus(N,N,N,c+[(s0,wf)]):c.append((s0,wf))
        yield w,N,c
if __name__=='__main__':
    from multiprocessing import Pool
    C=list(crystals(4));print(len(C),'crystals',flush=True)
    with Pool(4) as P:R=P.map(job,C,chunksize=4)
    print('failed',sum(r[1] is None for r in R));R=[r for r in R if r[1]]
    for nm,f in(('one view, best phase',lambda r:min(r[3])),('mean of views, mean phase',lambda r:sum(r[2])/3),('mean of views, best phase',lambda r:sum(r[3])/3)):
        S=sorted(R,key=f,reverse=True);print(nm,': above 1:',sum(f(r)>1+1e-9 for r in R),[(r[0],round(f(r),4)) for r in S[:6]])
