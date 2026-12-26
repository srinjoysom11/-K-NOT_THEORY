# exact MILP (HiGHS with bound) for the small cell, one view at a time, per vertical shift
import os;os.environ['ZM']='9'
import re
t=open('best_heights.py').read()
i=t.index("    hs=[q for _,S_");j=t.index("if __name__")
t=t[:i]+r'''    out=[]
    for Z in range(1,nz+1):
        l,h=lo.copy(),hi.copy()
        for sg,S_,k in KV:l[S_]=h[S_]=Z;q=next(iter(k.values()));l[q]=h[q]=0
        Q=milp(ob,constraints=con_,bounds=Bounds(l,h),integrality=integ,options=dict(time_limit=30));out.append((Z,None if Q.x is None else round(Q.fun,3),None if Q.mip_dual_bound is None else round(Q.mip_dual_bound,3)))
    return out
'''+t[j:]
exec(t[:t.index("if __name__")])
N,S=parse('3 3 3 0 eeuunneeuunneeuunn')
print('per view limit',18/4.,'; (shift, best, proved lower bound):',view(N,S,2))
