import os;os.environ.setdefault('ZM','30');os.environ.setdefault('TL','6')
import sys,best_heights as o,multiprocessing as mp
VX=o.VX;LT=o.LT
def job(a):
    nm,al,w=a;p=[0,0,0];P=[]
    for c in w:
        P.append(tuple(p));p=[x+y for x,y in zip(p,VX[LT.index(c)])]
    lo=[min(q[i] for q in P) for i in range(3)];s=[max(q[i] for q in P)-lo[i]+1 for i in range(3)]
    N=[x+40 for x in s];out=[]                                  # copies farther than ZMAX: a single knot
    for A in range(3):
        try:
            r=o.view(N,[(tuple(-x for x in lo),[LT.index(c) for c in w])],A);out.append(None if r is None else (r[0],r[2][0]))
        except Exception as e:out.append(repr(e)[:60])
    return nm,al,len(w),out
if __name__=='__main__':
    L=[l.split() for l in open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','..','data','polygons_1295.txt'))];seen={};J=[]
    for nm,al,w in L:
        if seen.get(nm,0)<int(sys.argv[2]):seen[nm]=seen.get(nm,0)+1;J.append((nm,int(al),w))
    J=J[:int(sys.argv[1])];bad=0;n=0;mg=[]
    with mp.Pool(4) as p:
        for nm,al,E,out in p.imap_unordered(job,J):
            v=[x[0] for x in out if isinstance(x,tuple)]
            for z in v:n+=1;bad+=z<al-1e-6
            print(nm,'alpha',al,'L',E,'views best/window',[(round(x[0],2),round(x[1],2)) if isinstance(x,tuple) else x for x in out],'<<<< BELOW ALPHA' if any(z<al-1e-6 for z in v) else '',flush=True)
    print('views',n,'below alpha',bad)
