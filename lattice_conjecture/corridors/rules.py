from core import *
# directions in units 1/4 (half-turns); circle = 8
def H2(c,A):
    v=V[c];return (v[(A+1)%3],v[(A+2)%3])
def ang(p):return ANG[(sgn(p[0]),sgn(p[1]))]
def cd(x,y):
    d=(x-y)%8;return min(d,8-d)
def costs(e,rule):
    """e = 7 edges, centre i=3. returns T (units: half-turns), counts of S,D,Z1,Z2,Z3 (vertex 3|4, path starting at edge 3) summed over 3 axes"""
    i=3;T=0.;n=dict(S=0,D=0,Z1=0,Z2=0,Z3=0)
    for A in range(3):
        h=[H2(c,A) for c in e];hz=[p!=(0,0) for p in h]
        def g(j):return 0<=j<7
        def corner(j):return hz[j] and hz[j+1] and h[j]!=h[j+1]           # vertex j|j+1
        def long(j):
            return rule==2 and 1<=j<=4 and corner(j) and h[j-1]==h[j] and h[j+1]==h[j+2]
        def isD(j):return h[j]==h[j+1] and hz[j] and long(j-1) and long(j+1)
        def pc(j):                                                         # direction of piece at vertex j|j+1
            if not(hz[j] and hz[j+1]):return None
            s=ang((h[j][0]+h[j+1][0],h[j][1]+h[j+1][1]))
            if h[j]==h[j+1] and isD(j):
                a=ang((h[j-1][0]+h[j][0],h[j-1][1]+h[j][1]));b=ang((h[j+1][0]+h[j+2][0],h[j+1][1]+h[j+2][1]))
                if a==b:return a
            return s
        if hz[i]:
            a,b=pc(i-1),pc(i)
            if a is not None and b is not None:T+=cd(a,b)/4
        elif hz[i-1] and hz[i+1]:
            a=pc(i-2);b=pc(i+1);a=ang(h[i-1]) if a is None else a;b=ang(h[i+1]) if b is None else b
            T+=max(0,cd(a,b)/4-.5)
        if hz[i] and h[i]==h[i+1]:
            if isD(i) :
                a=ang((h[i-1][0]+h[i][0],h[i-1][1]+h[i][1]));b=ang((h[i+1][0]+h[i+2][0],h[i+1][1]+h[i+2][1]))
                n['D']+=(a==b)
            else:n['S']+=1
        # Z paths starting at edge i : h[i-1] , h[i]^m , h[i-1]
        if hz[i] and hz[i-1] and h[i-1]!=h[i]:
            m=1
            while i+m<7 and h[i+m]==h[i]:m+=1
            if i+m<7 and h[i+m]==h[i-1] and m<=3 and not(m==2 and isD(i)):n['Z%d'%m]+=1
    return T,n
def table(g,rule):
    r=[costs(e,rule) for e in g.E];return np.array([x[0] for x in r]),{k:np.array([x[1][k] for x in r]) for k in r[0][1]}
def col(tb,a):
    T,n=tb;z=lambda m:max(0,.25-2*m*a);d=.25-a
    return (.5+T+2*(a*n['S']+d*n['D']+z(1)*n['Z1']+z(2)*n['Z2']+z(3)*n['Z3']))/3
