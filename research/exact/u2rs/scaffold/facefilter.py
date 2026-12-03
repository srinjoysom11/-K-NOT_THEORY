#!/usr/bin/env python3
"""Read words (stdin), print those WITHOUT a face: a cyclic run of vertices at the lowest level z = min z
whose arc length L satisfies L - mdist(first, last) >= 4 (lemma F1 of dmon2/DMON2.md, in the cyclic polygon).
Rust's face test scans through the origin; L42's faceFail scans one side only; this is the cyclic one."""
import sys
D={'e':(1,0,0),'w':(-1,0,0),'n':(0,1,0),'s':(0,-1,0),'u':(0,0,1),'d':(0,0,-1)}
def verts(w):
    p=(0,0,0);v=[p]
    for c in w:
        d=D[c];p=(p[0]+d[0],p[1]+d[1],p[2]+d[2]);v.append(p)
    return v[:-1]
def md(a,b): return sum(abs(x-y) for x,y in zip(a,b))
def has_face(w):
    v=verts(w);n=len(v);lo=min(q[2] for q in v)
    for i in range(n):
        if v[i][2]!=lo: continue
        for L in range(1,n):
            if v[(i+L)%n][2]!=lo: break
            if L-md(v[i],v[(i+L)%n])>=4: return True
    return False
for w in sys.stdin.read().split():
    if not has_face(w): print(w)
