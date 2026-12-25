"""Finite computation for 117*alpha <= 32*Len (see ../10_CORRIDORS_AND_117_32.md, Lemma 6). Integers only, no libraries.

Claim: for every closed lattice polygon in which no a,b,-a and no a,b,c,-a,-b (a,b,c in three axes) occurs,
        29*T4 + F116 + 20*C <= 50*L + const,
T4 = 4 * turning excess, F116 = 116 * payments, C = corners. Every term is a sum over windows of 7 consecutive edges.
Vertices of the graph = words of 6 edges, arcs = words of 7 edges. We print an integer potential's size; its existence is the proof."""
V=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]          # e w n s u d ; c^1 is the opposite of c
S,Z,BENT_S,BENT,STRAIGHT=9,{1:11,2:2},6,24,5                    # payments per side in units 1/116
ANG={(1,0):0,(1,1):1,(0,1):2,(-1,1):3,(-1,0):4,(-1,-1):5,(0,-1):6,(1,-1):7}      # directions in units of 1/4 half-turn
def allowed(w):
    n=len(w)
    if any(w[i]^1==w[i+1] for i in range(n-1)) or any(w[i]^1==w[i+2] for i in range(n-2)):return False
    if any(w[i]^1==w[i+3] and w[i+1]^1==w[i+4] and w[i+2]>>1 not in(w[i]>>1,w[i+1]>>1) and w[i]>>1!=w[i+1]>>1 for i in range(n-4)):return False
    p=(0,0,0);seen={p}
    for c in w:
        p=tuple(a+b for a,b in zip(p,V[c]))
        if p in seen:return False
        seen.add(p)
    return True
def turn(x,y):
    d=(y-x)%8;return d-8 if d>4 else d
def weight(e):
    """29*T4 + F116 + 20*C - 50 for the middle edge e[3] (corner between e[3], e[4])"""
    T4=F=0
    for A in range(3):
        h=[(V[c][(A+1)%3],V[c][(A+2)%3]) for c in e];hz=[p!=(0,0) for p in h]
        ch=lambda i,j:ANG[(h[i][0]+h[j][0] and (1 if h[i][0]+h[j][0]>0 else -1),h[i][1]+h[j][1] and (1 if h[i][1]+h[j][1]>0 else -1))]
        if hz[3]:
            if hz[2] and hz[4]:T4+=abs(turn(ch(2,3),ch(3,4)))
            if not hz[2] and not hz[4] and hz[1] and hz[5]:               # single edge between two vertical runs of length 1
                t=abs(turn(ch(1,3),ch(3,5)))
                T4+=max(0,t-2) if e[2]==e[4] else t-2                      # same sense: level change 1 ; opposite sense: 0, baseline 1/2 is not used
            if h[3]==h[4] and (h[2]==h[3] or h[5]==h[4]):F+=2*S
            if hz[2] and h[2]!=h[3]:
                m=1
                while 3+m<7 and h[3+m]==h[3]:m+=1
                if 3+m<7 and h[3+m]==h[2]:F+=2*Z.get(m,0)
        elif hz[2] and hz[4]:                                              # vertical run of length 1
            pt=ch(2,4)
            for i,j in((1,2),(5,4)):
                if hz[i]:T4+=max(0,abs(turn(ch(i,j),pt))-1)
            for o in(1,-1):
                g=h if o==1 else [(-x,-y) for x,y in h[::-1]];z=hz[::o]
                c2=lambda i,j:ANG[tuple((v>0)-(v<0) for v in(g[i][0]+g[j][0],g[i][1]+g[j][1]))]
                p=c2(2,4)
                if p%2==0:                                                 # straight half-level piece, corner after it
                    if not z[5] or g[5]==g[4] or not z[1]:continue
                    t=turn(p,c2(4,5))
                    if turn(c2(1,2),p) not in(0,t) or z[6] and turn(c2(4,5),c2(5,6)) not in(0,t):continue
                    F+=STRAIGHT
                else:                                                      # bent half-level piece, straight vertex before it
                    if not z[1] or g[1]!=g[2] or not z[5]:continue
                    t=turn(c2(1,2),p)
                    if turn(p,c2(4,5)) not in(0,t) or z[0] and turn(c2(0,1),c2(1,2)) not in(0,t):continue
                    F+=BENT_S if z[0] and g[0]==g[1] else BENT
    return 29*T4+F+20*(e[3]!=e[4])-50
def main():
    # the inequalities that make the payments sufficient (Lemma 5); 29 = 116/4
    assert 2*S+Z[1]>=29 and 3*S+Z[2]>=29 and 4*S>=29 and STRAIGHT+BENT>=29 and STRAIGHT+BENT_S+2*S>=29
    W=[()]
    for n in range(7):W=[w+(c,) for w in W for c in range(6) if allowed(w+(c,))]
    ix={};E=[]
    for w in W:E.append((ix.setdefault(w[:-1],len(ix)),ix.setdefault(w[1:],len(ix)),weight(w)))
    d=[0]*len(ix);r=0
    while True:
        ch=0;r+=1
        for a,b,c in E:
            if d[a]+c>d[b]:d[b]=d[a]+c;ch=1
        if not ch:break
        if r>3000:raise SystemExit('no potential found: claim FAILS')
    assert all(d[b]>=d[a]+c for a,b,c in E)
    print(len(ix),'words of 6 edges,',len(E),'words of 7 edges, rounds',r,', largest potential',max(d),': claim HOLDS')
if __name__=='__main__':main()
