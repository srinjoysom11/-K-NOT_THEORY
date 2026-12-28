# Independent Python check of the hypothesis of (T):
#   no cyclic window  a, b, -a  (b perpendicular to a) and no cyclic window  a, b, c, -a, -b
#   with a, b, c on three different axes.   Letters: e w n s u d = +x -x +y -y +z -z.
INV = {'e':'w','w':'e','n':'s','s':'n','u':'d','d':'u'}
AX = {'e':0,'w':0,'n':1,'s':1,'u':2,'d':2}
def admissible(word):
    n = len(word)
    for i in range(n):
        a, b, c = word[i], word[(i+1)%n], word[(i+2)%n]
        if c == INV[a] and AX[b] != AX[a]:
            return False, ('aba', i)
    for i in range(n):
        a, b, c, d, e = [word[(i+k)%n] for k in range(5)]
        if d == INV[a] and e == INV[b] and len({AX[a], AX[b], AX[c]}) == 3:
            return False, ('abcab', i)
    return True, None
if __name__ == '__main__':
    import sys
    from check_W_true_498_copy import load_polys
    import os
    for pth in sys.argv[1:]:
        polys = load_polys(pth)
        bad = [(nm, len(w)) for nm, w in polys if not admissible(w)[0]]
        print(pth, 'words', len(polys), 'admissible', len(polys)-len(bad), 'excluded', len(bad), bad[:10])
