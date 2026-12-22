import itertools, sys, collections, os
B = os.path.dirname(os.path.abspath(__file__))
# letter -> unit vector: e=+x w=-x n=+y s=-y u=+z d=-z
VEC = {'e':(1,0,0),'w':(-1,0,0),'n':(0,1,0),'s':(0,-1,0),'u':(0,0,1),'d':(0,0,-1)}
LET = {v:k for k,v in VEC.items()}
OPP = {'e':'w','w':'e','n':'s','s':'n','u':'d','d':'u'}

def signed_perms():
    out = []
    for p in itertools.permutations(range(3)):
        for s in itertools.product((1,-1), repeat=3):
            M = [[0]*3 for _ in range(3)]
            for i in range(3):
                M[i][p[i]] = s[i]
            out.append(M)
    return out

def det3(M):
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])
          - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
          + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))

ALL = signed_perms()
ROT = [M for M in ALL if det3(M) == 1]
assert len(ALL) == 48 and len(ROT) == 24

def letter_map(M):
    m = {}
    for k, v in VEC.items():
        w = tuple(sum(M[i][j]*v[j] for j in range(3)) for i in range(3))
        m[k] = LET[w]
    return str.maketrans(m)

ALL_T = [letter_map(M) for M in ALL]
ROT_T = [letter_map(M) for M in ROT]

def is_closed_selfavoiding(word):
    p = (0,0,0); seen = {p}
    for c in word:
        d = VEC[c]; p = (p[0]+d[0], p[1]+d[1], p[2]+d[2])
        if p in seen and p != (0,0,0) or (p == (0,0,0) and len(seen) < len(word)):
            if p in seen: return False
        seen.add(p)
    return p == (0,0,0) and len(seen) == len(word)

def images(word, tables):
    N = len(word)
    rev = word[::-1].translate(str.maketrans(OPP))
    for T in tables:
        a = word.translate(T); b = rev.translate(T)
        for s in (a, b):
            for r in range(N):
                yield s[r:] + s[:r]

def canon(word, tables):
    return min(images(word, tables))

def load(path):
    words = []
    with open(path) as f:
        for line in f:
            t = line.split()
            if t:
                words.append(t[-1])
    return words

def analyse(name, path):
    words = load(path)
    n = len(words)
    assert all(set(w) <= set('ewnsud') for w in words)
    lens = collections.Counter(len(w) for w in words)
    dup_raw = n - len(set(words))
    cf = {}; cr = {}
    for w in words:
        cf.setdefault(canon(w, ALL_T), []).append(w)
        cr.setdefault(canon(w, ROT_T), []).append(w)
    nf, nr = len(cf), len(cr)
    hist = collections.Counter(len(v) for v in cf.values())
    histr = collections.Counter(len(v) for v in cr.values())
    # words that are images of another word in the list (under full group)
    big = sorted(cf.items(), key=lambda kv: -len(kv[1]))[:3]
    lines = []
    lines.append(f"## {name}  ({path})")
    lines.append(f"- words: {n} (distinct strings: {n-dup_raw}); lengths: {dict(sorted(lens.items()))}")
    lines.append(f"- classes, full group (48 x rotation x reversal): {nf}; words/class = {n/nf:.3f}")
    lines.append(f"- classes, rotation group only (24 x rotation x reversal): {nr}; words/class = {n/nr:.3f}")
    lines.append(f"- class-size histogram (full group): " + ", ".join(f"{k} word(s): {v} class(es)" for k, v in sorted(hist.items())))
    lines.append(f"- class-size histogram (rotation group): " + ", ".join(f"{k} word(s): {v} class(es)" for k, v in sorted(histr.items())))
    lines.append(f"- largest full-group classes:")
    for c, ws in big:
        lines.append(f"  - size {len(ws)}, canonical {c}; e.g. {ws[0]} and {ws[1] if len(ws)>1 else '-'}")
    # chirality: classes that split under rotation group only
    split = sum(1 for c, ws in cf.items() if len(set(canon(w, ROT_T) for w in ws)) > 1)
    lines.append(f"- full-group classes that are chiral (their mirror image is a separate rotation-group class): {split}")
    # re-rooting only (cyclic rotations + reversal, no spatial symmetry)
    cyc = len(set(min(img for img in cyc_images(w)) for w in words))
    lines.append(f"- classes under re-rooting + reversal only (no spatial symmetry): {cyc}; words/class = {n/cyc:.3f}")
    return "\n".join(lines), n, nf, nr, hist

def cyc_images(word):
    N = len(word)
    rev = word[::-1].translate(str.maketrans(OPP))
    for s in (word, rev):
        for r in range(N):
            yield s[r:] + s[:r]

if __name__ == '__main__':
    # sanity: images of one word are closed self-avoiding polygons
    w = load(os.path.join(B, 'full30.txt'))[0]
    bad = 0; tot = 0
    for img in images(w, ALL_T):
        tot += 1
        if not is_closed_selfavoiding(img): bad += 1
    print(f"sanity: word {w}: {tot} images, non-closed-or-self-intersecting: {bad}; original valid: {is_closed_selfavoiding(w)}")
    out = []
    for name in ['full30', 'full32', 'main30']:
        s, *_ = analyse(name, os.path.join(B, name + '.txt'))
        print(s); out.append(s)
    open(os.path.join(B, 'sym_out.txt'), 'w').write("\n\n".join(out) + "\n")
