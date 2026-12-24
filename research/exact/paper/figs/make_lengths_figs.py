#!/usr/bin/env python3
"""Write figs/gallery.tex and figs/table.tex from L42/Targets.lean and L42/WitnessData.lean."""
import math, pathlib, re
root = pathlib.Path(__file__).resolve().parents[2] / "lean44" / "L42"
out = pathlib.Path(__file__).resolve().parent
t = (root / "Targets.lean").read_text(encoding="utf-8")
body = t[t.index("def targets"):t.index("def rcMain")]
targets = re.findall(r'⟨"([^"]+)",\s*(\d+), (\[.*?\]), (true|false)⟩', body)
words = {int(i): [int(x) for x in m.split(",")] for i, m in re.findall(
    r"def witness(\d+) : Option Witness := some ⟨\[([0-9, ]+)\]", (root / "WitnessData.lean").read_text(encoding="utf-8"))}
V = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

def vertices(w):
    p, vs = (0, 0, 0), []
    for c in w:
        vs.append(p)
        p = tuple(a + b for a, b in zip(p, V[c]))
    assert p == (0, 0, 0) and len(set(vs)) == len(w)
    return vs

prime = []
for i, (name, L, quandles, is_prime) in enumerate(targets):
    if is_prime != "true":
        continue
    w = words[i]
    assert len(w) == int(L)
    vertices(w)
    prime.append((name, int(L), quandles, w))

# a general orthographic view; edges are painted far to near, each with a white margin
def basis(az, el):
    a, e = math.radians(az), math.radians(el)
    right = (math.cos(a), math.sin(a), 0)
    up = (-math.sin(a) * math.sin(e), math.cos(a) * math.sin(e), math.cos(e))
    toward = (math.sin(a) * math.cos(e), -math.cos(a) * math.cos(e), math.sin(e))
    return right, up, toward
R, U, T = basis(27, 21)
dot = lambda a, b: sum(x * y for x, y in zip(a, b))

def picture(name, L, w):
    vs = vertices(w)
    pieces = []
    for i, p in enumerate(vs):
        q = vs[(i + 1) % len(vs)]
        for k in range(4):                      # quarter edges, so that depth order is right at crossings
            a = tuple(x + (y - x) * k / 4 for x, y in zip(p, q))
            b = tuple(x + (y - x) * (k + 1) / 4 for x, y in zip(p, q))
            m = tuple((x + y) / 2 for x, y in zip(a, b))
            pieces.append((dot(m, T), a, b))
    pieces.sort()
    pts = [(dot(v, R), dot(v, U)) for v in vs]
    w_ = max(x for x, _ in pts) - min(x for x, _ in pts)
    h_ = max(y for _, y in pts) - min(y for _, y in pts)
    s = min(3.4 / w_, 3.2 / h_)
    lines = [r"\begin{tikzpicture}[line cap=round]"]
    zs = [dot(v, T) for v in vs]
    lo, hi = min(zs), max(zs)
    for z, a, b in pieces:
        shade = int(40 + 60 * (z - lo) / (hi - lo + 1e-9))
        xy = f"({dot(a,R)*s:.3f},{dot(a,U)*s:.3f}) -- ({dot(b,R)*s:.3f},{dot(b,U)*s:.3f})"
        lines.append(rf"\draw[white,line width=3.6pt,line cap=butt] {xy};")
        lines.append(rf"\draw[knotink!{shade}!white,line width=1.6pt] {xy};")
    lines.append(r"\end{tikzpicture}")
    return "\n".join(lines)

def tex(name):
    a, b = name.split("_")
    return f"${a}_{{{b}}}$"

gallery = ["3_1", "5_2", "8_19", "8_18"]
by = {p[0]: p for p in prime}
cells = []
for g in gallery:
    n, L, _, w = by[g]
    cells.append(r"\begin{minipage}[b]{0.24\linewidth}\centering" + "\n" + picture(n, L, w)
                 + rf"\\[2pt]{{\small {tex(n)}: {L} sticks}}\end{{minipage}}")
(out / "gallery.tex").write_text("\\hfill\n".join(cells) + "\n", encoding="utf-8")

def quandles(q):
    res = []
    for p, k, rows in re.findall(r"⟨(\d+), (\d+), (\[\[.*?\]\])⟩", q):
        if k == "1":
            res.append(f"{p}:{rows.strip('[]')}")
        else:
            res.append(f"{p}$^{k}$:J")
    return ", ".join(res)

before = {"3_1": "a", "4_1": "b", "5_1": "b", "5_2": "c"}
prime.sort(key=lambda p: (p[1], [int(x) for x in p[0].split("_")]))
def half(rows):
    s = [r"\begin{tabular}[t]{@{}llll@{}}", r"\toprule", r"knot & $\Len$ & test quandles $(p:t)$ & \\", r"\midrule"]
    for n, L, q, _ in rows:
        s.append(rf"{tex(n)} & {L} & {quandles(q)} & {before.get(n,'')} \\")
    s += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(s)
k = (len(prime) + 1) // 2
(out / "table.tex").write_text(half(prime[:k]) + "\\hfill\n" + half(prime[k:]) + "\n", encoding="utf-8")
print(len(prime), "prime knots")
