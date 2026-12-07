#!/usr/bin/env python3
"""Build index.html from the paper's LaTeX source, so that the interactive edition carries exactly
the paper's text, statements, proofs and numbering.

  1. preprocess len52.tex: expand the paper's macros, resolve \\cref from len52.aux (cleveref data)
     and \\cite from len52.bbl, replace each figure by a marker;
  2. convert with pandoc to HTML with MathML;
  3. number theorem-like blocks as LaTeX does (shared counter per section) and check the result
     against the labels in len52.aux;
  4. replace each figure marker by its interactive figure (the caption is the paper's caption);
  5. write index.html from template.html.

Requires pandoc and a compiled paper (len52.aux, len52.bbl).  Run: python3 build_page.py
"""
import os, re, sys, subprocess, html
HERE = os.path.dirname(os.path.abspath(__file__))
EX = os.path.dirname(HERE)
PAPER = os.path.join(EX, "paper")
GH = "https://github.com/srinjoysom11/-K-NOT_THEORY/blob/main/research/exact/"

src = open(os.path.join(PAPER, "len52.tex")).read()
aux = open(os.path.join(PAPER, "len52.aux")).read()
bbl = open(os.path.join(PAPER, "len52.bbl")).read()
nums = open(os.path.join(PAPER, "figs", "numbers.tex")).read() + open(os.path.join(PAPER, "figs", "certex.tex")).read()

# ---------------------------------------------------------------------------------- labels (cleveref)
LAB = {}
for m in re.finditer(r"\\newlabel\{([^}]*)@cref\}\{\{\[([a-z]+)\]\[[^\]]*\]\[[^\]]*\]([^}]*)\}", aux):
    LAB[m.group(1)] = (m.group(2), m.group(3))
NAMES = {"section": ("Section", "Sections"), "subsection": ("Section", "Sections"),
         "subsubsection": ("Section", "Sections"), "figure": ("Figure", "Figures"), "table": ("Table", "Tables"),
         "theorem": ("Theorem", "Theorems"), "lemma": ("Lemma", "Lemmas"), "corollary": ("Corollary", "Corollaries"),
         "proposition": ("Proposition", "Propositions"), "definition": ("Definition", "Definitions"),
         "example": ("Example", "Examples"), "remark": ("Remark", "Remarks"), "equation": ("Equation", "Equations")}


def cref(keys, cap=True):
    keys = [k.strip() for k in keys.split(",")]
    groups = []
    for k in keys:
        typ, num = LAB[k]
        if groups and groups[-1][0] == typ: groups[-1][1].append((k, num))
        else: groups.append((typ, [(k, num)]))
    parts = []
    for typ, items in groups:
        sg, pl = NAMES[typ]
        links = [f"@@A{k};{num}@@" for k, num in items]
        if len(links) == 1: parts.append(f"{sg} {links[0]}")
        elif len(links) == 2: parts.append(f"{pl} {links[0]} and {links[1]}")
        else: parts.append(f"{pl} " + ", ".join(links[:-1]) + f" and {links[-1]}")
    return " and ".join(parts) if len(parts) <= 2 else ", ".join(parts[:-1]) + " and " + parts[-1]

# --------------------------------------------------------------------------------- citations
CIT = {}; REFS = []
for k, m in enumerate(re.finditer(r"\\bibitem\{([^}]*)\}(.*?)(?=\\bibitem|\\end\{thebibliography\})", bbl, re.S)):
    CIT[m.group(1)] = k + 1
    REFS.append((m.group(1), m.group(2)))


def cite(opt, keys):
    ks = [k.strip() for k in keys.split(",")]
    inner = ", ".join(f"@@C{k};{CIT[k]}@@" for k in ks)
    if opt: inner += ", " + opt
    return f"QCITEL{inner}QCITER"   # brackets restored after pandoc (a ] would end a theorem title)

# ---------------------------------------------------------------------------------- preprocessing
body = src[src.index("\\begin{document}") + len("\\begin{document}"):src.index("\\bibliographystyle")]
body = body.replace("\\maketitle", "").replace("\\tableofcontents", "")
abstract = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", body, re.S).group(1)
body = re.sub(r"\\begin\{abstract\}.*?\\end\{abstract\}", "", body, flags=re.S)

def fmt_num(s):
    s = s.strip()
    m = re.fullmatch(r"([\d.]+)e(\d+)", s)
    if m: return f"{m.group(1)}\\,×\\,10<sup>{m.group(2)}</sup>" if False else f"$ {m.group(1)}\\times 10^{{{m.group(2)}}} $"
    if s.isdigit() and len(s) > 4:
        g = f"{int(s):,}".replace(",", "\u2009")
        return g
    return s

ARCHIVE_SHA = re.search(r"\\newcommand\{\\ArchiveSHA\}\{([0-9a-f]{40})\}", src).group(1)
_top = re.search(r"\\newcommand\{\\TopSHA\}\{([0-9a-f]{40})\}", src)
TOP_SHA = _top.group(1) if _top else ARCHIVE_SHA   # a later commit, when the paper links one
ARCHIVE_URL = re.search(r"\\newcommand\{\\ArchiveURL\}\{([^}]*)\}", src).group(1)
MACROS = {}
for m in re.finditer(r"\\newcommand\{\\(\w+)\}\{(.*)\}\s*$", nums, re.M):
    MACROS[m.group(1)] = m.group(2)


def expand(t):
    for name, val in MACROS.items():
        t = re.sub(r"\\" + name + r"(?![A-Za-z])", lambda _: val, t)
    t = re.sub(r"\\num\{([^}]*)\}", lambda m: fmt_num(m.group(1)), t)
    t = re.sub(r"\\Cref\{([^}]*)\}", lambda m: cref(m.group(1)), t)
    t = re.sub(r"\\cref\{([^}]*)\}", lambda m: cref(m.group(1)), t)
    t = re.sub(r"\\cite(?:\[([^\]]*)\])?\{([^}]*)\}", lambda m: cite(m.group(1), m.group(2)), t)
    t = re.sub(r"\\dmon(\d)", r"DMON\1", t)
    t = re.sub(r"\\dmon\{(\d)\}", r"DMON\1", t)
    t = t.replace("\\psiZ", "\\psi_Z").replace("\\psiY", "\\psi_Y")
    t = re.sub(r"\\rev(?![a-z])", r"\\operatorname{rev}", t)
    t = re.sub(r"\\Len(?![a-z])", r"\\operatorname{Len}", t)
    t = t.replace("\\Kft", "K_{5_2}").replace("\\Z", "\\mathbb{Z}").replace("\\R{", "\\mathbb{R}{")
    t = re.sub(r"\\R(?![a-zA-Z])", r"\\mathbb{R}", t)
    # links into the frozen archive: \lsrc{file}{line}{text}, \lfile{file}{text}, \ltree{dir}{text}, \lroot{path}{text}
    # of len52.tex; the text is the link (one level of braces inside the text)
    base = ARCHIVE_URL + "/%s/" + ARCHIVE_SHA + "/"
    TXT = r"((?:[^{}]|\{[^{}]*\})*)"
    t = re.sub(r"\\lsrc\{([^}]*)\}\{(\d+)\}\{" + TXT + r"\}", lambda m: f"\\href{{{base % 'blob'}research/exact/{m.group(1)}#L{m.group(2)}}}{{{m.group(3)}}}", t)
    t = re.sub(r"\\lfile\{([^}]*)\}\{" + TXT + r"\}", lambda m: f"\\href{{{base % 'blob'}research/exact/{m.group(1)}}}{{{m.group(2)}}}", t)
    t = re.sub(r"\\ltree\{([^}]*)\}\{" + TXT + r"\}", lambda m: f"\\href{{{base % 'tree'}research/exact/{m.group(1)}}}{{{m.group(2)}}}", t)
    t = re.sub(r"\\lroot\{([^}]*)\}\{" + TXT + r"\}", lambda m: f"\\href{{{base % 'blob'}{m.group(1)}}}{{{m.group(2)}}}", t)
    # links to the later commit of the Lean proof of the topological hypothesis: \tsrc{file}{line}{text} (a file of
    # lean44/Lean42) and \ttree{dir}{text}
    tb = ARCHIVE_URL + "/%s/" + TOP_SHA + "/"
    t = re.sub(r"\\tsrc\{([^}]*)\}\{(\d+)\}\{" + TXT + r"\}", lambda m: f"\\href{{{tb % 'blob'}research/exact/lean44/Lean42/{m.group(1)}#L{m.group(2)}}}{{{m.group(3)}}}", t)
    t = re.sub(r"\\ttree\{([^}]*)\}\{" + TXT + r"\}", lambda m: f"\\href{{{tb % 'tree'}research/exact/{m.group(1)}}}{{{m.group(2)}}}", t)
    t = t.replace("\\ArchiveSHA", ARCHIVE_SHA).replace("\\TopSHA", TOP_SHA)
    t = re.sub(r"\\(lean|word)\{", r"\\texttt{", t)
    t = t.replace("C\\texttt{++}", "C++")
    return t

FIGS = []
# figures whose interactive version shows something other than the printed panel get their own caption here
CAP_WEB = {
    "fig:obligation": r"A midwalk obligation, watched live inside the real search for the $24$-step trefoil of \cref{cor:trefoil}. Stepping along $-a$ to the head closes a curtain begun at $v_j$ with the step $a$, and the curtain unrolls. Because none of its interior points (rings) is occupied yet, \dmon6 is neither fulfilled nor broken: the search issues a promissory note recording those sites as one pending obligation. Later, the dashed remainder of the walk threads through one of those sites (discharging the obligation) before returning to the origin.",
    "fig:corners": r"The four corner patterns governed by \dmon7, shown live on a real knot: a $40$-step polygon of type $5_2$ (built from $|w_{36}|$ by adding two bumps and nudging them upward via knot-preserving flips and reverse U-turns). Each ring marks an unoccupied fourth corner $v'$ of an elbow matching one of the four patterns. Green rings correspond to patterns~(1) (up, then horizontal) and~(2) (horizontal, then down), where flipping drops $\psiZ$ by $1$. Blue rings correspond to patterns~(3) (north, then east or west) and~(4) (east or west, then south), where flipping keeps height fixed and drops $\psiY$ by $1$. The four opposite patterns raise $z$ or $y$ and never lower a potential. Click any ring to flip it, or hit ``Push down'' to let gravity and the southward tie-breaker settle the polygon until not a single ring remains (precisely what \dmon7 demands).",
}


def fig_marker(m):
    env = m.group(0)
    lab = re.search(r"\\label\{([^}]*)\}", env).group(1)
    cap = re.search(r"\\caption\{(.*)\}\s*\\label", env, re.S)
    cap = cap.group(1) if cap else ""
    if lab in CAP_WEB: cap = CAP_WEB[lab]
    FIGS.append(lab)
    extra = ""
    if lab == "tab:deps":
        tab = re.search(r"\\begin\{tabularx\}\{\\linewidth\}\{[^\n]*\n(.*?)\\end\{tabularx\}", env, re.S).group(1)
        extra = "\n\\begin{tabular}{lll}\n" + tab + "\\end{tabular}\n"
    elif lab in ("tab:census", "tab:recon"):
        tab = re.search(r"\\begin\{tabular\}\{[^\n]*\n.*?\\end\{tabular\}", env, re.S).group(0)
        extra = "\n" + tab + "\n"
    return f"\n\nFIGSTART@{lab}@\n\n{cap}\n\nFIGCAPEND\n{extra}\nFIGEND\n\n"

body = re.sub(r"\\begin\{(figure|table)\}.*?\\end\{\1\}", fig_marker, body, flags=re.S)
# "Not convinced?" folds: details the reader opens on demand (the PDF prints them inline)
body = re.sub(r"\\begin\{notconvinced\}(.*?)\\end\{notconvinced\}", lambda m: "\n\nNCSTART\n\n" + m.group(1) + "\n\nNCEND\n\n", body, flags=re.S)
body = re.sub(r"\\begin\{enumerate\}\[[^\]]*\]", r"\\begin{enumerate}", body)
body = re.sub(r"\\begin\{description\}\[[^\]]*\]", r"\\begin{description}", body)
body = body.replace("\\centering", "").replace("\\small", "")
# web layout: long one-line displays become wrapping text (the PDF keeps the displays)
WEB = [
    (r"\[ X_1[1,5,2,4],\ X_2[3,9,4,8],\ X_3[5,1,6,10],\ X_4[7,3,8,2],\ X_5[9,7,10,6]. \]",
     r"\par $X_1[1,5,2,4]$, $X_2[3,9,4,8]$, $X_3[5,1,6,10]$, $X_4[7,3,8,2]$, $X_5[9,7,10,6]$.\par "),
    (r"\[ [10,3,1,4],\ [6,1,7,2],\ [2,7,3,8],\ [4,9,5,10],\ [8,5,9,6]. \]",
     r"\par $[10,3,1,4]$, $[6,1,7,2]$, $[2,7,3,8]$, $[4,9,5,10]$, $[8,5,9,6]$.\par "),
    (r"\[ w_{36}=\word{eeennuwwwwssseennwuueedddnnuuswsswdd} \]",
     r"\par $w_{36}={}$\word{eeennuwwwwssseennwuueedddnnuuswsswdd}\par "),
    (r"\[ 2B=E+A,\quad 2D=A+B,\quad 2E=B+C,\quad 2A=C+D,\quad 2C=D+E \pmod 7. \]",
     r"\par $2B=E+A$, $2D=A+B$, $2E=B+C$, $2A=C+D$, $2C=D+E$ (mod 7).\par "),
    (r"\[ (A,B,C,D,E)=a\,(1,1,1,1,1)+b\,(0,1,3,4,2),\qquad a,b\in\Z/7, \]",
     r"\[ (A,B,C,D,E) \] \[ =a\,(1,1,1,1,1)+b\,(0,1,3,4,2), \] with $a,b\in\Z/7$, "),
    (r"\[ LF\equiv E\pmod 7,\qquad\text{where row $k$ of $E$ is } e_k-e_0\quad(k=1,\dots,c-1), \]",
     r"\[ LF\equiv E\pmod 7, \] where row $k$ of $E$ is $e_k-e_0$ ($k=1,\dots,c-1$), "),
    (r"\[ F=\CertF\equiv\CertFmod\pmod7. \]", r"\[ F=\CertF \] \[ \equiv\CertFmod\pmod7. \]"),
    (r"\[ L=\CertL, \qquad LF\equiv\CertLF=\begin{pmatrix}e_1-e_0\\ e_2-e_0\end{pmatrix}\pmod 7. \]",
     r"\[ L=\CertL, \] \[ LF\equiv\CertLF \] \[ =\begin{pmatrix}e_1-e_0\\ e_2-e_0\end{pmatrix}\pmod 7. \]"),
]
for a, b in WEB:
    assert a in body, a[:40]
    body = body.replace(a, b)
body = expand(body)
abstract = expand(abstract)

PRE = r"""\documentclass{article}
\usepackage{amsmath,amsthm}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{example}[theorem]{Example}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
\begin{document}
"""


def pandoc(tex, extra=()):
    r = subprocess.run(["pandoc", "-f", "latex", "-t", "html", "--mathml", "--wrap=none", *extra],
                       input=PRE + tex + "\n\\end{document}\n", capture_output=True, text=True)
    if r.returncode != 0: sys.exit(r.stderr)
    if r.stderr.strip(): print("pandoc:", r.stderr.strip()[:2000], file=sys.stderr)
    return r.stdout

H = pandoc(body, ["--section-divs"])
ABS = pandoc(abstract)

# ------------------------------------------------------------------------- numbering of theorems
THM = ["theorem", "lemma", "corollary", "proposition", "definition", "example", "remark"]
sec = 0; cnt = 0; out = []; pos = 0
tok = re.compile(r'<section id="([^"]*)" class="level1">|<div(?: id="([^"]*)")? class="(' + "|".join(THM) + r')">\s*<p><(?:strong|em)>([A-Za-z]+) \d+</(?:strong|em)>')
for m in tok.finditer(H):
    out.append(H[pos:m.start()]); pos = m.end()
    if m.group(1) is not None:
        if not m.group(1).startswith("acknowledgements"):
            sec += 1; cnt = 0
        out.append(m.group(0))
    else:
        cnt += 1; num = f"{sec}.{cnt}"
        lab = m.group(2)
        if lab and lab in LAB and LAB[lab][1] != num:
            sys.exit(f"numbering mismatch for {lab}: {num} vs {LAB[lab][1]}")
        ida = f' id="{lab}"' if lab else ""
        out.append(f'<div{ida} class="{m.group(3)} thm"><p><strong>{m.group(4)} {num}</strong>')
out.append(H[pos:]); H = "".join(out)

H = H.replace("<p>NCSTART</p>", '<details class="nc"><summary>Not convinced?</summary>')
H = re.sub(r"<p>NCEND\s*(\S*)</p>", lambda m: "</details>" + (f'<p class="qed-line">{m.group(1)}</p>' if m.group(1) else ""), H)

# section numbers in headings
c1 = 0; c2 = 0
def head(m):
    global c1, c2
    sid, lvl, tag, inner = m.group(1), m.group(2), m.group(3), m.group(4)
    if inner.startswith("Acknowledgements"):
        return m.group(0)
    if lvl == "1": c1 += 1; c2 = 0; n = f"{c1}"
    elif lvl == "2": c2 += 1; n = f"{c1}.{c2}"
    else: return m.group(0)
    return f'<section id="{sid}" class="level{lvl}" data-n="{c1}">\n<{tag}><span class="sec-n">{n}</span> {inner}</{tag}>'
H = re.sub(r'<section id="([^"]*)" class="level(\d)">\s*<(h\d)[^>]*>(.*?)</h\d>', head, H, flags=re.S)

# ---------------------------------------------------------------- links, cites, references
H = re.sub(r"@@A([^;@]*);([^@]*)@@", lambda m: f'<a class="xref" href="#{m.group(1)}">{m.group(2)}</a>', H)
ABS = re.sub(r"@@A([^;@]*);([^@]*)@@", lambda m: f'<a class="xref" href="#{m.group(1)}">{m.group(2)}</a>', ABS)
for T in ("H", "ABS"):
    globals()[T] = re.sub(r"@@C([^;@]*);([^@]*)@@", lambda m: f'<a class="cite" href="#ref-{m.group(1)}">{m.group(2)}</a>', globals()[T])
    globals()[T] = globals()[T].replace("QCITEL", "[").replace("QCITER", "]")

refs_html = []
for key, txt in REFS:
    t = re.sub(r"\\href\s*\{([^}]*)\}\s*\{\\path\{([^}]*)\}\}", r"\\href{\1}{\2}", txt)
    t = t.replace("\\newblock", "").replace("\\path", "\\texttt")
    h = pandoc(t).strip()
    h = re.sub(r"^<p>|</p>$", "", h)
    refs_html.append(f'<li id="ref-{key}">{h}</li>')

# ------------------------------------------------------------------------------------- figures
from figures import FIG_HTML

def figure(m):
    lab, cap, extra = m.group(1), m.group(2), m.group(3)
    kind = "Table" if lab.startswith("tab:") else "Figure"
    num = LAB[lab][1]
    body = FIG_HTML.get(lab, "")
    if lab in ("tab:census", "tab:recon") and extra.strip():
        extra = f'<div class="tablewrap">{extra}</div>'
    return (f'<figure class="fig" id="{lab}" data-fig="{lab}">{extra}{body}'
            f'<figcaption><span class="fig-n">{kind} {num}</span> {cap.strip()}</figcaption></figure>')

H = re.sub(r"<p>FIGSTART@([^@]*)@</p>(.*?)<p>FIGCAPEND</p>(.*?)<p>FIGEND</p>", figure, H, flags=re.S)
H = re.sub(r"<figcaption>(.*?)</figcaption>", lambda m: "<figcaption>" + re.sub(r"</?p>", " ", m.group(1)) + "</figcaption>", H, flags=re.S)
# figures that exist only on the web: inserted right after the proof of the statement they illustrate
WEBFIGS = [
    ("thm:deltamove", "deltaproof", "The geometric bipyramid construction behind Theorem\u00a0{num}, built layer by layer. $\\Delta$: the move across triangle $abc$. $Q$: the equatorial convex quadrilateral $adbc^+$. $B$: the razor-thin bipyramid over $Q$ with apexes $e_\\pm$. $f$: sliding $m$ onto $c$ stretches the four triangles of $Q$ while pinning $\\partial Q$ fast. Cone: every ray from $e_+$ or $e_-$ to $x\\in Q$ sweeps linearly onto the ray to $f(x)$, moving interior points of $B$ (orange) smoothly along while keeping $\\partial B$ and all exterior points (grey) completely still, producing a homeomorphism of $\\mathbb{R}^3$ carrying $[a,b]$ onto $[a,c]\\cup[c,b]$."),
    ("def:dmon", "dmon", "The seven DMON tests illustrated directly on $|w_{36}|$. DMON1: the walk closes back at the origin. DMON2: it never revisits a vertex. DMON3: a rising floor plane, a sliding horizontal strip, and a bead pinpoint the unique lexicographically least vertex as the start $v_0$. DMON4: the opening step $w_0$ (orange) precedes $-w_{n-1}$ (blue) in $\\texttt{e}<\\texttt{w}<\\texttt{n}<\\texttt{s}<\\texttt{u}<\\texttt{d}$; traversing the polygon backwards reverses them and fails. DMON5: axis step counts sorted so $\\#_z\\le\\#_y\\le\\#_x$. DMON6: a curtain unrolls behind a sideways stretch, revealing the blocking vertices inside it. DMON7: at each downward or southward corner pattern, the opposite corner of the unit square is already occupied."),
    ("lem:invariant", "invariant", "Lemma\u00a0{num} in action along the real $n=24$ search for the trefoil of Corollary\u00a0{cor}. As the head advances along the word, each pending obligation displays its candidate sites (rings) together with its guaranteed future witness vertex $v_m$ (filled), tethered to the head by a dotted line until the head arrives and discharges the debt. Below, each horizontal bar tracks one obligation from creation to discharge, and its dot marks the witness index, which never drifts left of the dashed threshold $i+2$."),
]
def close_div(h, start):
    depth = 0
    for m in re.finditer(r"<div\b|</div>", h[start:]):
        depth += 1 if m.group(0) != "</div>" else -1
        if depth == 0: return start + m.end()
    raise SystemExit("unbalanced div")
for wn, (lab, w, cap) in enumerate(WEBFIGS, 1):
    i = H.index(f'<div id="{lab}" class=')
    e = close_div(H, i)
    if H[e:].lstrip().startswith('<div class="proof">'):   # after the proof of a statement; right after a definition
        k = close_div(H, H.index('<div class="proof">', e))
    else:
        k = e
    capH = pandoc(cap.replace("{num}", LAB[lab][1]).replace("{cor}", LAB["cor:trefoil"][1])).strip()
    capH = re.sub(r"^<p>|</p>$", "", capH)
    H = H[:k] + (f'<figure class="fig webfig" data-fig="web-{w}"><div class="widget" data-w="{w}"></div>'
                 f'<figcaption><span class="fig-n">Web figure {wn}</span> {capH} (This figure exists only in the interactive edition.)</figcaption></figure>') + H[k:]
missing = [f for f in FIGS if f not in FIG_HTML and f not in ("tab:census", "tab:recon")]
if missing: print("figures without an interactive body:", missing, file=sys.stderr)

# ------------------------------------------------------------------------------ table of contents
toc = []
for m in re.finditer(r'<section id="([^"]*)" class="level(\d)"[^>]*>\s*<h\d[^>]*>(.*?)</h\d>', H, re.S):
    if m.group(2) == "1":
        t = re.sub(r"<annotation[^>]*>.*?</annotation>", "", m.group(3), flags=re.S)   # the TeX source of the math
        SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
        t = re.sub(r"<msub>\s*<mn>(\d+)</mn>\s*<mn>(\d+)</mn>\s*</msub>", lambda q: q.group(1) + q.group(2).translate(SUB), t)
        toc.append((m.group(1), re.sub(r"<span class=\"sec-n\">[^<]*</span>\s*", "", re.sub(r"<(?!span|/span)[^>]+>", "", t))))
H = H.replace("<p><strong>Acknowledgements</strong></p>", "")

# named operators (\\operatorname) as upright identifiers, without operator spacing
H = re.sub(r'<mo>([A-Za-z]{2,})</mo>', r'<mi>\1</mi>', H)
ABS = re.sub(r'<mo>([A-Za-z]{2,})</mo>', r'<mi>\1</mi>', ABS)

# break opportunities in code: after underscores, and every 6 letters in long lattice words
def wbr(m):
    t = m.group(1)
    t = re.sub(r'_', '_<wbr>', t)
    t = re.sub(r'\b([a-z]{20,})\b', lambda w: '<wbr>'.join(w.group(1)[k:k + 6] for k in range(0, len(w.group(1)), 6)), t)
    return f'<code>{t}</code>'
H = re.sub(r'<code>([^<]*)</code>', wbr, H)

# heading levels: the page title is the only h1; sections h2, subsections h3; LaTeX \\paragraph is a run-in heading
H = re.sub(r'<h4[^>]*>((?:(?!</h4>).)*?)</h4>\s*<p>', lambda m: f'<p><strong class="runin">{m.group(1)}</strong> ', H, flags=re.S)
H = re.sub(r'<h4[^>]*>(.*?)</h4>', lambda m: f'<p><strong class="runin">{m.group(1)}</strong></p>', H, flags=re.S)
H = re.sub(r'<(/?)h2([ >])', r'<\1h3\2', H)
H = re.sub(r'<(/?)h1([ >])', r'<\1h2\2', H)

# every mention of a DMON test carries its definition (hover or focus), outside MathML and tags
DMON_DEF = {
    "1": "DMON1 (closed walk): every letter is one of the six steps, n \u2265 4, and the walk returns to its start.",
    "2": "DMON2 (self-avoiding): the vertices v0, ..., v(n-1) are pairwise distinct.",
    "3": "DMON3 (lowest start): every other vertex is greater than v0 = 0 in the order first z, then y, then x.",
    "4": "DMON4 (direction of travel): w0 < -w(n-1) in the order e < w < n < s < u < d.",
    "5": "DMON5 (sorted axes): #z \u2264 #y \u2264 #x, the numbers of letters on each axis.",
    "6": "DMON6 (curtains): every curtain has an interior point that is a vertex.",
    "7": "DMON7 (corners): at each of the four corner patterns, the fourth corner v(i-1) + w(i) of the square is a vertex.",
}
def dmon_tips(h):
    out, depth = [], 0
    for part in re.split(r"(<[^>]+>)", h):
        if part.startswith("<"):
            if re.match(r"<math\b", part): depth += 1
            elif part.startswith("</math"): depth -= 1
            out.append(part)
        elif depth == 0:
            out.append(re.sub(r"DMON([1-7])\b", lambda m: f'<a class="dmon" href="#def:dmon" title="{html.escape(DMON_DEF[m.group(1)])}">DMON{m.group(1)}</a>', part))
        else:
            out.append(part)
    return "".join(out)
H = dmon_tips(H)
# the DMON links inside the definition itself point nowhere new: plain text there
H = re.sub(r'(<div id="def:dmon".*?</div>)', lambda m: re.sub(r'<a class="dmon"[^>]*>(DMON\d)</a>', r'\1', m.group(1)), H, count=1, flags=re.S)
# a minus sign right after an opening bracket or a comma is a sign, not an operator: no operator spacing
for T in ("H", "ABS"):
    globals()[T] = re.sub(r'(<mo(?: [^>]*)?>[(,]</mo>\s*)<mo>−</mo>\s*<mn>([^<]+)</mn>', r'\1<mn>−\2</mn>', globals()[T])
# short inline formulas keep the punctuation that follows them on the same line
H = re.sub(r'(<math display="inline"(?:(?!</math>).){0,700}</math>)([.,;:)])', r'<span class="mnb">\1\2</span>', H, flags=re.S)

tpl = open(os.path.join(HERE, "template.html")).read()
title_meta = "The knot 5₂ needs 36 steps on the cubic lattice"
toc_html = "\n".join(f'<li><a href="#{i}" data-sec="{k + 1}"><span class="toc-n">{k + 1 if not t.startswith("Acknowledgements") else ""}</span><span class="toc-t">{html.escape(t)}</span></a></li>'
                     for k, (i, t) in enumerate(toc))
page = (tpl.replace("{{ABSTRACT}}", ABS).replace("{{BODY}}", H).replace("{{TOC}}", toc_html)
        .replace("{{REFS}}", "\n".join(refs_html)).replace("{{TITLE}}", title_meta))
# links into the frozen archive get a class, so that the style sheet can colour them
page = re.sub(r'<a href="(' + re.escape(ARCHIVE_URL) + r'/(?:blob|tree)/(?:' + ARCHIVE_SHA + '|' + TOP_SHA + r')/[^"]*)"', r'<a class="src" href="\1"', page)
open(os.path.join(HERE, "index.html"), "w").write(page)
print("index.html:", len(page), "bytes;", len(FIGS), "figures;", len(toc), "sections")
