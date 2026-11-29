#!/usr/bin/env python3
"""Writes runs_table.tex, bounds_table.tex and numbers.tex for len44.tex from the check42 logs.

Logs: research/exact/out/lean42/local/cN.partR_M.log (local runs) and
research/exact/out/lean42/parts/cN.partR_M.log (GitHub Actions). A part counts only if its log has
status=0 and a RESULT line for every target with N < L.
"""
import glob, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "out", "lean42")
PARTS = {30: 4, 32: 16, 34: 64, 36: 256, 38: 1024, 40: 4096, 42: 16384}
TARGETS = [("3_1", 24), ("4_1", 30), ("5_1", 34), ("5_2", 36), ("6_1", 40), ("6_2", 40), ("6_3", 40),
           ("3_1#3_1", 40), ("3_1#-3_1", 40), ("8_19", 42), ("7_1", 44), ("7_2", 44), ("7_3", 44),
           ("7_4", 44), ("7_5", 44), ("7_6", 44), ("7_7", 44), ("8_20", 44)]
UPPER = {"3_1": 24, "4_1": 30, "5_1": 34, "5_2": 36, "6_1": 40, "6_2": 40, "6_3": 40, "3_1#3_1": 40,
         "3_1#-3_1": 40, "8_19": 42, "7_1": 44, "7_2": 46, "7_3": 44, "7_4": 44, "7_5": 46, "7_6": 46,
         "7_7": 44, "8_20": 44}


def tex(k):
    if k == "3_1#3_1":
        return r"$3_1\#3_1$"
    if k == "3_1#-3_1":
        return r"$3_1\#3_1^*$"
    a, b = k.split("_")
    return f"${a}_{{{b}}}$"


def load():
    logs = {}
    for d in ("local", "parts"):
        for f in glob.glob(os.path.join(OUT, d, "c*.part*_*.log")):
            g = re.match(r"c(\d+)\.part(\d+)_(\d+)\.log$", os.path.basename(f))
            if not g:
                continue
            n, r, m = map(int, g.groups())
            t = open(f).read()
            if "status=0 " not in t or "nodes=" not in t:
                continue
            res = dict(re.findall(r"RESULT n=\d+ r=\d+ m=\d+ target=(\S+) ok=(\w+)", t))
            need = [k for k, L in TARGETS if n < L]
            if any(k not in res for k in need):
                continue
            logs[(n, r)] = {
                "m": m, "nodes": int(re.search(r"nodes=(\d+)", t).group(1)),
                "words": int(re.search(r"words=(\d+)", t).group(1)),
                "sec": int(re.search(r"seconds=(\d+)", t).group(1)),
                "res": res, "host": "local" if d == "local" else "actions"}
    return logs


def main():
    logs = load()
    rows, complete, allok = [], {}, {}
    for n in range(4, 44, 2):
        m = PARTS.get(n, 1)
        got = [logs[(n, r)] for r in range(m) if (n, r) in logs and logs[(n, r)]["m"] == m]
        complete[n] = len(got) == m
        nodes = sum(x["nodes"] for x in got)
        words = sum(x["words"] for x in got)
        sec = sum(x["sec"] for x in got)
        fails = sorted({k for x in got for k, v in x["res"].items() if v != "true"})
        allok[n] = fails
        hosts = "/".join(sorted({x["host"] for x in got})) or "--"
        st = "complete" if complete[n] else f"{len(got)} of {m}"
        fl = ", ".join(tex(k) for k in fails) if fails else "none"
        rows.append(f"{n} & {m} & {st} & {nodes:,} & {words:,} & {sec:,} & {hosts} & {fl}\\\\".replace(",", "\\,"))
    with open(os.path.join(HERE, "sec", "runs_table.tex"), "w") as f:
        f.write("\\begin{table}[t]\n\\centering\n\\caption{The runs of \\lean{check42}: for each length $N$, the "
                "number of parts $M(N)$, how many have finished, the total number of search nodes, of returned "
                "words and of seconds (one processor), where they ran, and the targets for which some "
                "\\texttt{RESULT} line is \\texttt{ok=false}.}\n\\label{tab:runs}\n\\small\n"
                "\\begin{tabular}{rrlrrrll}\n\\toprule\n$N$ & $M$ & parts & nodes & words & seconds & host & false\\\\\n"
                "\\midrule\n" + "\n".join(rows) + "\n\\bottomrule\n\\end{tabular}\n\\end{table}\n")
    brows, proved = [], {}
    for k, L in TARGETS:
        ok = all(complete[n] and k not in allok[n] for n in range(4, L, 2))
        proved[k] = ok
        lo = f"{L}" if ok else "--"
        ex = "yes" if ok and UPPER[k] == L else ""
        brows.append(f"{tex(k)} & {L} & {lo} & {UPPER[k]} & {ex}\\\\")
    with open(os.path.join(HERE, "sec", "bounds_table.tex"), "w") as f:
        f.write("\\begin{table}[t]\n\\centering\n\\caption{The targets. $L$: the bound of \\cref{tab:targets}; "
                "proved: $L$ if the computation for the target is complete (all parts of all lengths $N<L$ "
                "finished with \\texttt{ok=true}), else --; polygon: the length of a known polygon; exact: "
                "the two agree.}\n\\label{tab:bounds}\n\\begin{tabular}{lrrrl}\n\\toprule\n"
                "$K$ & $L$ & proved $\\Len(K)\\ge$ & polygon & exact\\\\\n\\midrule\n" + "\n".join(brows) +
                "\n\\bottomrule\n\\end{tabular}\n\\end{table}\n")
    nmax = 2
    for n in range(4, 44, 2):
        if complete[n]:
            nmax = n
        else:
            break
    np = sum(1 for v in proved.values() if v)
    if nmax >= 42:
        status = (f"all parts of all lengths $N\\le42$ are complete, and the lower bounds hold for "
                  f"{np} of the 18 targets.")
    else:
        status = (f"at the time of writing the computation is complete for all $N\\le{nmax}$, which proves the "
                  f"bounds for {np} of the 18 targets; the runs for ${nmax + 2}\\le N\\le42$ are in progress.")
    with open(os.path.join(HERE, "numbers.tex"), "w") as f:
        f.write(f"\\newcommand{{\\RunMax}}{{{nmax}}}\n\\newcommand{{\\RunStatus}}{{{status}}}\n")
    print("complete up to", nmax, "proved", np)


main()
