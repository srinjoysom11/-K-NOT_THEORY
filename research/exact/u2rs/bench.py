#!/usr/bin/env python3
"""Benchmark helper for bench.sh: wall time and peak memory of C++ enum_u against u2rs.
Each job is (n, M, [parts]); the parts of one job run as separate processes, all at the same time
(one process per core). The median of REPS repetitions is reported per part."""
import os, subprocess, sys, time, statistics

HERE = os.path.dirname(os.path.abspath(__file__))
CPP = os.path.join(HERE, "ref", "enum_u")
BINS = [("rust-generic", os.path.join(HERE, "bin", "u2rs-generic")),
        ("rust-v2", os.path.join(HERE, "bin", "u2rs-v2")),
        ("rust-native", os.path.join(HERE, "bin", "u2rs-native"))]


def prod(n):
    return ("-alt 4 -stair -tourcap 3 -aotc -aotm -face -plane4 -aotp -crank -adapt 1 -tourcap 0 -mstonly -ax1d "
            "-hk 5 -hkw -cycleaf -tau 1 -tauz 1 -tauax 1 -walk 8 %d -gwv 1 -walkc 2 -pre1 -w3ent 2 -w3nb 4 "
            "-w3inc 2 -walk 8 %d" % (n // 2, n // 2 + 2)).split()


def run_parts(binary, n, m, parts, threads):
    """start all parts at once; return {part: (wall, maxrss_kb)}"""
    procs = {}
    for r in parts:
        cmd = [binary, str(n)] + prod(n) + ["-threads", str(threads), "-part", str(r), str(m)]
        t0 = time.monotonic()
        p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        procs[p.pid] = (r, t0)
    res = {}
    while procs:
        pid, status, ru = os.wait4(-1, 0)
        r, t0 = procs.pop(pid)
        res[r] = (time.monotonic() - t0, ru.ru_maxrss, ru.ru_utime + ru.ru_stime)
    return res


def main():
    reps = int(os.environ.get("REPS", "3"))
    jobs = []
    # mode (a): one process per part, 4 in parallel
    jobs.append(("a", 30, 4, [0, 1, 2, 3], 1, reps))
    jobs.append(("a", 32, 4, [0, 1, 2, 3], 1, reps))
    jobs.append(("a", 34, 4, [0, 1, 2, 3], 1, reps))
    jobs.append(("a", 36, 4, [0, 1, 2, 3], 1, max(1, reps - 1)))
    # mode (b): one process, -threads 4, the whole search
    jobs.append(("b", 34, 1, [0], 4, reps))
    if len(sys.argv) > 1 and sys.argv[1] == "quick":
        jobs = [("a", 30, 4, [0, 1, 2, 3], 1, 1)]
    names = [("c++", CPP)] + BINS
    rows = []
    for mode, n, m, parts, th, rp in jobs:
        data = {nm: {r: [] for r in parts} for nm, _ in names}
        for rep in range(rp):
            for nm, b in names:
                if not os.path.exists(b):
                    continue
                res = run_parts(b, n, m, parts, th)
                for r, (w, kb, cpu) in res.items():
                    data[nm][r].append((w, kb, cpu))
        for r in parts:
            base = statistics.median([x[0] for x in data["c++"][r]])
            line = [mode, str(n), "%d/%d" % (r, m), str(th)]
            line.append("c++ %.2fs %dMB" % (base, max(x[1] for x in data["c++"][r]) // 1024))
            for nm, _ in BINS:
                if not data[nm][r]:
                    continue
                w = statistics.median([x[0] for x in data[nm][r]])
                cp = statistics.median([x[2] for x in data[nm][r]]); cb = statistics.median([x[2] for x in data["c++"][r]])
                kb = max(x[1] for x in data[nm][r])
                line.append("%s %.2fs %dMB wall x%.2f cpu x%.2f" % (nm, w, kb // 1024, w / base, cp / cb))
            print(" | ".join(line), flush=True)
        tot = {nm: sum(statistics.median([x[0] for x in data[nm][r]]) for r in parts) for nm, _ in names if data[nm][parts[0]]}
        print("   sum over parts (mode %s n=%d): " % (mode, n) + ", ".join("%s %.2fs (x%.3f)" % (k, v, v / tot["c++"]) for k, v in tot.items()), flush=True)


main()
