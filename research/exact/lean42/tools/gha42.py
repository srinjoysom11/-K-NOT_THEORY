#!/usr/bin/env python3
"""Plan and write GitHub Actions requests for the proof runs of paper 2 (workflow lean42-enum).

The workflow starts when research/exact/lean42/ci/request.json changes on branch
claude/great-einstein-snvnnb.  This script only writes that file and prints the git commands; it never
pushes by itself.  Run it from anywhere inside the repository.

  python3 gha42.py status               which parts of every length are finished (local and Actions logs)
  python3 gha42.py wave N               request for all parts of length N (at most 256 jobs)
  python3 gha42.py wave N --waves 4 --wave 0
                                        split length N into 4 requests of equal size, write the first
  python3 gha42.py missing N            request for the parts of length N that have no finished log
  python3 gha42.py ... --per-job K      parts per job (default: at least 4, and few enough jobs for <= 256)

A part counts as finished when its log (out/lean42/local/cN.partR_M.log or out/lean42/parts/...) has
status=0 and a RESULT line for every target with N < L.  GitHub limits: 256 jobs per request, about 20
jobs at once per account, a job is cancelled after 350 minutes (timeout-minutes) or after waiting 24 hours
in the queue.  So a request should finish its last job within 24 hours of being pushed: with 20 jobs at a
time, jobs * minutes_per_job / 20 < 24 * 60.
"""
import argparse, glob, json, math, os, re, subprocess, sys

ROOT = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True,
                      cwd=os.path.dirname(os.path.abspath(__file__))).stdout.strip()
EXACT = os.path.join(ROOT, "research", "exact")
REQ = os.path.join(EXACT, "lean42", "ci", "request.json")
OUT = os.path.join(EXACT, "out", "lean42")
# rcMain of L42/Targets.lean: number of parts per length
PARTS = {30: 4, 32: 16, 34: 64, 36: 256, 38: 1024, 40: 4096, 42: 16384}
TARGETS = {"3_1": 24, "4_1": 30, "5_1": 34, "5_2": 36, "6_1": 40, "6_2": 40, "6_3": 40, "3_1#3_1": 40,
           "3_1#-3_1": 40, "8_19": 42, "7_1": 44, "7_2": 44, "7_3": 44, "7_4": 44, "7_5": 44, "7_6": 44,
           "7_7": 44, "8_20": 44}
MAXJOBS = 256


def parts_of(n):
    return PARTS.get(n, 1)


def finished(n):
    """part -> (ok, log path) for the finished parts of length n"""
    m = parts_of(n)
    need = {k for k, L in TARGETS.items() if n < L}
    res = {}
    for d in ("local", "parts"):
        for f in glob.glob(os.path.join(OUT, d, f"c{n}.part*_{m}.log")):
            g = re.match(rf"c{n}\.part(\d+)_{m}\.log$", os.path.basename(f))
            t = open(f).read()
            if not g or "status=0 " not in t:
                continue
            got = dict(re.findall(r"RESULT n=\d+ r=\d+ m=\d+ target=(\S+) ok=(\w+)", t))
            if not need <= set(got):
                continue
            res[int(g.group(1))] = (all(got[k] == "true" for k in need), f)
    return res


def write(runs, label):
    jobs = sum(math.ceil(len(r.get("parts", range(r.get("from", 0), r.get("to", r["m"])))) / r["per_job"])
               for r in runs)
    if jobs > MAXJOBS:
        sys.exit(f"{jobs} jobs: more than {MAXJOBS}; raise --per-job or use --waves")
    with open(REQ, "w") as f:
        f.write(json.dumps({"runs": runs}, separators=(", ", ": ")) + "\n")
    print(f"wrote {os.path.relpath(REQ, ROOT)}: {jobs} jobs ({label})")
    print("start it with:")
    print("  git add research/exact/lean42/ci/request.json")
    print(f"  git commit -m 'lean42-enum: {label}'")
    print("  git push origin claude/great-einstein-snvnnb")


def per_job_for(count, given):
    # at least 4 parts per job (a runner has 4 cores, and each job first spends minutes building Lean)
    return given or max(4, math.ceil(count / MAXJOBS))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["status", "wave", "missing"])
    ap.add_argument("n", nargs="?", type=int)
    ap.add_argument("--per-job", type=int, default=0)
    ap.add_argument("--waves", type=int, default=1)
    ap.add_argument("--wave", type=int, default=0)
    a = ap.parse_args()
    if a.cmd == "status":
        for n in range(4, 44, 2):
            m = parts_of(n)
            fin = finished(n)
            bad = sorted(k for k, (ok, _) in fin.items() if not ok)
            st = "complete" if len(fin) == m else f"{len(fin)} of {m}"
            print(f"N={n:2d} parts={m:5d} {st:>14}" + (f"  ok=false in parts {bad[:20]}" if bad else ""))
        return
    if a.n is None:
        sys.exit("give the length N")
    m = parts_of(a.n)
    if a.cmd == "wave":
        lo, hi = a.wave * m // a.waves, (a.wave + 1) * m // a.waves
        pj = per_job_for(hi - lo, a.per_job)
        write([{"n": a.n, "m": m, "per_job": pj, "exe": "check42", "from": lo, "to": hi}],
              f"n = {a.n}, parts {lo}..{hi - 1} of {m}, wave {a.wave + 1} of {a.waves}")
    else:
        fin = finished(a.n)
        miss = [k for k in range(m) if k not in fin]
        if not miss:
            print(f"N={a.n}: all {m} parts are finished")
            return
        pj = per_job_for(len(miss), a.per_job)
        take = miss[:MAXJOBS * pj]
        write([{"n": a.n, "m": m, "per_job": pj, "exe": "check42", "parts": take}],
              f"n = {a.n}, {len(take)} missing parts of {m}" + (f" (of {len(miss)} missing)" if len(take) < len(miss) else ""))


main()
