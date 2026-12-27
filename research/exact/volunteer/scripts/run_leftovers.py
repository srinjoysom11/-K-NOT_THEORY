#!/usr/bin/env python3
"""Run the unfinished tasks of a range campaign on this machine, with no time limit.

    python3 run_leftovers.py N52-rc                 # every task the ledger still lists as remaining
    python3 run_leftovers.py N36-rc --tasks 0,5,9   # only these

For tasks longer than a GitHub job may run.  It uses the campaign's own pinned u2rs and check42 (sha256 checked),
one task per core, and can be stopped and started again: finished tasks are kept in <campaign>-leftovers/.
Linux on x86-64 (the released binaries).  The results are NOT attested, so the collector does not take them; keep the
folder and hand it to the operator as the evidence for these tasks.
"""
import argparse, concurrent.futures, hashlib, json, os, pathlib, re, subprocess, sys, time, urllib.request

REPO = "chai314/-K-NOT_THEORY"
RAW = f"https://raw.githubusercontent.com/{REPO}/vol/ledger/research/exact/volunteer"

def get(url):
    with urllib.request.urlopen(url, timeout=120) as r:
        return r.read()

def binary(folder, name, pin):
    path = folder / name
    if not path.exists() or hashlib.sha256(path.read_bytes()).hexdigest() != pin["sha256"]:
        data = get(pin["url"])
        if hashlib.sha256(data).hexdigest() != pin["sha256"]:
            sys.exit(f"{name}: the download does not have the pinned sha256")
        path.write_bytes(data)
    path.chmod(0o755)
    return str(path.resolve())

def run(task, c, u2rs, check42, folder):
    done = folder / f"task-{task}.json"
    if done.exists():
        return json.loads(done.read_text())
    r, n, total = c["runner"], c["N"], c["total_tasks"]
    cmd = [u2rs, str(n), "--preset", r["preset"], "-threads", "1", "-perm", r.get("perm") or "identity",
           "-range", str(task), str(task + 1)]
    if r.get("split"):
        cmd += ["-split", str(r["split"])]
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    err = p.stderr
    last = lambda pat, d="0": (re.findall(pat, err) or [d])[-1]
    if p.returncode or last(r"total_tasks=(\d+)") != str(total) or f"hi={task + 1}" not in err:
        raise RuntimeError(f"task {task}: u2rs exit {p.returncode}: {err[-400:]}")
    first = lambda pat: (re.findall(pat, err) or ["0"])[0]
    chk = subprocess.run([check42, "--sep-range", str(n), str(task), str(task + 1), str(total), str(c["P"]),
                          last(r"nodes=(\d+)"), first(r"calls=(\d+)"), first(r"dead=(\d+)"), first(r"states=(\d+)")],
                         input=p.stdout, capture_output=True, text=True)
    results = re.findall(r"target=(\S+) ok=(true|false)", chk.stderr)
    if chk.returncode or not results:
        raise RuntimeError(f"task {task}: check42 exit {chk.returncode}: {chk.stderr[-400:]}")
    rec = {"task": task, "seconds": round(time.time() - t0), "nodes": int(last(r"nodes=(\d+)")),
           "words": p.stdout.split(), "not_separated": [t for t, ok in results if ok == "false"],
           "targets": len(results), "u2rs_sha256": r["u2rs"]["sha256"], "check42_sha256": r["check42"]["sha256"]}
    tmp = done.with_suffix(".tmp")
    tmp.write_text(json.dumps(rec))
    tmp.replace(done)
    return rec

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("campaign")
    ap.add_argument("--tasks", help="comma-separated task numbers (default: all remaining)")
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    a = ap.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9-]{1,40}", a.campaign):
        sys.exit("bad campaign id")
    c = json.loads(get(f"{RAW}/campaigns/{a.campaign}/campaign.json"))
    folder = pathlib.Path(f"{a.campaign}-leftovers")
    folder.mkdir(exist_ok=True)
    u2rs = binary(folder, "u2rs", c["runner"]["u2rs"])
    check42 = binary(folder, "check42", c["runner"]["check42"])
    if a.tasks:
        tasks = [int(x) for x in a.tasks.split(",")]
    else:
        st = json.loads(get(f"{RAW}/ledger/{a.campaign}/status.json"))
        tasks = [i for lo, hi in st["remaining"] for i in range(lo, hi)]
    print(f"{len(tasks)} task(s), {a.jobs} at a time", flush=True)
    bad = failed = 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        futures = [pool.submit(run, t, c, u2rs, check42, folder) for t in tasks]
        for k, f in enumerate(concurrent.futures.as_completed(futures), 1):
            try:
                rec = f.result()
            except Exception as e:
                failed += 1
                print(e, flush=True)
                continue
            bad += bool(rec["not_separated"])
            note = f"  NOT SEPARATED: {rec['not_separated']}" if rec["not_separated"] else ""
            print(f"{k}/{len(tasks)} task {rec['task']}: {rec['seconds']} s, {len(rec['words'])} words{note}", flush=True)
    print(f"finished: {len(tasks) - failed} run, {failed} failed, {bad} with a word not separated")
    sys.exit(1 if failed or bad else 0)

if __name__ == "__main__":
    main()
