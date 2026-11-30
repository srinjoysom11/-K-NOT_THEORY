import random, sys, time
from latk import *
from classtest import *
import run_c_lib as RC

def uturn_removals(w):
    n = len(w); vs = vset(list(w))[:-1]; out = []
    if n < 6: return out
    for j in range(n):
        w0, w1, w2 = w[j], w[(j+1) % n], w[(j+2) % n]
        if w2 == (w0 ^ 1) and axis(w1) != axis(w0):
            nv = [v for idx, v in enumerate(vs) if idx not in ((j+1) % n, (j+2) % n)]
            out.append(canon(word_of(nv)))
    return out

def descend(w0, cap=200000):
    cur = closure_cap(canon(w0), cap)
    if cur is None: return None
    while True:
        seeds = set()
        for P in cur:
            for u in uturn_removals(P): seeds.add(u)
        if not seeds: return cur
        nxt = set()
        for s in seeds:
            if s in nxt: continue
            c = closure_cap(s, cap - len(nxt))
            if c is None: return None
            nxt |= c
        cur = nxt

def closure_cap(start, cap):
    seen = {start}; stack = [start]
    while stack:
        w = stack.pop()
        for u in flips(w):
            if u not in seen:
                seen.add(u); stack.append(u)
                if len(seen) > cap: return None
    return seen

def check_class(cl):
    allW = set()
    for P in cl:
        for perm, m in SYMS:
            w2 = [m[a] for a in P]
            c2 = counts(w2)
            if c2[2] <= c2[1] <= c2[0]:
                allW.add(canon(w2))
    best = min(psi(w) for w in allW)
    arg = [w for w in allW if psi(w) == best]
    return len(next(iter(cl))), len(cl), [dmon_all(w) for w in arg]

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    starts = {'unknot': W("enws"), '3_1': W("eeeuuswwdnneeesswwnuwwdd"), '4_1': W('eennuwwwsseeunnnddssueuuwwddds'),
              '5_1': W('eeeuunwwsswdwnneesseeennwwsuuwwddd'), '5_2': W(open('/home/user/-K-NOT_THEORY/research/exact/out/upper_5_2_len36.txt').read().split()[0])}
    tested = 0; fails = 0; skipped = 0; dist = {}
    t0 = time.time()
    for name, w0 in starts.items():
        w = list(w0)
        for step in range(40000):
            nw = RC.random_move(w, rng)
            if nw is None: continue
            w = nw
            if step % 400 != 0 or len(w) > 44: continue
            res = descend(w, cap=60000)
            if res is None: skipped += 1; continue
            m, size, results = check_class(res)
            tested += 1
            key_ = (name, m)
            dist[key_] = dist.get(key_, 0) + 1
            if set(results) != {'pass'}:
                fails += 1; print("FAIL", name, S(w), m, size, set(results))
        print(name, "done", round(time.time()-t0), "tested", tested, "skipped", skipped, "fails", fails, flush=True)
    print(sorted(dist.items()))
