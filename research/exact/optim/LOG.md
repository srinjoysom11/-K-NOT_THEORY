# Experiment log
One entry per experiment: date, idea, prediction, what was run, numbers, verdict (keep / dead / park), why.

## 2026-12-22: profile at N = 48 and walk-window sweep
- Callgrind, N = 48 task 1000, `rcFull`: walk about 70% of instructions, about 700 instructions per walk state;
  71% of walk states at the first walk depth (R1 = 26), which kills 95% of its calls at about 123 states per dead call.
- Sweep of the window's upper end (`-walk 8 H`, H = 26..31 at N = 48, H - 2 at N = 44), user CPU:
  N = 48 task 1000 (light): 6.0 -> 4.1 s at H = 30 (1.5x); task 200000 (heavy, 173 s): 156 to 164 s for every H
  (1.1x at best, nodes unchanged within 1%). N = 44: 1.3x and 1.4x at H = 28 to 30 on light tasks.
- Verdict: dead as a lever. CPU is dominated by heavy tasks, where the window changes nothing. Plan: `WILD_PLAN.md`.

## 2026-12-22: obstacle-aware (BFS) walk distance, `-w3bfs` (idea 3 of WILD_PLAN)
- Prediction: BFS distance to Tl through free cells shrinks walk states by 2x or more.
- Run: BFS recomputed on every walk call, used in `ent_dist` and the scalar `w_h`; complete runs N = 28, 30, 32 plus N = 44 and 48 samples. Words identical (md5) on the complete runs; the samples produced no words, so they only show counts.
- Result: walk states fell 1 to 4% (N = 32: 47.9M -> 46.8M; N = 48 sample 25.05M -> 24.76M), saving 1 to 2% at the depth that holds 72% of the states. CPU rose 1.9x (N = 28), 1.8x (N = 30), 2.8x (N = 32).
- Verdict: dead. Manhattan distance is already almost as good as the true distance in the free region the walk explores, so the polygon already placed rarely blocks the way. This also makes an incremental or shared BFS pointless, since there is almost nothing to share.
- Unexplained: node counts differ very slightly (N = 32: 5,012,728 vs 5,012,571) with identical words; probably witness reuse. Not investigated.
- Patch: `attempts/w3bfs_obstacle_distance.patch`.
