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

## 2026-12-22: literature check of the trunk rule (idea 2)
- Ozawa, "Waist and trunk of knots" (arXiv 0905.4340), Theorem 1.7: if K is **meridionally small** then
  trunk(K) = 2 bridge(K). trunk(K) = min over Morse positions of the most points a regular level meets. The general
  claim "bridge >= 3 implies trunk >= 6" is NOT proved in Ozawa, Davies-Zupan (1608.00019) or Blair-Ozawa
  (1709.07123). Read on ar5iv; journal numbering may differ.
- Transfer to lattice polygons (my argument, to be checked): perturb each level z = k by putting every local-maximum
  run's peak at k - 2e, every local-minimum run's trough at k + 2e and the through-runs at k. Then every regular level
  meets the polygon in at most max(crossings of the mid-planes k - 1/2, k + 1/2) points. So the most crossed mid-plane
  along each axis is crossed at least trunk(K) times.
- Consequence: for a meridionally small 3-bridge target, every polygon has, along **each** axis, a mid-plane crossed
  at least 6 times. Which targets qualify still needs checking: bridge number, and meridional smallness (small knots
  are meridionally small; Montesinos knots of length 3 are small, Oertel 1984, to verify).
- Limitation: it helps only the 3-bridge targets (8_5, 8_10, 8_16, 9_47 at N = 48 if the bridge numbers are right).
  The 2-bridge majority needs its own rule, otherwise the split cannot give 5x.
- For 2-bridge targets: no essential Conway sphere (an essential one would lift to an incompressible torus in the
  double branched cover, a lens space). So every 4-crossed mid-plane has a rational-tangle side, given primeness. This
  is the hook for idea 5.
