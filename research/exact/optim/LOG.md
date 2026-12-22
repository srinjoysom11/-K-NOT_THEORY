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

## 2026-12-22: plane statistics on target witnesses and N = 44 words (`tools/planes.py`)
- Budget c_a >= 4 s_a - 4: no violation in 193,041 N = 44 words, min40, min44, or any prime witness (only the
  composites 3_1#4_1, 3_1#5_1, 4_1#4_1 violate it, as expected).
- Witness span sums s_x + s_y + s_z: 9 to 14 (mostly 12, 13).
- Trunk claim (3-bridge => a mid-plane crossed >= 6 times on every axis): holds on all 11 prime 3-bridge witnesses
  (8_5, 8_10, 8_15..8_21, 9_42, 9_47; bridge numbers from KnotInfo 2026.12.16). Fails on the 3-bridge composites
  (out of scope). Minimal 6-crossing polygons (min40, 2-bridge): all 546 have every plane crossed <= 4 times; the
  2-bridge witnesses 7_5, 8_6, 8_8, 8_12, 8_14 have a 6-crossed plane. So "2-bridge => trunk 4 in every axis" is false
  for polygons.
- Level-sweep state estimate (crossing positions x pairings, best axis, worst plane): targets at L = 50 at most
  2.66e6 states per level, L = 52 (8_17, 8_18) 8.9e6; N = 44 words: median 3.2e4, max 2.66e6. Best-axis max k:
  4 (73%), 6 (27%), 8 (46 words of 193k). This does not count the extra state a sweep needs (length used, level
  contents for local rules), so it is a lower bound, but it is small enough to keep idea 1 alive.

## 2026-12-22: symmetry check of the output (`tools/sym.py`, idea 7)
- Words / classes under the 48 cube symmetries (mirrors allowed: a mirror has the same length): rcFull N = 30:
  46 / 18 (2.6); N = 32: 221 / 127 (1.7); rcMain N = 30: 2782 / 836 (3.3). Re-rooting and reversal are already
  factored out (no two words are rotations or reversals of each other).
- Already broken: axis order (c_z <= c_y <= c_x in `child_count_ok`), x-mirror (`tau`). Not broken: y- and
  z-reflections, permutations of axes with equal counts.
- Idea for breaking them compatibly with the psi normal form: corner flips preserve every per-plane crossing count,
  so "the z crossing profile is lexicographically <= its reverse" (same for y) is compatible with Lemma 2. But the
  profile is known only at the end, so it prunes at the leaves, not in the tree. Ceiling at most about 2.6x and
  probably far less. Parked unless an early-decidable invariant turns up.

## 2026-12-22: walk-call histograms (`attempts/walk_histograms.patch`, instrumentation only)
- kk (obligations kept by the walk) is at the cap GWKU = 6 in essentially every call at N = 48 (100.0% of states;
  99.4% at N = 32 with kk >= 2). Sites per call: 4 to 7 at N = 48. Dead calls hold 61 to 90% of walk states.
- Heavy N = 48 task (200000): 5.5M calls, only 43% dead, 54 states per call; light task: 85% dead.
- w_hc: 3.3 lookups per state, miss rate 0.28 to 0.50 (each miss computes the 16-lane heuristic).
- Consequence: obligations beyond the 6 smallest are dropped at N = 48, so the walk is weaker than it could be.
  Test: raise the cap (running, Haiku agent E).

## 2026-12-22: idea 4 (two-sided kill masks) killed by old data
- C++ DMON3 lead 2: full probes of both ends cost 18.5M test evaluations against 9.5M for the cheap count-based end
  choice (`-adapt 1`) at n = 28. Half of 18.5M (the chosen end) is about the same as 9.5M, so even a perfect end
  choice performs as many tests as the cheap one. The 4.4x to 5.7x "fewer nodes" counts only passing children.
  A cheap predictor of that choice cannot save tests either. Dead.

## 2026-12-22: crossing-profile split (class A: every plane <= 4 crossings; class B: some plane >= 6)
- Prediction: an exact partition where both halves are much cheaper than the whole (class B pays 2 more steps of
  debt), giving a factor growing with N.
- Result (`attempts/crossing_profile_split.patch`): union of A and B keeps every knot class (missing 0 at
  N = 28, 30, 32), but plain / (A + B) is 0.49 to 0.65 in CPU and 0.53 to 0.54 in nodes, flat in N, and 0.51 to 0.53
  on the N = 48 samples. A alone prunes 1 to 2% of nodes, B 10 to 15%.
- My first rule for B (flat +2 debt when no plane has 6 yet) was unsound: a plane at 5 crossings mid-search with
  1 owed needs no extra. It lost classes at every N. The agent used x = min over planes of max(0, 6 - c - owed).
- Verdict: dead. The plane debt is not where the doomed subtrees die, so tightening it by 2 buys little.

## 2026-12-22: raise the walk's obligation cap (`-gwk K`, default 6 = old behaviour)  **LEAD**
- Before the cap, the number of non-dominated obligations per walk call at N = 48 is mostly 7 to 9 (mode 8, max 17);
  91% of calls were truncated to 6. At N = 32, 68% of calls have <= 6, so the cap rarely matters there.
- Change: obligation bits moved out of `cinf` into a per-cell u16 `cobl`; subset tables sized 1 << 10; keys widened.
  `-gwk 6` is byte-identical to the old binary (N = 28, 30: same stdout, same nodes).
- Same word lists (md5) for K = 6, 7, 8, 10 at N = 28, 30, 32: keeping more obligations is the same relaxation, stronger.
- N = 48 task list is unchanged by the flag (324,710 tasks, same prefix nodes), so -range samples are paired.
- CPU (single runs, noise about 10 to 25%): N = 48 heavy task 200000: K=6 112 s, K=7 37 s, **K=8 9 to 13 s**, K=10 15 to
  20 s (nodes 11.4M -> 0.81M at K=8). N = 48 light 1000..1002: 6.5 -> 4.9 s. N = 44 150000..150010: 2.1 -> 1.8 s.
  N = 32 complete: 15 to 40% slower for K >= 7 (subset-table build dominates).
- Next: a spread sample at N = 48 (running), complete runs at N = 34 and 36 for knot types, crossover N, and a cheaper
  table build so that K = 10 pays.

### -gwk 8 vs 6, paired spread samples (`-perm affine-phi-v1`, same task list), user CPU
| N | sample | K = 6 | K = 8 | speedup | nodes | output |
|---|---|---|---|---|---|---|
| 36 | complete | 580 s | 577 s | 1.0x | 83.9M -> 71.4M | 4 classes, missing 0 extra 0 |
| 44 | 40 tasks of 311,643 | 43.9 s | 13.8 s | 3.2x | 3.96M -> 1.28M | 3 classes, same |
| 48 | 20 tasks of 324,710 | 2084 s | 520 s | **4.0x** | 210.6M -> 29.9M | 99 words, identical sha256 |
The gain grows with N (crossover about N = 36). Next: K = 9 and wider walk windows on top (running).

### Re-timing under equal, light load (2026-12-22), N = 48, same 20 spread tasks
- K = 6 baseline 1650 s; K = 8: 387 s (4.26x); K = 8 with `-walk 8 30`: 373 s (4.42x); identical words (sha 7e828de0).
- Earlier figures (2084 s baseline, 5.06x) were inflated by a heavier load on the baseline run. Window 32/34 vs 30 differ
  only by noise (same nodes). K = 9: no better than K = 8; K = 9 + window 30: 485 s under heavy load (nodes 18.5M).
- Profile of the heavy task at K = 8, window 30: walk setup (subset tables `bv_row`/`min_chunk`, `wc_entry`, bounds
  checks) is about half of all instructions; next: reuse tables across calls (agent H), choose which obligations to
  keep (agent I).
- Released rcMain vs rcFull, complete N = 36: 2612 s vs 580 s (4.5x), same 4 knot classes.

## 2026-12-22: which obligations the walk keeps (`-gwsel M`, default 0 = fewest sites)  **LEAD**
- Any subset of the pending obligations is a sound relaxation, so the choice only affects strength and speed.
- M = 2 (greedy spread: start from the obligation whose nearest site needs the longest detour, then repeatedly add the
  one whose nearest-to-path site is farthest from those taken) is best. Word sets identical to M = 0 at N = 30, 32.
- Paired N = 48 sample (20 spread tasks, window 30), first timing at load about 2.3: K = 7 M = 2: 273 s; K = 8 M = 2:
  285 s; K = 9 M = 2: 335 s; against K = 6 baseline 1650 s: **6.0x / 5.8x / 4.9x**, identical words (sha 7e828de0).
  Equal-load re-timing and a complete N = 36 check are running.

## 2026-12-22: reuse walk subset tables across calls (`-bvcache`, patch against 842bc10b^)
- Exact key: w_m, kk, obligation masks, per-site coordinates, cover bits, entry distance, six free-neighbour flags.
  Hit rate with an 8-entry LRU: 22% (N = 32 complete), 70% (heavy N = 48 task).
- Output identical in all 12 comparisons. CPU: -16% on the heavy N = 48 task at K = 8 (-8% at K = 10), no change on
  the other samples or on complete N = 32. Parked: small, and the patch predates -gwsel (needs porting).

## 2026-12-22: `--preset rcFast` = rcFull + `-gwk 7 -gwsel 2 -walk 8 N/2+6`  **5.7x over rcFull at N = 48**
Paired N = 48 sample (`-perm affine-phi-v1 -range 0 20`), all variants run at the same time, user CPU:
| variant | CPU | nodes | vs rcFull |
|---|---|---|---|
| rcFull (K = 6) | 1485 s | 210.6M | 1.0x |
| K = 8, gwsel 2, window 30 | 274 s | 17.9M | 5.4x |
| **K = 7, gwsel 2, window 30 (rcFast)** | **262 s** | 20.5M | **5.7x** |
Output words identical (sha 7e828de0). Complete N = 36: rcFast 424 s vs rcFull 580 s (1.37x), same 4 knot classes,
1844 counted words. Against the released rcMain: rcFull is 4.5x at N = 36, so rcFast is roughly 25x at N = 48
(product of measured factors; not measured directly). rcFast output = the explicit flags, byte for byte (N = 28, 30).
Soundness: same relaxation as rcFull with more (and differently chosen) obligations kept, which only strengthens the
walk bound; no new assumption.
