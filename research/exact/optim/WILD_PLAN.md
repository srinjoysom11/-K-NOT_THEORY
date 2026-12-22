# Wild ideas we have to explore (2026-12-22)

Goal: at least 5x CPU at N = 48 (prime targets only; lesser knots may be destroyed). Single ideas measured so far give
at most about 2x, so a 5x needs either a new paradigm (ideas 1, 2) or a stack of two or three 2x ideas (3 to 6).
Every idea below has a **kill test**: the cheapest measurement that would show it cannot pay. Run the kill test first.
Everything that survives must later be provable in Lean, so prefer ideas whose soundness argument is short.

## Where the time goes at N = 48 (measured today, `rcFull`, task 1000, callgrind)
- The walk (GW3: `w3_dfsc`, `w_h`, `w_hc`, `wc_pass` and the inlined setup) is about **70% of instructions**.
- About **700 instructions per walk state**. One task: 214k walk calls, 25M states.
- **71% of walk states are at the first walk depth** (R1 = 26 = N/2 + 2), where the walk kills 95% of calls at
  about 123 states per dead call. Deeper levels kill 66 to 73% at a lower cost.
- Below the walk window almost nothing is spent. The search is "find 1 live node among 20 doomed ones, early".

## The plan, ranked by (ceiling x chance) / cost

### 1. Level-by-level sweep (transfer matrix) instead of depth-first search  [paradigm change]
Self-avoiding polygon counts went from n ~ 30 to n ~ 100 when people switched from enumeration to the finite
lattice method: cost grows with the cross-section, not with the length. Our constraints suit a sweep well.
- The plane lemma is a per-level constraint: every inner mid-plane is crossed at least 4 times, an outer one twice
  with a stair. It gives s_x + s_y + s_z <= 15 at N = 48, so boxes are tiny (for example 6 x 5 x 4).
- `-lib` patterns and flip rules are local (3 x 3 windows): checkable inside a 2 to 3 level window.
- State = crossing points on the current mid-plane + how they pair up below + the last level's cells.
  Memoise states (dynamic programming over levels), split by box shape and per-level crossing counts.
- **Kill test:** for the largest admissible box at N = 48, count the level states that real partial polygons can
  have (sample them from the DFS at N = 36 to 40, project onto the box, count distinct states per level). If the
  count is above about 1e9 per level, it is dead. Also check that survivors stay few enough to list.
- Cost: large (new kernel, new proof). Ceiling: orders of magnitude.

### 2. Knot-theoretic splits: 2-bridge targets vs 3-bridge targets  [new lemmas]
At N = 48 the open targets are 8_1, 8_2, 8_4, 8_6, 8_8, 8_9, 8_11, 8_13, 8_14 (2-bridge, to verify) and 8_5, 8_10,
8_16, 9_47 (3-bridge, to verify). Each class gets its own run with rules the other class does not satisfy.
- **3-bridge class, "trunk" rule:** recalled result (Ozawa, "Waist and trunk of knots", 2010; VERIFY the exact
  statement before using it): a knot has trunk < 6 only if it is 2-bridge. Then every polygon of a 3-bridge target
  has, along each axis, a mid-plane crossed at least 6 times. That is a hard per-axis requirement on budgets.
- **2-bridge class, "small knot" rule:** 2-bridge knots contain no closed essential surface (Hatcher-Thurston), so
  every 4-times-crossed mid-plane is an inessential Conway sphere: one side is a rational tangle (VERIFY, including
  the boundary-parallel case). Turn this into a rule with idea 5 (a table of the shortest lattice rational tangles).
- **Kill test:** at N = 40 to 44 take all survivors (or the N = 42 word list) of 6- and 7-crossing types, sort by
  bridge number, and check how many nodes each class's rule would cut at the first walk depth, using a cheap
  prototype that only checks the budgets. If neither class loses at least 3x nodes, the split cannot pay.

### 3. Obstacle-aware distances in the walk, amortised  [bound]  **DEAD 2026-12-22** (states -1 to 4%, CPU 2x worse; see LOG.md)
Manhattan distance ignores the polygon already placed. A BFS from the tail end through free cells is a valid lower
bound for every descendant that only extends the head (cells only become occupied), so one BFS can serve all
children and grandchildren on the same side.
- **Kill test (running):** recompute the BFS on every call and count walk states. If states fall less than 2x at
  N = 44 and 48, drop it. If they fall more than 3x, make the BFS incremental and shared.

### 4. Two-sided kill masks: a cheap version of the lookahead that gave 4.4x to 5.7x fewer nodes  [search order]  **DEAD 2026-12-22** (perfect choice saves no tests; LOG.md)
The lookahead picked the better end but paid for full tests on both ends. The walk already records which of the
head's first steps are dead (`w_dead1`). Running the same walk backwards (from Tl to Hd) gives the dead first steps of
the tail at almost no extra cost. Then choose the end with fewer live children, which costs no extra tests.
- **Kill test:** log both masks for one N = 32 run and replay the lookahead's choices. If the masked choice agrees
  with the lookahead less than 70% of the time, drop it.

### 5. Rational-tangle tables across 4-crossed planes  [new lemma family]
Enumerate once, by machine, the shortest lattice realisation of every 2-string tangle in a half-space with given
boundary points and up to about 14 edges, sorted by tangle type. Rules: (a) if one side of a 4-crossed plane is
rational and longer than the table's shortest for its type and boundary, the polygon is not shortest (prime and
2-bridge targets); (b) with c(K) >= 8, the two sides together need at least 8 crossings, so a short rational side
forces a long other side.
- **Kill test:** at N = 36 to 40, how often is a 4-crossed plane present with a side of at most 14 edges at the
  first walk depth? Below 30% of nodes, the ceiling is too low.

### 6. Make the walk 3x cheaper per state  [engineering, stacks with everything]
700 instructions per state is a lot. Candidates: the 64-lane heuristic min over sites computed for every neighbour
(cache per (cell, mask) already exists, but misses are costly); AVX2 build (`target-cpu`); bitboard occupancy inside
the walk's box; fewer sites per obligation by dominance (site A dominates B if every walk through B can be rerouted
through A within budget); bit-parallel layered reachability when k (number of obligations) is 0 or 1.
- **Kill test:** histogram of k and of sites per call at the first walk depth. If most calls have k <= 1, the
  bit-parallel BFS replaces the DFS outright.

### 7. Use the full symmetry group  [exact factor]  **PARKED** (1.7x to 2.6x redundancy, decidable only at leaves; LOG.md)
Check how much of the 48 cube symmetries x 2N rootings the normal form already quotients. If it uses only a subgroup,
up to the missing index is available (tau already gives 2).
- **Kill test:** at N = 30, expand the 46 survivors by all symmetries and rootings, count orbits and compare with
  46. If every orbit has a single representative already, it is dead.

### 8. Autopsy of walk-alive doomed nodes at the first walk depth  [discovery engine]
GW3 was found by an autopsy. Repeat it at N = 40 to 44: for nodes whose walk passes but whose subtree is empty, take
the walk's witness, append it, and record which test kills it and where. The most frequent killer that the walk does
not see is the next rule to build into the walk.

### 9. Crossing-number bounds per projection, near the leaves only
Every axis projection of a target has at least 8 crossings (with a small tilt). Prefix bounds failed (D4), but near
the leaves (r <= 12) the gap is short and can add only a few crossings. **Kill test:** fraction of nodes at r <= 12
whose current projection crossings + an upper bound from the gap is below 8.

## Running now
- Walk-window sweep at N = 44 and 48 (where the walk starts); results go to `LOG.md`.
- Nothing else yet; ideas 1 and 2 are next.

## Rules for working through this list
Kill tests first, in parallel. Record every result in `LOG.md` (prediction, numbers, verdict), even dead ones.
An idea may only go further if its kill test shows a ceiling of at least 3x on its own, or 2x combined with another
surviving idea. Complete runs with the same words (`tools/knots.py`) at N = 28 to 32 plus samples at N = 44 and 48
decide; nodes alone never decide.
