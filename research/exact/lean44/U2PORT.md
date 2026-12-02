# U2PORT: porting the U2 pruning rules to the verified Lean search

Date: 2 Dec 2026. Library `L42/` (the task text says `Lean42/`), executable `check42`, built with
`cd ci && lake build L42 check42` (Lean v4.25.2). The build also passes in `lean44/` itself.

## 1. Summary

* One rule is ported and proved: the per-plane travel test of U2 (`-aotp`, lemma P1 of
  `research/exact/dmon2/DMON2.md`, section 3). It is behind a new flag, `Cfg.aotp` / `RunCfg.aotp`
  (default off). With the flag off, `check42 N R` prints exactly the old output for N = 4, 6, ..., 30
  (stdout and stderr, byte for byte, including node counts; checked with `cmp` on all parts of n = 30).
* The test cuts 7 to 13 percent of the nodes, and only together with the plane test (Lemma 3, `PlaneHyp`,
  prime knots). Without the plane test it cuts nothing (section 5).
* Face and crank are **not** ported. They need new moves in `KnotClass` with Delta-move proofs. I did not
  start them. Section 6 says what is missing. The statements were not weakened and nothing is assumed.
* The node count is not the gap between U2 and Lean (section 4). Lean already visits fewer nodes than U2
  in the comparable configurations. The gap is the cost per node (about 3 times at n = 28).
* No `sorry`, no new axiom, no `native_decide`. `ci/Axioms.lean` prints only `propext`,
  `Classical.choice`, `Quot.sound` for `shortest_found`, `no_short2`, `no_short3`, and for the new
  `shortest_found_aotp`, `aotpOk_gap`, `aotStepP_gap`, `routeNeedC_le`.

## 2. The U2 rules, their proofs, and what Lean has

Measured with `enum_u` of branch `origin/claude/dmon-experiments`, one run per cell. Base flags
`-alt 4 -aotc -aotm -tau 1 -adapt 1 -tourcap 0 -mstonly -ax1d -hk 5 -hkw -walk 8 N/2+2`
(composite-safe: no `-prime`). "Prime" adds `-stair` (plane test, Lemma 3). The ratio is nodes with the
rule divided by nodes without it, at n = 30 (n = 28 in brackets; the rows with a single n were measured only there). The production line of the task has no
`-prime`, so in U2 `-aotp` does nothing there (the code reads `if (AOTP && PRIME)`).

| U2 rule | Paper proof | In L42 before | Node ratio in U2 |
|---|---|---|---|
| `-tau 1` (x-mirror, DMON8) | `L42/NormalForm2.lean`, text in the paper | yes (`TauOK`, `tauStep`) | not measured |
| `-aot -aotc -aotm` (per-axis counts with travel and plane debt) | `L42/SP/Aot.lean`, `Plane.lean` | yes (`aotOk`, `aotOkP`) | not measured |
| `-ax1d` (exact 1-D travel over the choice of a site) | arithmetic | yes (`axNeed`, `minTrav`) | 0.9997 (n = 28): no gain |
| `-mstonly`, `-tourcap 0` (spanning-tree tour test) | arithmetic | no; Lean has the box span `spanNeed` | not measured separately |
| `-hk 5 -hkw` (Held-Karp over single sites) | arithmetic | partly: GW3 has a Held-Karp table (`GW.hk`) | 0.9993 (n = 28): no gain |
| `-walk 8 N/2+2` (GW3 walk bound) | `L42/SP/GW/*` | yes (`gwOk`, window 8 to n/2+2) | without it 30 times more nodes at n = 28 |
| `-adapt 1` (choose the end with fewer letters) | none needed (order only) | yes (`chooseSide`) | without it 1.37 times more nodes (n = 28) |
| `-stair` / `-prime` (plane test, Lemma 3) | `PROOF.md` Lemma 3; Lean takes `PlaneHyp` | yes (`plane`, `rcPlane`) | 0.42 (0.44) |
| `-aotp` (per-plane maximum of debt and travel) | DMON2.md section 3, P1 | **ported now** (`aotp`) | 0.967 (0.944), prime only |
| `-face` (F1: arc of excess at least 4 in the lowest level) | DMON2.md section 1 | no | 0.912 (0.903) |
| `-plane4` (F2: widen the plane debt) | DMON2.md section 2 (uses F1 and Lemma 3) | no | prime: 0.835 (0.853) with `-face` |
| `-crank` (C1: hat obligations) | DMON2.md section 4 | no | 0.965 (0.976) |
| `-face -crank` together | | no | 0.879 (0.880) |
| `-stair -face -plane4 -aotp -crank` | | no | 0.778 (0.781) against `-stair` alone |

So the largest remaining reduction is face (about 9 percent of the nodes), then crank (about 3 to 4
percent). Both are small. Together with plane4 and aotp they give 1.28 times on the prime runs.

## 3. What was ported: the per-plane travel test

**Problem it solves.** On each axis the search must bound from below the letters the missing middle
(the gap) still has to take. `aotOk` uses the travel of the gap walk. `aotOkP` uses the plane debt. Both
are sums over the mid-planes of the axis. The old code takes the larger of the two sums. The new test
takes the larger value plane by plane, and then sums. A sum of maxima is at least a maximum of sums.

**Definition.** Fix an axis. Let `cs` be the levels of the placed chain, c0 and ct the levels of the head
end and the tail end, and [l, h] the least and greatest level among c0, ct and the single-site
obligations (`sglRange`). Let mn = min (lmin cs) l and mx = max (lmax cs) h. These are levels of vertices
of the final polygon. For the mid-plane p + 1/2 with mn <= p < mx:

* `owedP` = `owe (crossL cs p) need`: the placed edges cross the plane `crossL cs p` times. The polygon has
  vertices on both sides, so it crosses it an even number of times, at least `need` times: need = 2, or
  need = 4 when the flag `plane` is on and mn < p and p + 1 < mx (Lemma 3). The gap owes the rest.
* `routeCr p c0 x y ct` = `swc p c0 x + swc p x y + swc p y ct`, where `swc p a b` is 1 if the levels a
  and b lie on different sides of the plane and 0 otherwise. The gap goes from c0 to ct and visits a
  vertex at level l and one at level h, in the order (x, y) = (l, h) or (h, l). Each of the three legs
  that changes sides crosses the plane. The three legs are disjoint stretches of the gap.
* The bound of the axis is `routeNeedC` = the smaller of the two sums over p of
  `max (owedP ...) (routeCr ...)`, one sum for each order. It is at most the gap's letters on the axis,
  because the gap crosses each mid-plane at least as often as the maximum, and one letter on the axis
  crosses exactly one mid-plane. The test `aotpOk` replaces `max (axNeed ...) dx` of `aotOkP` by
  `max (axNeed ...) (routeNeed ...)`, then rounds up to even and checks the sorted counts as before.

**Flags.** `Cfg.aotp` (field 9, default `false`), `RunCfg.aotp : Nat → Bool` (default off), the
configurations `rcAotp` (aotp only, no hypothesis) and `rcPlaneAotp` (aotp with the plane test).
`check42 N R 2` runs `rcAotp`, `check42 N R 3` runs `rcPlaneAotp`; `check42 N R` and `check42 N R 1`
are unchanged. `search42` takes aotp as the ninth argument.

**Files.** `L42/Search.lean` (definitions `swc`, `routeCr`, `owedP`, `routeSum`, `routeNeedC`,
`routeNeed`, `aotpOk`, `aotStepP`; the extra argument `ap` of `headStep` and `tailStep`),
`L42/SP/Aotp.lean` (new, all proofs), `L42/SP/Step.lean`, `L42/SP/Dfs.lean`, `L42/SP/Main.lean`,
`L42/Final.lean`, `L42/Targets.lean`, `L42Check.lean`, `L42Main.lean`, `ci/Axioms.lean`.

## 4. Lean theorems

In `L42/SP/Aotp.lean`:

* `swc_le_crS`, `routeCr_le`: each leg, and the three legs together, are at most the gap's crossings of
  the plane (uses `crS_pos`, `crS_add` of `Plane.lean`).
* `owedP_le`: the gap's crossings are at least `owedP` (uses `total_even`, `total_pos`, `crossL_range`,
  and `PlaneOK` only when `n4 = true`).
* `routeSum_eq`: the one-pass sum used by the program is the pair of sums `routeTot`.
* `routeTot_le`, `routeNeedC_le`: the bound is at most the gap's letters on the axis (`sum_crS_le`,
  `tv_count`). The levels l, h, mn, mx are attained by vertices (`sglRange_ok`, `lmin_mem`, `lmax_mem`).
* `routeNeed_gap`, `aotpOk_gap`, `aotStepP_gap`: the test passes at the node of every `Survive` word.
  Hypothesis: `pln = true → PlaneOK w`, the one that `aotStep_gap` already has. With `plane` off there
  is no hypothesis.

Generalised: `headStep_okA`, `tailStep_okA` (`Step.lean`, with the extra argument `ap`; `headStep_ok` and
`tailStep_ok` keep their statements as the case `ap = false`), `headStep_some`, `tailStep_some`
(`Dfs.lean`, implicit `ap`). `dfs_step`, `dfs_deep`, `dfs_shallow`, `search_complete` keep their
statements and now hold for every `cfg`, including `cfg.aotp = true`. New top-level theorem:
`shortest_found_aotp` (`Main.lean`). `no_short2` and `no_short3` keep their statements; since `runPart`
reads `rc.aotp`, they now cover `rcAotp` (no hypothesis, `no_short2`) and `rcPlaneAotp` (`no_short3`,
needs `PlaneHyp`).

## 5. Measurements

Same machine for all rows (4 shared cores, one process per part, 4 parts at a time). CPU = user seconds,
summed over the parts of the run. Timing noise between repeated runs is about 10 to 20 percent. Nodes are
exact. The words returned and the `RESULT ... ok=` lines are identical between `rcMain` and `rcAotp`, and
between `rcPlane` and `rcPlaneAotp`, for n = 28 and 30 (all parts), and between `rcPlane` and
`rcPlaneAotp` for n = 32 (4519 words, 256 of 256 targets-by-part lines `ok=true`). The words of
`rcPlane` and `rcMain` at n = 30 are the same 1715 words.

| n (parts) | config | nodes | CPU s | nodes against base |
|---|---|---|---|---|
| 28 (1) | `rcMain` | 1 038 988 | 37.1 | 1 |
| 28 | `rcAotp` (aotp, need 2) | 1 038 988 | 43.6 | 1.000 |
| 28 | `rcPlane` | 456 905 | 22.6 | 0.440 |
| 28 | `rcPlaneAotp` | 395 877 | 21.6 | 0.866 against `rcPlane` |
| 30 (4) | `rcMain` | 5 241 857 | 225.6 | 1 |
| 30 | `rcAotp` | 5 241 857 | 251.3 | 1.000 |
| 30 | `rcPlane` | 2 047 603 | 111.4 | 0.391 |
| 30 | `rcPlaneAotp` | 1 900 757 | 116.5 | 0.928 against `rcPlane` |
| 32 (16) | `rcPlane` | 8 873 736 | 564.6 | |
| 32 | `rcPlaneAotp` | 7 671 129 | 538.7 | 0.864 against `rcPlane` |

(The n = 32 runs of `rcMain` and `rcAotp` were not made: they would take about 25 more minutes. Both
n = 32 runs together took 338 s on 4 cores.) Smaller n, `rcPlaneAotp` against `rcPlane`: n = 22 0.947,
n = 24 0.873, n = 26 0.892.

Reading the table:

* Need 2 only (`rcAotp`, no hypothesis): the node counts do not change at all. The travel bound
  (`axNeed`) already implies what the debt of 2 gives. The test costs 10 to 17 percent more time.
  This answers item 1 of "Next steps" in `RESUME.md`: the composite-safe plane bound is free but gives
  nothing. It should stay off.
* With the plane test (need 4, `PlaneHyp`, prime targets only): 7 to 14 percent fewer nodes. CPU time
  changes by about -5 percent (n = 28, 32) to +5 percent (n = 30), which is inside the noise. So the
  gain in nodes is paid for by the cost per node. I did not optimise the test further: it recomputes
  `crossL` for each plane.

**Lean against U2** (one thread each, n = 28, same words): U2 composite 1 398 079 nodes, 12.2 CPU s; Lean
`rcMain` 1 038 988 nodes, 37.1 CPU s. U2 prime 618 496 nodes, 7.7 s; Lean `rcPlane` 456 905 nodes, 22.6 s.
U2 full stack (face, plane4, aotp, crank) 482 873 nodes, 4.5 s; Lean `rcPlaneAotp` 21.6 s. So Lean is 3.0,
2.9 and 4.8 times slower in CPU time, with fewer nodes. The two node counts are not defined in the same
way, but they are of the same size. I could not reproduce "55 times slower, mainly by nodes" at n = 28 or
30. The gap there is the work per node: GW3, lists and boxed integers in Lean against bit masks in C++.
I did not measure n = 42.

## 6. What remains, and why

* **Face (F1, and F2 of plane4).** Needs a new field in `KnotClass`: if a word has an arc in its lowest
  level with excess at least 4, the class contains a shorter word. For `KnotType P` this needs Delta-moves.
  Pushing the arc down one level is available from existing moves: one U-turn insertion (the inverse of
  `removeUturn`, from `Moves.lean` and `Equiv.symm`) and a flip for each further letter of the arc; each
  flip enters a cell of the empty level z0 - 1. What is missing is the second step of the text proof: two
  arcs with the same end points in the empty half-space are equivalent. The text quotes "two unknotted
  arcs in a ball are isotopic". Lean42 has no lattice version of it. It needs an induction on the
  arcs with free-cell conditions at each flip, probably the size of `Square.lean` and `Moves.lean` together.
  Then the search side: runs of placed vertices in the plane z = 0, the excess test, and the proof that
  the shortest word passes it. The expected gain is 9 percent of the nodes (composite), more with
  plane4 (prime).
* **Crank (C1).** Needs a new field (rotate a hat u b^k d by 90 degrees about the line PQ, by Delta-moves
  with the swept set argument), a proof that psi_Z drops by k + 1, a new descent step in
  `L42/NormalForm2.lean` with the case of the axis swap when the counts are equal, new obligations in
  `Search.lean`, and the matching proof in `SP/Step.lean`. Expected gain 3 to 4 percent of the nodes.
* Both rules are small gains for large proofs. For the n = 44 and n = 46 runs the larger gains are in the
  cost per node (section 5), not in these rules. Candidates in the plan: the table-driven per-axis
  counts in GW3 (`-walkc 2`, nodes -13 percent, states -36 percent), `-w3inc`, and arrays instead of
  lists in the hot loop. These need equality proofs, not topology.
* The spanning-tree tour test (`-mstonly`) has no counterpart in Lean (only the box span). I did not
  measure what it would give on top of GW3 and `aotOk`.
