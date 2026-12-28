# Who works on what

Add a line and push it to `research/arc-index-conjecture` before you start. Work on your own branch `research/<ID>-<short name>`. Do not force-push this branch; if a push is refused, fetch, merge, push again.
Fill in the result when you stop, also if it failed. A claim without news for 7 days is free again.

| ID | Branch | Claimed on (UTC) | Status | Result |
|---|---|---|---|---|
| (example) C4 | research/C4-corners | 2026-12-25 | working / stopped / done | one line and a link |
| C5, C16 | research/arc-index-conjecture | 2026-12-25 | done, needs a referee | gap of 18/5 closed; 117 alpha <= 32 L, two-sided payments; `10_CORRIDORS_AND_117_32.md` |
| C6 (strip payments) | research/arc-index-conjecture | 2026-12-25 | stopped, replaced by file 17 | aim: slope 4 |
| C5 (cell payments) | research/arc-index-conjecture | 2026-12-25 | done, needs a referee | 34 alpha <= 9 L; `11_CELL_PAYMENTS_34_9.md`; the same file lists the ideas that failed |
| Lean for 34/9 | research/arc-index-conjecture, lean/lattice | 2026-12-25 | **done** 2026-12-26 | `Lattice.Cut.thirty_four` in `lean/lattice/Lattice/CutFinal.lean`: 34 alpha <= 9 Len for nontrivial knots, from the two published theorems alone |
| Target T + F' + C/6 <= L/3 | research/arc-index-conjecture | 2026-12-25 | withdrawn | fails for infinite strands; the present rule and Theorem 1 with local arguments stop at 3.927 (`11_CELL_PAYMENTS_34_9.md`, Section 7). Open instead: a cutting rule that gains on packing A |
| Sharp or cut (Conjecture S: X <= L/4) | research/arc-index-conjecture | 2026-12-25 | stopped | `13_SHARP_OR_CUT.md`. Construction argued by hand, inequality only tested. As stated it is false for strands (file 13, Section 6); replaced by Conjecture N, `15_NORMAL_FORM.md` |
| Three strands around a straight piece | research/arc-index-conjecture | 2026-12-25 | stopped, now N1 | `13_SHARP_OR_CUT.md`, Section 5: what blocks payments between two strands at 42/11 |
| 6 alpha <= L + C in Lean | research/arc-index-conjecture | 2026-12-25 | done | `six_alpha_le` in `lean/lattice/Lattice/SharpEnd.lean`, from the two published theorems; also 3 alpha <= Len (`three_bound`). |
| Two sides / pinwheel lemma (slope 4) | research/arc-index-conjecture | 2026-12-26 | open | `16_TWO_SIDES.md`. Slope 4 follows if straight joints pay on at most two sides (finite part checked in integers). Open: Swap Lemma (Section 7), Blocker Lemma (Section 8). Fixed-amount payment rules failed (Section 9) |
| Better height rule (slope 4) | research/arc-index-conjecture | 2026-12-26 | open, best lead | `17_BEST_HEIGHTS.md`. Best heights cost far less than the window rule at pinwheels and give alpha(K) exactly on 48 of 48 views of small knots. Needed: a rule that can be bounded |
| N4 (payments with 3 edges of context, runs up to 4) | research/arc-index-conjecture | 2026-12-26 | stopped, free | runs hit the time limit: slope at most 3.790 (runs up to 4), 3.852 (up to 3); not finished; floating point, no reversals. Results in `17_BEST_HEIGHTS.md`, Section 18 |
| N1 (three-strand geometry) | research/arc-index-conjecture | 2026-12-26 | working | window heights refuted for runs of 3 (file 17, Section 21.6); now: one table that keeps every single strand at 3/4 (Sections 22.4, 22.5: finite window form) |
| Strand limits (file 17, Section 23): mix with 6 alpha <= L + C, then reversals with the clamp of file 19 | research/arc-index-conjecture | 2026-12-28 | working | all strands without reversals at 1.0585 (needed: below 1.0588), floating point; mix in progress |
