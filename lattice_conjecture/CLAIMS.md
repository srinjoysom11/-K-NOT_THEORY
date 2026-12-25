# Who works on what

Add a line and push it to `research/arc-index-conjecture` before you start. Work on your own branch `research/<ID>-<short name>`. Do not force-push this branch; if a push is refused, fetch, merge, push again.
Fill in the result when you stop, also if it failed. A claim without news for 7 days is free again.

| ID | Branch | Claimed on (UTC) | Status | Result |
|---|---|---|---|---|
| (example) C4 | research/C4-corners | 2026-12-25 | working / stopped / done | one line and a link |
| C5, C16 | research/arc-index-conjecture | 2026-12-25 | done, needs a referee | gap of 18/5 closed; 117 alpha <= 32 L, two-sided payments; `10_CORRIDORS_AND_117_32.md` |
| C6 (strip payments) | research/arc-index-conjecture | 2026-12-25 | working | aim: slope 4 |
| C5 (cell payments) | research/arc-index-conjecture | 2026-12-25 | done, needs a referee | 34 alpha <= 9 L; `11_CELL_PAYMENTS_34_9.md`; the same file lists the ideas that failed |
| Lean for 34/9 | research/arc-index-conjecture, lean/lattice | 2026-12-25 | working | done: the finite checks (`lemma6`, `lemma6'`, `lemma_words`) and the final arithmetic; `bound_34_9_of` still assumes 3a <= L/2+T+F and 6a <= L+C. Also done: Lemmas 3, 4 and 5' from a model of two strands (`cost_le_payments`). Also done: for a closed polygon every pair of neighbours lies in one chain and the chains cost at most all payments together (`word_chains`). `lattice_bound` proves 34 a <= 9 L from the published theorems and two named open lemmas (`OpenCorners`, `OpenCurve`; the shortening moves and `flip_shortens` are proved; see `lean/lattice/PLAN.md`) |
| Target T + F' + C/6 <= L/3 | research/arc-index-conjecture | 2026-12-25 | withdrawn | fails for infinite strands; the present rule and Theorem 1 with local arguments stop at 3.927 (`11_CELL_PAYMENTS_34_9.md`, Section 7). Open instead: a cutting rule that gains on packing A |
| Sharp or cut (Conjecture S: X <= L/4) | research/arc-index-conjecture | 2026-12-25 | working | `13_SHARP_OR_CUT.md`. Construction argued by hand, inequality only tested. Next: payments by linear program |
| Three strands around a straight piece | research/arc-index-conjecture | 2026-12-25 | working | `13_SHARP_OR_CUT.md`, Section 5: what blocks payments between two strands at 42/11 |
| 6 alpha <= L + C in Lean | research/arc-index-conjecture | 2026-12-25 | done | `six_alpha_le` in `lean/lattice/Lattice/SharpEnd.lean`, from the two published theorems; also 3 alpha <= Len (`three_bound`). For 34/9 only `OpenCurve` is open |
