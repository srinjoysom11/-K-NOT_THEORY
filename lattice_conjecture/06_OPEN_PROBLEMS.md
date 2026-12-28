# Open problems

Sign up in `CLAIMS.md` first. Difficulty: 1 = routine, 5 = nobody knows how.

## Now (26 December 2026)
Goal: slope 4. The program of file 17 bounds the cost of the three views by lambda * L, and the slope is 3 / lambda. Slope 4 needs lambda <= 3/4; lambda below 27/34 = 0.7941 for all words already beats the proven 34/9.

| ID | Problem | Difficulty | First step | Finish line |
|---|---|---|---|---|
| **N1** | **Start with file 17, Sections 21.6 and 22.** The window rule fails already for runs of 3, so use one table of offsets (r = 1). Older form: three-strand geometry in the program. Its present value 11/14 comes from a packing that does not exist (file 17, Section 17) | 4 | Flat words, runs <= 3, window heights. Add transfers between a run and the jogs that cross it. Find rows with a SAT solver, for patches of radius 3; `phantom_weave.py` has the geometry | lambda clearly below 11/14 on flat words, or a proof that such transfers cannot do it |
| **N2** | Heights better than the window rule, in the program of file 17, Section 16 | 4 | The search fixes the crossing cell of each cut, so it is only local. Move the offsets in small steps and choose the cells again each time | a table with lambda below 11/14 for runs <= 3 |
| **N3** | Strands that double back in one view | 3 | file 10, Section 4 treats them for the window rule; add their words, joints and chains to `neighbour_lp_mix.py` | the values of file 17, Section 18 for all words |
| **N4** | A better proven bound than 34/9 | 3 | Payments that see 3 edges, with the mix (`neighbour_lp_mix.py 4 3 1 6 - fixed`, hours). See `CLAIMS.md` for the state of this run | lambda < 27/34 for all words (needs N3 and all run lengths), then an exact rational certificate |
| **N5** | Write out the gluing of boxes, and check two references at the source | 2 | file 17, Section 5: Cromwell 1995 (sum formula for alpha), Janse van Rensburg and Promislow 1995, Lemma 1 | a proof without "not written out" |
| **N6** | Pinwheels in a shortest polygon (updated: naive local Swap Lemma of File 16 §7 is refuted in Z^3 by File 18 Thm 4; attack Global Signed Balance `Sigma_signed(P) - Slack_pot(P) <= o(L)` via File 18 Signed Thm 2 instead) | 5 | `18_PARETO_AND_PINWHEEL_BOUNDS.md` and `19_SYNTHESIS_AND_ATTACK_PLAYBOOK.md` Angle A1 | `Sigma_signed(P) - Slack_pot(P) <= o(L)` on least-cost shortest polygons (gives Len >= 4 alpha - 8), or `<= 0` (gives Len >= 4 alpha) |
| **N7** | Try to refute slope 4 | 3 | families K_n with Len/alpha -> s < 4; dense packings whose **best** heights cost more than 3L/4 (`corridors/best_heights/heights_kernel.cpp`) | an explicit family or packing |
| **N8** | Formalize File 18 Theorems 1, 2 (Signed & Unsigned), 2B, and 3 in Lean (`36 alpha <= 9 L + Pi_{>=3}(P)` replaces the conditional two-sides hypothesis with an unconditional quantitative theorem) | 3 | the curve and chain costs are already in `lean/lattice`; port `TABLE_32` and `TABLE_16` (`check_pareto_and_pinwheel.py`) into `CellsAll.lean` / `WordSums.lean` | Lean theorems for `24 * alpha <= 7 * L - C` and `48 * alpha <= 12 * L + Sigma_signed(P)` |

N1 and N2 are needed **together** for slope 4: a real pinwheel breaks the window rule, so geometry alone is not enough. Packings without reversals can break it as well, but all known ones have straight runs of 4 or more (file 17, Section 19). Runs of 3 are already enough to break it (Section 21.6). So use a table of offsets everywhere.

## Older list
Written before the bound 34/9. **Done:** C14 (Lean). **Settled for the bounds themselves:** C1, C2, C5 and C6, because 34/9 and 6 alpha <= L + C are proved in Lean. The targets of C7, C8, C16, C17 (18/5, 10/3 and similar) are below 34/9; keep them only for their ideas. **Still open and useful:** C3, C4, C9, C10, C11, C12, C13, C15, C18, C19, C20.

| ID | Problem | Difficulty | Finish line |
|---|---|---|---|
| **C1** | Referee 6 alpha <= L + C | 2 | a report: every lemma checked by hand, or a concrete error |
| **C2** | Referee 29 alpha <= 9 L | 3 | the same for Section 8 of the paper; start with the lemma on straight steps |
| **C3** | Statement M: one good axis | 5 | proof, or a polygon without a, b, -a of a nontrivial knot with min W > L/4 - 1. Then ask if it is shortest |
| **C4** | Corner density of shortest polygons | 4 | proof that every knot has a shortest polygon with C <= rho L, any rho < 25/29 |
| **C5** | Repair the gap in 18/5 | 4 | heights or extra payments near vertical runs that keep the order. **Extra cost below 0.097 per edge already beats 29/9** (Road 0) |
| **C6** | A payment rule for pairs | 5 | a rule that covers all conflicts, with a certified price. L/4 gives slope 4; anything below 0.431 L beats 29/9 |
| **C7** | Turning under Rule 2 for all words | 3 | a certificate that it is at most 1/4 - delta per edge |
| **C8** | Beat 10/3 with a third bound | 4 | a local bound that costs below 0.3 per edge at `dseendwssednwwsdennw` and at `enu`, with proof |
| **C9** | 6 alpha + 6 <= L + C | 4 | proof, or a counterexample |
| **C10** | Families with small slope | 3 | knots K_n with Len(K_n)/alpha(K_n) -> s < 5; upper bounds by explicit polygons are enough. s < 4 refutes the conjecture |
| **C11** | Exact searches for alpha = 10 and 11 | 3 | composites at length 44; all types up to 48. Talk to the owners of `research/exact` first; this uses their queue |
| **C12** | Interleaved staircases | 3 | an explicit periodic block with all W near L/3, or a proof that none exists |
| **C13** | Links | 2 | which statements hold for non-split links, and what the table for links says. The Hopf link has alpha = 4; its shortest known polygons give the first test |
| **C14** | The first theorem in Lean | 3 | 6 alpha <= L + C from the published Dynnikov-Prasolov theorem. `../lean/ropelength` already has contact framings and the bridge from that theorem |
| **C15** | More data for M and S | 1 | W for the 552 knots with 11 crossings, and for 100 shortest polygons per small knot |
| **C16** | Audit 1/16 vs 1/8 charging & certify Lemma 7 + cut-corners | 3 | full written proof of one-sided clamping + two-sided conflict audit; integer potential certificate on 864-state graph (18/5 two-sided or 15/4 half-cost) |
| **C17** | Global LP for 4-angle Distance-1 corner cutting | 3 | exact local turning + conflict charge on 864/856/3442-state graphs mixed with Theorem 1 (both two-sided and half-cost) |
| **C18** | 2D horizontal m=4 moving average to slope 4 | 4 | forbid length-12 closed loops in automaton + clean (3,1) conflict charge / clamp rule + Theorem 1 LP |
| **C19** | Adaptive height warping Delta_z & S^2-averaged L^1 ropelength | 3 | 15-min Python stress-tests on 249 polygons + stacked crystals + periodic blockers (`09_NEON_FINDINGS_AND_LEADS.md` §3.2, §3.4) |
| **C20** | Dual max-flow / cycle-girth on decoupled W_v^dec | 4 | extract optimal dual cycles of (f_x, f_y, f_z) on polygons & weaves; test whether Empty-Box girth bounds worst cycle profit/len <= 1/4 |

## First steps (older list)
- **C1, C2:** read `02_METHOD_AND_PROOFS.md`, Section 8. Do not start from the scripts. Rebuild the sign conventions yourself on the trefoil.
- **C3:** `cd experiments/lattice_heights && python3 W.py 249` shows the data. Then run `ann` in mode `min` with knotted starting words, not only from the square.
- **C4:** list all ways in which the flip of the corner in `ene` can be blocked. A blocked flip means that P passes through the fourth corner of that square.
- **C5:** draw a vertical run of length 1 with one strand crossing just above its lower end and one just below its upper end.
- **C6:** read WN 13 in `../arc_index/WORKING_NOTES.md`, then `allwords_v2_corrected.cpp`.
- **C7:** `coils.py` computes periods up to 10. Turn its rule into an automaton as in `allwords_v1.cpp`.
- **C8:** write a function word -> cost for the new bound, test the two words, then use the linear program in `lattice_halving/mu.py`.
- **C9:** compare 3_1 and 9_40 at equality.
- **C10:** T(2,n) and twist knots have slope 5 in the table. Try sums, pretzel knots with many parallel columns, and closed weaves that share walls. For alternating knots alpha = c + 2.
- **C12:** use periodic boundary conditions in the linear program of `W.py`.
- **C16–C20:** see `09_NEON_FINDINGS_AND_LEADS.md` for exact definitions, baselines, and 15-minute Python stress-tests.

## Prompt for a new agent
> Work in the repository srinjoysom11/-K-NOT_THEORY. Check out `research/arc-index-conjecture` and read `README.md` at the root and the four files that it lists under "Read next". Your task is problem **[ID]** in `06_OPEN_PROBLEMS.md`. Add a line to `CLAIMS.md` and push it. Then work on your own branch `research/[ID]-[short name]`, started from `research/arc-index-conjecture`.
> Keep these apart in everything you write: proved, exact computation, numerical test, search, idea. Do not announce a constant before the proof is written in full and you have tried to break it. The constants 18/5 and 300/83 are not proved. Assume only published theorems, with references.
> If you get stuck, write down exactly where, add it to `04_DEAD_ENDS.md`, and push. A clear failure is a result.
