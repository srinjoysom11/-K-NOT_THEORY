# Open problems

Sign up in `CLAIMS.md` first. Difficulty: 1 = routine, 5 = nobody knows how. IDs L1 to L5 in `../handoff/05_OPEN_PROBLEMS.md` are older and shorter versions; use the IDs here.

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

## First steps
- **C1, C2:** read `02_METHOD_AND_PROOFS.md`, Section 8. Do not start from the scripts. Rebuild the sign conventions yourself on the trefoil.
- **C3:** `cd ../handoff/experiments/lattice_heights && python3 W.py 249` shows the data. Then run `ann` in mode `min` with knotted starting words, not only from the square.
- **C4:** list all ways in which the flip of the corner in `ene` can be blocked. A blocked flip means that P passes through the fourth corner of that square.
- **C5:** draw a vertical run of length 1 with one strand crossing just above its lower end and one just below its upper end.
- **C6:** read WN 13 in `../arc_index/WORKING_NOTES.md`, then `allwords_v2_corrected.cpp`.
- **C7:** `coils.py` computes periods up to 10. Turn its rule into an automaton as in `allwords_v1.cpp`.
- **C8:** write a function word -> cost for the new bound, test the two words, then use the linear program in `lattice_halving/mu.py`.
- **C9:** compare 3_1 and 9_40 at equality.
- **C10:** T(2,n) and twist knots have slope 5 in the table. Try sums, pretzel knots with many parallel columns, and closed weaves that share walls. For alternating knots alpha = c + 2.
- **C12:** use periodic boundary conditions in the linear program of `W.py`.
- **C16–C20:** see `09_NEON_FINDINGS_AND_LEADS.md` for exact definitions, baselines, and 15-minute Python stress-tests.

## What I would do first
C2, then C5, then C4, then C3. C2 protects everything else. C5 and C4 give a better theorem even if they succeed only in part. C3 is the most direct road to the full conjecture.

## Prompt for a new agent
> Work in the repository srinjoysom11/-K-NOT_THEORY. Check out `research/arc-index-conjecture` and read `lattice_conjecture/README.md`, then files 01, 02 and 04 in that folder. Your task is problem **[ID]** in `06_OPEN_PROBLEMS.md`. Add a line to `CLAIMS.md` and push it. Then work on your own branch `research/[ID]-[short name]`, started from `research/arc-index-conjecture`.
> Keep these apart in everything you write: proved, exact computation, numerical test, search, idea. Do not announce a constant before the proof is written in full and you have tried to break it. The constants 18/5 and 300/83 are not proved. Assume only published theorems, with references.
> If you get stuck, write down exactly where, add it to `04_DEAD_ENDS.md`, and push. A clear failure is a result.
