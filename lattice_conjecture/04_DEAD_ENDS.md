# Dead ends

Read this before you start. "Revive if" says what would make the idea worth another look.

| Idea | Why it failed | Kind of failure | Revive if |
|---|---|---|---|
| Len >= (18/5) alpha by cutting corners | half-edges next to vertical runs leave their window, so order at crossings is not controlled | gap in proof | you find heights for the half-edges. The problem is local: one strand above and one below, both crossing near the same vertical run |
| Slope 4 with one direction per corner | turning alone reaches 0.30 per edge | exact computation: impossible | never for this rule |
| Payment by single strands | all complete rules tested cost at least 0.3846 on some words; 1/4 is needed | tested rules only | you charge the two strands of a conflict together |
| "Statement S implies slope 4" | the payment rule in S misses two kinds of conflict | wrong step | - |
| "Straight strands may not lean" | price 1/2 at `nnee` | exact on that word | never |
| Better heights alone, for arbitrary polygons | interleaved staircases seem to push W to L/3 on all axes | heuristic, no example built | build the example, or disprove the count: both are useful |
| One-axis inequality W_z <= E_z/2 + U_z/2 + const | false; excess grows with length | numerical counterexamples | never in this form |
| Finding the "+6" on each axis | `enuenwdnwsdwseus` has no slack on one axis | exact example (unknot) | you use that K is knotted |
| Body diagonals | mean cost exactly 1/3, tied with the axis bound at the same words | exact computation | mixed with a third bound that is better at `enu...` |
| Free offsets for vertex types on body diagonals | linear program stays at 1/3 | computed, words of 3 to 5 edges | longer words, unlikely |
| Shape-dependent payments in halving | no better than 29/9 | computed for 5 values | a finer rule, small gain at best |
| Squeezing by another factor | 1/2 is best | computed for 13 values | - |
| Mixing halving and axis bound | `dseendwssednwwsdennw` stops it at 10/3 | exact | **revived by Empty-Box Shortcut Lemma**: `dseendwssednwwsdennw` contains 4 copies of forbidden `enuws` (see `09_NEON_FINDINGS_AND_LEADS.md`) |
| Halving in general | 60/17 = 3.529 even with free straight steps | computed, 5-edge words | keep some corners uncut, or heights that depend on the step type |
| Connected sums for "+4" | a join saves too little | arithmetic | - |
| "Some shortest polygon has C <= L/2" | not reached for 4 knots | search only | longer search; or use a weaker density, see C4 |
| Random search for counterexamples | walks get stuck; organised patterns are not found | method too weak | seed the search with coils, staircases and weaves |
| Unsmoothed face diagonals (1,1,0) | scale 1/3 is conflict-free, but 6-diagonal average gives 9 alpha <= 2L + 2C (weaker than 6 alpha <= L + C due to Jensen's \|t\| barrier) | proved | smooth first or decouple H+ != H- |
| Local corner-flip discharging for C/L < 1 | parallel packed `enu` staircases fill Z^3 with C = L, zero valid flips, zero `a,b,-a`, zero empty-box shortcuts | proved obstruction | any proof of C <= rho L must use global knottedness |
| Pure smooth ropelength bounds | R(3_1)/alpha(3_1) ~ 3.274 < 4 | proved ceiling < 4 | charge S^2-averaged smoothed curve against L^1 length L instead of Euclidean length (`09_NEON_FINDINGS_AND_LEADS.md` §3.4) |
| Independent reversal signs t+ != t- in master inequality | breaks writhe wr(D) cancellation between xi+ and xi- (falsely gives 3 < 5 on 3_1) | proved bug to avoid | always share one fixed planar diagram D (or shared t) |
| Window heights with any payments, for all packings | a real pinwheel costs 34 where slope 4 allows 33 | exact example (packing, not shown to be part of a shortest knot polygon) | you use a normal form (files 15, 16) or better heights (file 17) |
| Conjecture S (sharp or cut, X <= L/4) as stated | pinwheel packings break it | exact examples | only for shortest polygons, see file 15 |
| A flat extra share for the third strand | falls back to 34/9 | computed | you treat the three strands together |
| Dropping the phase classes of the height table | runs up to 2: 0.875 in place of 0.75 | computed | never |
| More height per level, the same everywhere | value rises from 0.786 to 0.803 at once | computed, window heights | together with new offsets |
| Heights that react to the crossing neighbour, alone | no gain if all jogs bend the same way as the run ends | argument and small computation | together with three-strand geometry |
| Collapsing strips of width 2 onto the axis | edges across a slit seem to need 2 arcs in large packings: slope 3 | argument, not a proof | you can put them into one page |
| Offsets from the pairwise program of file 17, Section 15 | above the limit when strands double back; payments for gap >= 2 were missing | computed | search again in the program of Section 16 |
| "Only strands that double back break the window rule" | false: 34/33 of the limit without doubling back, next to infinite straight lines (file 17, Section 19) | computed | add a table of offsets |
| Window heights for runs up to 3, proved by counting jogs beside straight pieces | false: 7 skew cells with cost up to 1.0056 of the limit (file 17, Section 21.6) | computed, two programs | table of offsets (Section 22) |
| Larger context r = 3 and WLEN = 8 in 1-strand/2-strand window-height cell_lp (without pinwheel separation) | slope stays identically 34/9 (`eeeeneeesseunnuuuuwwuseesssessseeed` + `eneusu` in Chain 0 locks 34/9 for all finite r) | exact LP computation | separate used straight sides (file 18 Thms 2, 2B) or use height offsets (file 17 §22) |
| Taking min over the 4 global phases of the all-sharp curve on knotted polygons (`05_ROADS_TO_FOUR.md` §"The +4") | gives 0 total saving across all 3 axes on stored knotted polygons (174/747 views have identical cost across all 4 phases) | exact computation on 249 knots | non-uniform LP heights (`W_A`) freeing roof/floor & outer hull arcs |
| Local single-vertex support-plane escape (`z = z_max` or `x+y+z = max`) for 34 alpha + c_0 <= 9 L | `endneu` touches `z = z_max` via `u,e,n,d` with 0 outward payment and 0 potential slack; `eeeenedssse` pokes `x+y+z = 0` with 0 outward payment | exact counterexamples | global single-component / bridge-index >= 2 argument |
| Naive local Swap Lemma at a 4-sided pinwheel when a 3-site path `(q1, q2, q3)` is free (`16_TWO_SIDES.md` §7) | artifact of 4-periodic tori (`+2 == -2 mod 4`); in infinite Z^3, a 5-strand L1-geodesic pinwheel with 6/8 (or 8/8) empty swap paths is uniquely rigid at minimal length rel boundary (file 18, Theorem 4) | proved + exact integer certificate | global signed pinwheel balance `Sigma_signed(P) - Slack_pot(P) <= 0` (file 18, Signed Theorem 2) |

## Lessons
1. **Write the proof out.** Notes with "the crossing can be made where..." hid the gap in 18/5.
2. **Check the grid.** A coarse grid of directions produced a false counterexample to Statement S.
3. **Check the range.** A fixed window of translates produced false ratios in the periodic search.
4. **A correct certificate can certify the wrong statement.** Statement S is certified, and does not help.
5. **Random search misses structure.** The worst words (coil, `dseendwssednwwsdennw`) came from exact maximum-mean-cycle computations.
6. **Separate ceiling and bound** in every message to the owner.
