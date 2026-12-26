# Everything tried, in order

Details and formulas: `../arc_index/WORKING_NOTES.md`; the section is given as (WN n). Constants are for Len(K) >= constant * alpha(K).

| No. | Idea | Outcome |
|---|---|---|
| 1 | two contact structures at once | 2, proved, superseded |
| 2 | try to refute: chain-link weaves, annealing, Hamiltonian boxes | nothing found |
| 3 | squeeze heights by 1/2 | **3, proved** |
| 4 | few corners | 4 under the condition C <= L/2 |
| 5 | per-axis inequalities, the "+6" axis by axis | false |
| 6 | cut the corners, use shortness | draft 24/7; led to 18/5 |
| 7 | coils | a bad case for one rule, harmless for another |
| 8 | layers of staircases | heuristic: fit slope 4 easily |
| 9 | local repair and sharing of conflicts | 18/5, 300/83: **gap** |
| 10 | directions chosen by price, all words at once | certificate correct for a rule that is not sufficient |
| 11 | body and face diagonals | exactly 3 again |
| 12 | halving | **19/6, then 29/9, proved** |
| 13 | mix halving with the axis bound better | ceiling 10/3; no gain found |
| 14 | connected sums for the constant | saves too little |
| 15 | other invariants | braid index, volume, determinant |

## 1. Slope 2
Shift all y-sticks up by 1/2. x-sticks lie at integer and y-sticks at half-integer heights, so the polygon is Legendrian for both structures. alpha is at most the vertical length. Averaging over shift directions and axes: 3 alpha <= L + C/2.
*Lesson:* on the stored polygons this vertical length was 1.9 alpha on average. That large slack showed that heights can be squeezed.

## 2. Attempts to refute the conjecture
A constant of 4 looked too good: strands that hook around each other might add arc index at fewer than 4 edges per unit.
- **Periodic strands** (`per.cpp`, `per2.cpp`): infinite lattice strands with a period and their translates, looking for alternating projections with few edges per crossing. The first run gave ratios that contradicted the bound already proved. Cause: a fixed window of translates missed crossings. With exact ranges only removable kinks were left. After rejecting them no candidate remained for periods 5, 6, 7. Periods 8 to 10 were not finished.
- **Closed chains** (`ring.cpp`): closed polygons of 8, 10, 12 edges and their translates; none hooked its neighbours in the wanted way (76, 1040, 16063 polygons).
- **Dense closed polygons** (`ham.py`): Hamiltonian cycles of small boxes. Greatest (sum of W)/L: 0.812 in a box of 2 x 2 x 4 points, where the excess over 3L/4 was +1; it falls to 0.667 at 4 x 4 x 6 points. min W / L was at most 0.25.
- **Annealing** (`ann.cpp`) of (sum of W) - 3L/4 at lengths up to 150: best -4.5 at L = 150. Short unknots reach small positive values (up to +3 in the notes).
*Lesson:* no counterexample, but the searches were short and local. They would not find a large, organised pattern. The later coil was found only by thinking, not by search.

## 3. Slope 3 (WN 3, 4)
Heights only need to keep the order at crossings, so levels can be squeezed by 1/2. See `02_METHOD_AND_PROOFS.md`, Section 4.

## 4. The condition C <= L/2 (WN 6)
188 of 249 stored polygons satisfy it. A knot usually has many shortest polygons, so we searched among polygons of the same length for fewer corners (`minC.cpp`, `minX.cpp`). Reached for 245 of 249. Not reached:

| knot | L | least C found | allowed |
|---|---|---|---|
| 9_1 | 54 | 28 | 27 |
| 10_125 | 54 | 29 | 27 |
| 10_71 | 62 | 32 | 31 |
| 10_77 | 62 | 32 | 31 |

These are search failures (90 seconds per knot), not proofs that such polygons do not exist.

## 5. Inequalities for one axis
- W_z <= E_z/2 + U_z/2 + const, with U_z the number of U-turns: **false** (`axis.py`, `axis2.py`; the excess grows with L).
- Other weights, for example 1/2 and 1/8 for the two axes: the excess also grows.
- The missing 6 in 6 alpha + 6 <= L + C cannot be found on one axis: `enuenwdnwsdwseus` (L = 16) has W_z = E_z/2 + C_z/2 exactly.
*Lesson:* a proof that adds three separate one-axis inequalities loses too much. Statement M (best axis) or a real use of all axes together is needed.

## 6. Cutting corners (WN 7)
The dual flow showed the obstruction: blocks of parallel staircases stacked over each other, in all three directions, seem to push all three W near L/3.
Way out: a contact plane contains every horizontal direction at some height. Replace the polygon by the curve through the midpoints of its edges. Staircases become straight lines that cost nothing, and parallel stacked staircases no longer cross.
Cost per axis: E/2 + T (turning) + F (wrong orders). Slope 4 is the statement T + F <= L/4 + const, sum of three axes.
Greatest mean of T over all words, exact: 0.5 per edge (first version), 0.375 (a reversal over a unit vertical edge is free), 0.30 (also without a, b, -a).
*Test:* on the 249 stored polygons L/2 + T + F <= 3L/4 always; the largest ratio is 0.722 at 9_1.

## 7. Coils (WN 8)
The worst word `suuswdnndw` is a coil and costs 0.30 per edge if every corner gets its own direction. Repeated coils with a straight return have a constant excess of -2 over 3L/4 for 2, 4, 8, 12 coils, because the straight edges pay. With coils both ways the count predicts growth.
**Rule 2:** give each whole monotone staircase one direction. The coil drops to 0.025. The greatest turning over all words of period 3 to 10 is 0.2125 (`coils.py`, word `enuwwdswuu`).
*Open:* the bound for longer words, and the conflicts under Rule 2.
*Search* (`coil.cpp`): polygons without a, b, -a had excess at most +1/2, at lengths 40 to 80, and all of them could be shortened.

## 8. Staircases that cross (WN 9), heuristic
- Staircases along different diagonals never conflict at neighbouring levels.
- Two neighbouring layers with fractions p, q of north steps cross |p - q| times per site. A crossing is in wrong order with probability (1 - |p - q|)/2.
- So the cost is at most |p - q|(1 - |p - q|)/2 <= 1/8 per site. The budget is 1/4.
*Lesson:* the feared obstruction of attempt 6 is harmless in uniform layers. The difficulty is in short runs, where turning and conflicts occur together.

## 9. The false 18/5 (WN 10, 11, 14)
Repair of a wrong order costs exactly 1 and can be done on a very short piece; this part is right and is used in the 29/9 proof. The conflicts were listed (one strand straight at both ends, the other with corners at both ends, mean cost at most 1/4) and shared among edges. An exact computation gave T + F <= L/3, hence 18/5. Charging vertices instead of edges gave 0.33 and 300/83.
**The gap:** it was assumed that a crossing is free wherever a strand goes vertical. But next to a vertical run there are half-edges whose heights are h + 1/4 or h - 1/4. They can leave the window of their level, so their order at crossings is not controlled.
The gap was found only when the proof was written for the paper.

## 10. Directions chosen by price (WN 11, 12, 13)
Fixed directions cannot reach 4: turning alone is 0.30 per edge, slope 15/4. So let every strand choose its directions, and pay for its possible conflicts.
- First payment rule: wrong (`sddndd` is not free, it costs 1/6).
- Corrected rule: the least price is at most 1/4 for all words of period 2 to 11, and in random climbs up to period 24. A coarse grid of directions had wrongly suggested a counterexample (`eeneesswss`, 0.30; with a finer grid 0.25).
- **All words at once** (`allwords_v1.cpp`): infinitely many words lead to finitely many situations. An integer potential certifies price <= L/4 + const for every length. Two runs, 183336 and 312452 situations.
- **Then two holes were found.** The rule ignores (a) straight strands that lean away from the side they cross to, and (b) directions more than a quarter turn of the plane (1/2 in our unit) apart, which conflict in the other structure.
- Corrected rules cost more: straight strands may not lean, 0.50; leaning allowed, at most 0.3875; other splits between the strands 0.45 and 0.50.
*Lesson:* the certificate method works and is reusable. What is missing is a payment rule that covers all conflicts. Single-strand rules assume the worst neighbour everywhere.

## 11. Looking along diagonals (`experiments/lattice_halving/cyc.py`, `lp.py`)
Along a body diagonal (1,1,1) no edge is vertical, and strands over one point are 3 levels apart. So no wrong orders occur at all. The mean cost over the four diagonals is exactly 1/3 per edge: slope 3 again. The same words are worst for the axis bound: every three consecutive edges in three different directions, for example `enuenu...`. A linear program that mixes both, with free offsets, stays at 1/3.
Face diagonals (1,1,0): a hand estimate for the helix gave about 1/4 per edge, but the order at crossings was **not** checked. Not followed further, because halving worked first.

## 12. Halving (WN 15, 16)
This came from attempt 11: what helped there was the distance between strands over one point. Joining every second vertex gives distance 2 and no half-edges, so the gap of attempt 9 does not occur.
- 19/6: every straight step is charged 1.
- 29/9: the side of each small shift is chosen well, so the charge is 1/2, plus 1/4 per hook.
- One numerical test showed 64 wrong orders. Cause: badly scaled small numbers in the test. After the fix there were none.

## 13. Beyond 29/9 (WN 17)
"3.53" (60/17) is what halving gives **if straight steps cost nothing**. It is a ceiling, not a bound.
- Payments that depend on the shape at the vertex, x = 0, 1/16, 1/8, 3/16, 1/4: x = 1/4, the choice in the paper, is best.
- Squeezing by mu between 1/2 and 1 in place of 1/2, 13 values: mu = 1/2 is best.
- **The word `dseendwssednwwsdennw`** costs 0.3 L in the axis bound and 0.325 L in the halved bound. So any rule that only mixes these two bounds gives at most 10/3.

## 14. Connected sums
alpha(K # K') = alpha(K) + alpha(K') - 2. If joining two polygons saves s in L + C, then L + C >= 6 alpha - 12 + s. For the "+6" one needs s = 18; the natural join saves about 6. See also `01_CONJECTURE_AND_EVIDENCE.md`, Section 5.

## 15. Other invariants (WN 18)
- Len >= (58/9) b(K), b = braid index, from alpha >= 2b (Cromwell).
- Len > Vol(K)/305 for hyperbolic K (`length_volume/`).
- det(K) <= alpha^(alpha/2) / 2^(alpha - 1). Not new in substance.
- The same method gives ropelength bounds, where it works better (`handoff/02_ROPELENGTH_THEOREMS.md` on branch `research/handoff`). **Read it for ideas:** the trick that raised 2.7 to 2.8 there (allow a few wrong orders, pay for repairs, use averaged curves) has not been tried on the lattice.

## How far each announced constant got
| Constant | Announced as | Now |
|---|---|---|
| 2, 3 | proved | true, superseded |
| 24/7 | draft | not needed |
| 18/5, 300/83 | proved | **withdrawn** |
| 19/6 | proved | true, superseded |
| 29/9 | draft, then proved | current, not reviewed |
| 3.53 | "ceiling" | never a bound; it was once misread as a promise |
