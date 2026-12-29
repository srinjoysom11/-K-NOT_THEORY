# Best heights: the obstacle is the height rule, not the pinwheel

**Status: computation (floating point, integer programs solved by a heuristic; checked only by its author). No new bound is proved. Slope 4 is open; the proven bound is 34/9.**

## 1. The question
The proofs of 117/32 and 34/9 use the all-cut curve and give the pieces heights by a fixed *window rule* (file 10, Section 3): a height near half the level, averaged over a phase c. For one given polygon we can ask for the **best** choice:
- a height for every piece, in both structures, in the class of its direction mod 1;
- a sideways order of the edges that pass over the same point of the projection, consistent for any three, with the two edges of a reversal together, and the sense of a U-turn given by the order of its two edges;
- cost: half the sum of |D_R - t| and |D_L + t| over the joints, plus the lifts needed at wrong crossings.

Every such choice should give an upper bound for alpha(K), one for each of the three views. `corridors/best_heights/best_heights.py` writes this as an integer program. It starts with the window rule and improves heights and orders in turn, so its values are costs of real choices, but perhaps not the least ones.

## 2. Tests of the model
- With the heights of the window rule it gives 34.0 for the packing below. The older program gives L/2 + T + F = 22 + 12 = 34.
- **Known knots** (`knots.py`): 16 stored polygons of 3_1, 4_1, 5_1, 5_2, 6_1, 6_2, 6_3, 7_1 with 24 to 60 edges. In **all 48 views the value is exactly alpha(K)**. The window rule gives 5.5 to 14.6 there.
- *A first version was wrong.* It chose the orders pair by pair, and 3 of 48 views fell below alpha(K). With the consistent orders above this does not happen.

- *Not new:* that best heights give almost exactly alpha(K) was already in file 01, Section 4 (218 of 249 stored polygons, linear programs). New here are the packings below. A larger run of `knots.py` (`knots_log.txt`, 143 or more knots, stopped early) also has no view below alpha(K).
- *Gap closed:* a strand that only climbs and reverses, such as `euuwuu`, has no pieces in one view. The first program gave no answer; now it counts as a vertical line.

## 3. Pinwheels
Values are summed over the three views; slope 4 needs at most 3L/4.

| Packing | L | window rule | allowed for slope 4 | **best found** |
|---|---|---|---|---|
| bad pinwheel, `violators_204.txt` line 11 | 44 | 34 | 33 | **14** |
| stuck pinwheel, largest charge (0.2457) | 58 | 43.25 | 43.5 | **19.5** |

For the first packing the value is the same when pairs up to level distance 5, 9 and 13 are charged (tested in the first version of the model). For two other bad packings the first program gave no answer (gap in Section 2); one of them was run again and gives 19, allowed 33.

So the pinwheel, which stopped all attempts in file 16, is far from the limit when the heights are good. The Blocker Lemma may be avoidable.

## 4. What this suggests
> **Target.** Find a rule for heights and orders on the all-cut curve with total cost <= 3L/4 for every polygon without closed loops nearby, or with a normal form.

1. The rule must be local or an average of simple rules, so that it can be bounded.
2. A natural first step: begin with the window rule and allow local corrections (change one height by 1 where this lowers the cost), then count what is gained at the joints that block 34/9.
3. The best solutions often do not climb half a unit per level. In the first packing two views climb a full unit per level.

What is **not** shown: that the best choice costs at most 3L/4 for every shortest polygon. For the known knots it says only alpha(K) <= L/4, which we know from the table.

## 5. Reduction: small errors are free
**Lemma.** Suppose that for every e > 0 there is a constant C(e) with Len(J) >= (4 - e) alpha(J) - C(e) for all nontrivial knots J. Then Len(K) >= 4 alpha(K) - 8 for every nontrivial knot K.
*Proof.* Let nK be the sum of n copies of K. Then alpha(nK) = n alpha(K) - 2(n - 1) (Cromwell) and Len(nK) <= n Len(K) (Janse van Rensburg-Promislow 1995, Lemma 1; see file 01, Section 5, for the state of these references). So n Len(K) >= (4 - e)(n alpha(K) - 2n + 2) - C(e). Divide by n and let n go to infinity: Len(K) >= (4 - e)(alpha(K) - 2). This holds for every e > 0, so Len(K) >= 4 alpha(K) - 8. QED

(Idea of the independent advisor, an AI agent; checked by the author. It extends the remark in file 01 from constants to all errors that are small against L.)

**Consequence.** Heights may be chosen box by box. If in every box of side n the heights stay within a fixed distance of one common window rule, the joints between boxes cost at most a constant for each strand that crosses a wall, and with a good position of the walls there are O(L/n) such places. So periodic packings and boxes are the right objects. The gluing itself is **not written out**: orders at the walls must be joined too.

## 6. Good heights stay near the window
`near_window.py`: slope 1/2 per level is fixed, as in the window rule; each height may leave the window [c + m/2, c + m/2 + 1) by at most d; best phase c for each view. Three views together:

| Packing | L | allowed | window rule, mean over c | d = 0, best c | d = 1/2 | d = 1 |
|---|---|---|---|---|---|---|
| bad pinwheel, line 11 | 44 | 33 | 34 | 26 | **14** | 14 |
| bad pinwheel, line 1 | 44 | 33 | 34 | 24 | **20** | 20 |
| stuck pinwheel, charge 0.2457 | 58 | 43.5 | 43.25 | 32 | **21** | 21 |
| six packings at the limit of the window rule | 40 to 52 | 30 to 39 | at the limit | 28 to 35 | 13 to 21 | 10 to 20 |
| `eeuunn` in parallel, 6x6x6 | 144 | 108 | 108 | 108 | **108** | 108 |

- **A distance of 1/2 gives nearly everything.** So good heights are a local correction of the window rule.
- **`eeuunn` is a true limit case.** In the 3x3x3 cell the integer program was solved to optimality (`exact_small_cell.py`): the best cost per view is 3 + Z, where Z = 1, 2, 3 is the rise per 3 levels. At slope 1/2 (Z = 3/2) this is 4.5 = L/4 if the formula also holds between integers; the 6x6x6 run agrees (108 = 3L/4). A smaller slope is cheaper there.

> **Target (conjecture H).** For every e > 0 and every large box, a shortest-type tangle has heights within distance 1/2 of the window rule with slope 1/2 (or another fixed distance) whose cost in the three views is at most (3/4 + e) L.

## 7. Ideas that were tested and failed
- **Stretch some levels** (`stretch_levels.py`): heights rise by 1/2 or 1 between levels, the same everywhere on a level, all periodic choices. On four packings the best choice is 1/2 everywhere, the old rule. So the gain comes from differences between *places*, not levels.
- **Few crossings** (`crossings.py`): if some view had at most L/4 crossings, alpha <= c + 2 (Bae-Park) would finish. The bad pinwheels have at least 0.45 L crossings in each view, counting only pairs up to level distance 9.
- Not tested yet: a collapse of strips of width 2 onto the axis without contact geometry; the dual circulations (*ladders*) of the height program.

## 8. Test on the hard packings
`near_window.py` on 86 packings: samples of the bad, stuck, random and at-the-limit packings (`near_window_86.txt`). 94 were chosen; the program stops at two reversals in a row, and the 8 packings from there on in the two lists were not tested. Cost divided by the amount allowed for slope 4 (3L/4):

| Heights | mean | largest | above 1 | exactly 1 |
|---|---|---|---|---|
| d = 0, best phase c for each view | 0.81 | 1 | **0** | 7 |
| d = 1/2 | 0.55 | 0.733 | **0** | 0 |
| d = 1 | 0.52 | 0.733 | **0** | 0 |

(`eeuunn` in parallel, Section 6, has 1 for all d.)

- Already the choice of the best phase, with no correction, is enough on these packings. The proofs of 117/32 and 34/9 take the *mean* over the phase. For a long polygon one phase for everything gains nothing, because parts can prefer different phases; so the phase must change from box to box (Section 5).
- **Weak point:** these packings were bred against the *old* cost. `adversary.py` looks for packings that are bad for the *new* cost (d = 1/2).

## 9. Fast kernel
`heights_kernel.cpp` (C++, no libraries) computes the cost of Section 6 by annealing heights and strand positions together. Orders come from positions, so they are always consistent, and any number of reversals in a row is allowed (the Python program stops there).
Build: `g++ -O3 -march=native -o heights_kernel heights_kernel.cpp`. Input: one packing per line. Arguments: d, number of phases, moves, seed.

Check against the integer programs of `near_window.py` on the 86 packings of Section 8 (`compare_kernel.py`; it needs the two input lists, which are not stored):
- d = 0: equal on all 49 packings with even cells, never worse on the other 37.
- d = 1/2: equal on 62, better on 20, worse on 4 (by at most 0.046). Both programs are heuristic here, and both give *upper* bounds for the best cost.
- For odd cells the two programs treat the slope differently (the kernel averages the two nearest rises), so differences there are expected.

Speed in the adversary: about 23 packings a second on one core, before about 0.5.

`snapcanon` (census/kernel, on `main`) computes a canonical name of a knot from a diagram. The slow step here is an optimisation, not naming a knot, so it does not speed this up. It can serve later to check that moves keep the knot type and to name knots built from packings (hyperbolic knots only; other knots get no name from it).

## 10. The adversary found nothing above the limit
`adversary.py`, d = 1/2, four runs of 25 minutes from the 41 packings in `adversary_seeds.txt`: 133,773 packings tried in 66 searches, **none above 3L/4** (`adversary_log.txt`). Only `eeuunn` in parallel (up to symmetry) reaches the limit. The next best result is 0.857 of the limit, `3 3 3 3 ennddseeddeenddsse 4 eee`. The cells are small (sides 3 and 4), and the search is random.

## 11. The orders hardly matter
`order_rules.py`: on 56 hard packings (all adversary results above 0.69 and samples of the older lists) the sideways orders are **fixed first** and then only the heights are chosen. Cost / (3L/4), d = 1/2:

| Order | mean | largest |
|---|---|---|
| best order | 0.655 | 1 |
| random positions, mean of 6 | 0.671 | 1 |
| by level, or with a sign for each face (six rules) | 0.688 to 0.718 | 1 |
| the worst order at every crossing separately | not computed | 1.307 |

The value 1 is always and only `eeuunn`. The last row is not a real order, only an upper bound; it fails.

**Why this helps.** With fixed orders the cost is a sum of functions (1/2)|k_j - k_i - t| at joints and max(0, a - (k_j - k_i)) at crossing pairs, with integers k. This is a linear program whose dual is a flow: at most 1/2 along each joint in either direction, at most 1 from the lower to the upper strand at each crossing pair. So the target becomes: *for a simple order, every such flow has value at most (1/4 + e) L on average over the three views.*

## 12. Perhaps the polygon need not be shortest
`nsgen.py`: 2146 random packings with **no** shortening condition (components that close up inside the cell are left out). None is above the limit, neither with best orders nor with one random order. An adversary against this stronger statement (`adversary_not_short.py`, four runs of 25 minutes, 164,131 packings in 65 searches, `adversary_not_short_log.txt`) also found **none above the limit**: largest value 0.846 with best orders, and 1 with one random order (`eeuunn` itself; next 0.827). If the statement is true, then no normal form and no list of forbidden words is needed.

## 13. A linear program for the rule itself (first version: too weak)
If the orders are fixed by a rule with random signs, the expected cost is a sum over joints and over pairs of strands, and each term is convex in the heights. So one linear program can choose these together:
- the heights: window centre + an offset that depends on the local word and the phase;
- the payments of a cell to the strands above and below it (as in file 11);
- the potentials on words.

Real offsets are enough: rounding all heights with one common random threshold gives integers with the same expected cost, because all kinks are at integers. The value v of the program gives 3 alpha <= v L up to errors that Section 5 allows, once the gluing is written out. Slope 4 needs v <= 3/4.

`rule_lp.py K D M` is a first version. An offset depends only on one cell (turn and vertical step). Words with a reversal in some view, and vertical runs longer than K, are left out, so its values are **not** bounds for all words.

| Order rule | words | slope |
|---|---|---|
| fully random at each face | all of the above | 2.4 |
| sorted by level, random sign for x-faces and for y-faces | all of the above | 2.4 |
| the same | no box words | 3.0 |

Free offsets gain nothing over the window rule here. **Reason** (dual solution, option `dual`): the word `enu enu ...` stacked over copies of itself. Parallel copies never need to cross, but these orders make them cross at half of their corners. In the packings of Section 11 there was enough room for this loss; in the program there is not.
**Next version:** two strands that run together get their order from the places where they separate, as in the chains of file 11, so parallel strands never cross.

## 14. One rule for all packings
Until here the heights were chosen for each packing separately. `shared_rule.py` looks for **one table**: the offset of a cell from the window centre may depend only on
- the cell itself (its two horizontal edges and the vertical run between them),
- r more edges of the same strand on each side,
- the phase class (4 values) and the structure (R or L).

The table is the same for all packings and respects the symmetries. For given heights `orders.cpp` looks for good consistent orders (annealing; reversals allowed), for given orders a linear program finds the best table; the two steps alternate. **The orders are still chosen for each packing.** The cost below is that of the table, with the orders found.

307 packings (`shared_rule_307.txt`), a random 150 for fitting and 157 kept aside. Cost / (3L/4), offsets at most M:

| r | M | entries | fitted: largest | kept aside: largest | above 1 | mean |
|---|---|---|---|---|---|---|
| window rule | | | 1.030 | 1.030 | 20 of 157 | 0.908 |
| 0 | 1 | 30 | 1.030 | 1.030 | 20 | 0.908 |
| **1** | 1 | 548 | **1** | **1** | **0** | 0.775 |
| 1 | 2 | 548 | 1 | 1 | 0 | 0.778 |
| 2 | 1 | 9076 | 1 | 1.467 | 5 | 0.804 |

- With **one more edge on each side** a single table repairs all bad packings, also those it has not seen. Only `eeuunn` (two rotated copies) stays at 1, the next is 0.928.
- r = 2 has too many entries for this many packings: it fits them and fails on others.
- *Weak point:* the packings kept aside come from the same sources as the others. `adversary_rule.py` attacks the table itself.


**The attack on the table** (r = 1, M = 1; log in `adversary_rule_log.txt`; each cycle fits the table to all packings so far, attacks it, and adds what comes close):

| cycle | fitted to | packings above the limit | worst |
|---|---|---|---|
| 1 | 307 | 3 | 1.029 |
| 2 | 334 | 0 | 1 |
| 3 | 347 | 1 | 1.030 |
| 4 | 370 | 0 | 1 |
| 5 | 393 | 4 | 1.030 |
| 6 | 415 | 1 | 1.030 |
| 11 (new fit, see below) | 432 | 0 | 0.987 |
| 12 | 453 | 0 | 0.949 |
| 13 | 458 | 0 | 0.949 |
| 14 | 474 | 0 | 0.987 |
| 15 | 496 | 0 | 0.975 |

- Every packing that broke a table is repaired by the next one: the largest cost on the fitted packings was 1 each time.
- The breaks are not caused by missing entries. All entries occur in the fitted packings.
- *Mistake in the fits 1 to 6:* among tables with the same largest cost the program kept the first, not the one with the smallest mean (0.84 instead of 0.80). `shared_rule_ties.py` corrects this, and cycle 11 uses it.
- Cycles 11 to 15 have no break (30 searches each; `eeuunn` itself is in the fitted set and has 1). The run was stopped by its time limit in cycle 16. This is a test, not a proof.

## 15. A payment program with coherent orders
Status: **floating point experiments with a simplified model. Not a proof of any bound.**

This is the next version announced in Section 13 (`chain_lp.py`, with the search `chain_search.cpp`; compile the latter to `chain_search`).

**Orders.** Take two strands with a common run (consecutive common faces, the lower strand stays below). The sides on which they come together and separate are given by their words. If they agree there is no crossing. If not, there is one, in the cell of the run where it is cheapest; the choice may depend on the phase and the structure.

**The program.** Unknown: a potential on words, payments of a cell (to above and below, depending on R edges on each side), and height offsets (depending on 1 edge on each side). For every word the joints and the payments cost at most lambda on average, and for every chain of at most KC cells the payments cover the crossing. Slope = 3 / lambda, and slope 4 needs lambda = 3/4. The search finds the violated chains for the present values and adds them, until there are none.

| longest straight run | R | heights | lambda | slope |
|---|---|---|---|---|
| 2 | 2 | window | 0.75 | **4** |
| 3 | 2 | window | 0.8077 | 3.714 |
| 3 | 2 | free, at most 1/4 | 0.7664 | 3.914 |
| 3 | 2 | free, at most 1 | 0.7655 | 3.919 |
| **3** | 2 | free, at most 1, restarted from the line above | **0.75** | **4** |

(gap 1, KC = 4. For runs up to 2, gap 2 and KC = 5 also give 4.)

- *Agreement with the packings:* for the window rule the program gives 0.8077 / 0.75 = 1.077. The worst packing found has 1.0725.
- With free heights the problem is not convex, because the cheapest cell depends on the heights. So 3.919 was not the best value: restarting from its heights, with the crossing cells chosen again, gives **0.75**. The heights are in `heights_runs3_slope4.json`.
- *Check:* with these heights held fixed and all constraints built again from nothing, the program also gives 0.75 with no violated chain.
- The restart is not monotone. Two more restarts gave 0.7689 and 0.7584, because the first round uses new crossing cells and the free step can end in a worse place.
- Chains longer than KC are covered: at length KC the search already charges the chain, and more cells only lower its crossing cost and add payments.
- In the solution at 0.75 the joints and payments are tight on the cycle of the word `eeuunn` alone, the limit case of Section 6. So no choice of heights can go below 0.75 there.

**What the model leaves out**
1. Each pair of strands chooses its crossing alone. For three strands the orders at a face may not fit together.
2. Strands that turn back in a view, and straight runs longer than 3 (4 with the window rule: 0.80 with KC = 5, not comparable).
3. Exact arithmetic.

**Two mistakes corrected on the way.** Left and right were exchanged at the first cell of a run (all values before that, about 3.0 to 3.1, are void). In the program with free heights some constraints were lost after the first step.

## 16. Orders for many strands, and heights that are not integers
Status: **Lemmas A and B are short proofs checked only by the author. The numbers are floating point. No new bound is proved.**

**Lemma A (fractions are allowed).** Let the table give real offsets x. Take one number theta, uniform in [0,1), and use the heights k0 + floor(x + theta) for all cells of one structure. Then the mean cost of every joint and of every crossing is the cost computed with the real heights.
*Proof.* For real a, b and an integer n, floor(a + theta) - floor(b + theta) + n takes only the two integers next to a - b + n, and has this mean. No integer lies strictly between these two values, so |.| and max(0, .) are linear there. QED
(The choice of the crossing cell may even depend on theta. This can only lower the cost.)

**Lemma B (only neighbours need an order).** Suppose every crossing of two cells over the same site with gap >= 2 is paid for separately, for the worse of its possible senses. Then all remaining wishes for the order can be met together: at each side, a wish concerns only two edges that are consecutive in the stack there.
*Proof.* Let two cells over a site v have gap 1, and let both strands pass the same side of v. An edge between them at this side would have an end over v strictly between the two cells. There is no such site. So the two edges are consecutive at this side. The wishes at one side thus form a part of a path (lowest edge, next edge, ...), which has no cycle, so some order meets them all. A pair is cut at every cell with gap >= 2, where any crossing is already paid. QED

This is the argument of file 10, Section 4, with one change: with the window rule the crossings with gap >= 2 cost nothing, with free heights they must be paid. So item 1 of the list at the end of Section 15 is settled, at the price of these payments. **The values of Section 15 do not include them.**

**New program** (`neighbour_lp.py`, search `neighbour_search.cpp`): chains have gap 1 in every cell; new payments U for gaps 2 to 5 (context 1 edge) cover the worse sense of every crossing. The search is much smaller.

| longest straight run | heights | lambda | slope |
|---|---|---|---|
| 2 | window | 0.75 | **4** |
| 3 | window | 11/14 = 0.7857 | 3.818 |
| 4 | window | 0.80 | 3.75 |
| 5 | window | 0.80, stopped before the last cuts | at most 3.75 |
| 3 and 4 | free, chains cut after 4 cells | 21/26 = 0.8077, or a little worse | at most 3.714 |
| 3 | free, chains cut after 6 cells, three restarts | 11/14 | 3.818 |
| 4 | free, chains cut after 6 cells | 0.8235; the same heights scored again 0.8008 | 3.643; 3.746 |
| 3 | window, payments with context 3 edges | at least 0.7764, not finished | at most 3.864 |

**The cut length matters.** A chain that reaches the cut length is charged as if it ended in the worst way, so a short cut gives valid but too large values. Nine free runs with cut length 4 (runs up to 3 or 4, several restarts, two limits on the offsets) all ended between 0.8077 and 0.8169, blocked mostly by chains of exactly 4 cells. This says nothing about the heights: with the window heights and runs up to 3, cut length 4 also gives 0.8077, but cut lengths 5, 6 and 7 all give 11/14 = 0.7857, blocked by chains of 2 cells. Use cut length 6 or more.

The heights of Section 15 are not good here: with them the first rounds already need more than 0.92, because they were found without the payments for gap >= 2. They must be found again.

**Test of the table of Section 15 on packings** (`check_table_on_packings.py`). On 11 packings without reversals the mean cost with consistent orders is at most 1 (in units of 3L/4) and differs from the pairwise value by at most 0.048. On 40 packings that mostly contain reversals 14 are above 1, up to 1.136. The table was never fitted to reversals, so they must enter the program.

## 17. The number 11/14 comes from a packing that does not exist
Status: **computed, floating point except the finite search; author-checked only. No new bound.**

**The free search is only local.** Each cut fixes the cell where two strands cross, chosen at the heights of that round. At other heights another cell can be cheaper, so the free value can end above the value of the window heights, as it did for runs up to 4. So "free heights did not help" is not a proof that they cannot.

**Two ideas that failed.**
- *Drop the phase classes.* For one fixed crossing cell the mean over the four phases is the cost of the plain real height v/4, so the phases look useless. They are not: the crossing cell may be chosen for each phase. Without this choice, runs up to 2 give 0.875 in place of 0.75.
- *Another height gain per level.* Add delta * B to every height (B = twice the level). With window heights and runs up to 3: delta = 0 gives 0.7857, 0.01 gives 0.8029, 0.03 gives 0.8371. A run with delta = -0.01 crashed (not repeated).

**The blocker.** Allow only flat words that never turn back (`AX=2 MONO=1 python3 neighbour_lp_drift.py 3 2 1 6 - fixed 1 x 0`). The value is still 11/14, and the dual is a single cycle: all strands are images of (eeneeen)^infinity, and each straight run of three is crossed on all four sides, at gap 1, by a jog of another strand.

**It does not exist** (`phantom_weave.py`, `phantom_weave_any_bend.py`). Start with one such strand and ask that every run within distance 3 of the origin is crossed on its four sides by jogs of such strands. The complete search ends without a solution, after 21 nodes if the jogs bend as in the dual, after 59 nodes if they may bend either way. (Around *one* run the four crossings do fit together, in 512 ways, if both bends are allowed. So a rule that looks at one run only cannot remove the pattern.)

**Real flat layers are cheap.** `flat_layers.py` lists 312 packings of two alternating layers of staircases with period 3 to 5. With the window heights none costs more than 3L/4 (mean 0.868 of it). With the best heights found, 296 of them cost at most 2/3 of it.

This removes one optimal dual solution, not all of them: the LP may have others with the same value. Also, the window heights alone cannot give slope 4, because a real pinwheel breaks them (Section 1). What is needed is a program that knows some three-strand geometry *and* uses better heights.

## 18. Mixing in the bound 6 alpha <= L + C
Status: **floating point; author-checked only; doubling back not included; runs up to 5 only. No new bound.**

Theorem 1 says 3 alpha <= (L + C)/2, with C the number of corners (6 alpha <= L + C + a constant that does not matter here). For any mu in [0,1], mu times the cost of the window heights plus (1 - mu)(L + C)/2 is also a bound for 3 alpha. The LP can choose mu (`neighbour_lp_mix.py`; it is still linear, because the payments are scaled by mu). Straight runs are bad for the window heights and good for Theorem 1.

| words | longest run | mu | lambda | slope |
|---|---|---|---|---|
| all | 3 | 1 | 11/14 | 3.818 |
| all | 4 | 0.882 | 27/34 = 0.79412 (0.80 without the mix) | 34/9 = 3.778 |
| all | 5 | 0.882 | 0.79412, last cuts missing | 3.778 |
| flat, never turning back | 4 | 0.571 | 11/14 | 3.818 |

So this program finds the proven 34/9 again by another way. The phantom of Section 17 has 4 corners in 7 edges, so (1 + 4/7)/2 = 11/14 as well: the mix cannot remove it. For runs up to 4 the blockers are strands that turn often, such as `enuwwus`, next to runs of three and four. 

**Payments that see 3 edges** (plain window heights, with the mix; both runs hit the time limit of 7000 s and are **not finished**). The value of an unfinished run is a lower limit for lambda, so the slope can only fall from here:

| longest run | rounds | mu | lambda so far | slope so far | with 2 edges |
|---|---|---|---|---|---|
| 3 | 208 | 1 | 0.77876 | 3.852 | 3.818 |
| 4 | 116 | 0.887 | 0.79160 | 3.790 | 3.778 |

In the last 6 rounds the value for runs up to 4 moved by only 0.00001, but thousands of broken cuts remain, the worst by 0.25. If it stays below 27/34 = 0.79412 the gain over 34/9 is at most 0.012, and longer runs and reversals would still have to be added. So the third edge gives little; the geometry of three strands (N1) looks more useful.

**Two more ideas checked.**
- *Heights that react to the crossing neighbour* (advisor). A jog over a straight run of three costs 1/4, all in one structure: in L if it bends one way, in R if it bends the other way (computed for four kinds of run). Lowering the run gains only for one of the two bends. All jogs of the phantom may bend the other way, so this idea alone leaves 11/14.
- *Comb collapse* (collapse strips of width 2 onto the axis; one arc for each edge across a slit, so L/6 at first sight). This looks hopeless (an argument, not a proof): to put such an edge into one page it must be swung past all edges deeper in the same slit. In a large packing their number grows with the size, and some of them have a height interval that contains an end of our edge. Then the edge needs 2 arcs, which gives only slope 3.

**Known packings and the window rule. The first conclusion drawn here was wrong, see Section 19** (floating point; best crossing cell for each pair; `check_table_on_packings.py` with an empty table on `packings_1016.txt`, the packings of files 13 to 17 put together). 95 of the 1016 packings have no reversal in any view. For all 95 the cost with the window heights is at most 3L/4:

| longest run | packings | largest cost / (3L/4) |
|---|---|---|
| 1 | 4 | 0.6667 |
| 2 | 23 | 1.0000 |
| 3 | 20 | 0.9500 |
| 4 | 3 | 0.8182 |
| 5 | 1 | 0.7667 |
| some strands are infinite straight lines | 44 | 0.9167 |

The program leaves out the cost of infinite straight lines (1/2 for each edge); it is added by hand in the last row. All 204 packings of `violators_204.txt` contain a reversal (checked with a separate short script). The sample is small and was not made to break the rule. A search made for that purpose did break it (Section 19).

## 19. Attack: the window rule also fails without reversals
Status: **floating point search. It refutes a conjecture of Section 18; it proves no bound.**

Section 18 first said that only strands that double back break the window rule. `no_reversal_attack.cpp` was written to test this: annealing over packings on small tori in which no strand doubles back in any view, with the largest window cost as the goal. The program agrees with `check_table_on_packings.py` on 92 of the 95 packings above (difference below 0.001, cost of straight lines added). It rejects the other 3, because one of their strands contains a small detour that can be shortened.

| search | time | evaluations | largest cost / (3L/4) |
|---|---|---|---|
| infinite straight lines allowed | 4 x 75 s | 64 million | **34/33 = 1.0303** |
| no infinite straight lines | 3 x 80 s | 155 million | 1.0000 |

- **The conjecture is false.** Example: `2 2 3 0 enddneuu 3 uuu`, 11 edges, cost 34/4 against 33/4. 155 such packings are in `no_reversal_violators.txt`.
- All of them contain an infinite straight line. A very long straight run looks the same from near by, and finite runs of 4 are already enough (see below).
- So the window rule alone gives at most slope 3/(17/22) = 66/17 = 3.882, with or without reversals. Mixing with Theorem 1 does not help: the example has 6 corners in 11 edges, and (1 + 6/11)/2 = 17/22 as well.
- These packings are far from shortest: 12 of them, repeated 3 x 3 x 3 times, lost 30 to 36 % of their length by isotopy moves.
- One table of offsets repairs them: with one more edge of context on each side (r = 1 in the sense of Section 14), fitted to 95 packings with 40 of these among them, the largest cost is 0.762. That is a fit, not a test on unseen packings. With no extra edge nothing is gained.

**Which run length breaks the rule?** Longer searches, no infinite lines, no reversals (options `NOLINE=1`, `KMAX`):

| longest run allowed | evaluations | largest cost / (3L/4) |
|---|---|---|
| any | 4.9 thousand million (4 x 45 min) | **1.0145** = 70/69, runs of 4: `5 3 2 0 wwwwnnwwwwdneenuwuneend` |
| 4 | 24 million | 1.0123, two strands |
| **3** | 83 million | **1.0000** |

So finite runs of 4 break the window rule (slope at most 3.943 there), and for runs up to 3 nothing found breaks it. A longer search for runs up to 3 (4 x 45 min, 2.9 thousand million evaluations, started from the packings at the limit) also stops at exactly 1.0000.

**There is no room for runs up to 3.** I expected that real packings with runs of 3 stay below the limit, because the phantom of Section 17 does not exist. This is false: `tight_runs3.txt` has 77 packings exactly at the limit (as found, with rotated copies), and 70 of them have runs of 3, for example `2 4 4 0 uunuuunuuunuuunu 16 sssdsssdsssdsssd` (flat strands `uuun`) and `4 3 2 0 eeenneeednwnnwnd`. The phantom costs 1/4 more than the limit for each run of 3; real packings cost 0 more. A proof with window heights must therefore be exact on all of these packings at once. This helps to find it: in the dual program every payment used by one of them is forced to be tight.

**What follows.** Splitting the problem into "no reversals: window rule" and "reversals: special heights" does not work for long runs. For runs up to 3 without reversals no known packing breaks the window rule, so N1 may still start with window heights there. For all words N1 has to be combined with a table of offsets.

## 20. Pay only for crossings that happen: a statement about one strand
Status: **floating point experiment on real packings; not a proof.** Runs up to 3, no reversals, no infinite lines, plain window heights.

In the program of Sections 16 to 18 a strand pays at every cell, whether another strand crosses there or not. Here a strand pays **only for real crossings**, and the cost of each crossing is shared by its two strands. The share may depend on a *class*: the edges of both strands along their common run, RC more edges on each side, and the gaps at both ends. It respects the symmetries; symmetric classes have share 1/2. Joint costs stay with their strand.

If a table of shares keeps **every single strand** at cost at most 3/4 for each edge, in every packing, then summing over the strands gives the window rule. The statement is about one strand and the strands that cross it, not about the whole packing.

| shares | classes | largest cost of one strand / (3L/4) |
|---|---|---|
| always 1/2 | - | 1.0417 (attack: 4 x 90 s) |
| RC = 0 | 4 | at least 1.0303 (best fit to 1084 packings) |
| RC = 1 | 111 | at least 1.0118 (best fit) |
| **RC = 2** | 1100 | **1.00000** (best fit) |

- The first rows are lower limits: no table with so little context can do it, up to rounding.
- The row RC = 2 is a **fit**, with 1100 classes for 888 different strand conditions. It may fail on other packings. `shares_cycle.sh` attacks the table, adds what breaks it and fits again; the result is below.

**Result of the loop** (22 cycles, 1.4 thousand million evaluations, log in `shares_cycle_log.txt`): the pool grew to 52756 different strand conditions and 9204 classes. A table with cost exactly 1 still exists for all of them, and only 1045 classes need a share other than 1/2. But no single table survived its next attack (worst 1.056): the linear program jumps between equally good tables. With RC = 1 the best fit is now 1.0231, so RC = 1 is ruled out. The loop did not converge; what it shows about the structure is more useful (Section 21).
- Files: `strand_shares.cpp` (attack and data), `fit_shares.py` (linear program), `shares_pool.txt` (packings).

## 21. The window rule as a counting problem
Status: **21.1 proved here (author-checked, and tested on all strands below). 21.2 and 21.3 are observations on packings, not proofs.** No reversals.

### 21.1 Exact joint cost
Take one view along the axis A. For an edge e that is horizontal in this view let v and v' be the signed vertical distances climbed directly before and directly after e, and let t, t' in {-1, 0, 1} be the turns (seen in the view) at these two places.

**Lemma.** With the window heights, averaged over the four phases and the two structures, the joint cost of e in this view is max(|v + v'|, |t + t'|)/4.

*Proof.* The height of a cell in phase q is floor((q + Z - s a + 2)/4). Here Z is the sum of its entry and exit level, a its direction in steps of 45 degrees, and s = 1 or -1 the structure. Let i and j be the cells before and after e. The edge e keeps the level, so Z_j - Z_i = v + v'. The direction changes by T = t + t'. The joint cost in this phase is |h_j - h_i + s(a_j - a_i - T)/4|, and a_j - a_i - T is a multiple of 8. So the expression is the difference of floor((q + x)/4) and floor((q + y)/4) with integers x - y = (v + v') - sT. For the four phases these differences have the same sign, and their sum is x - y. So the average over the phases is |v + v' - sT|/4. The mean over s = 1, -1 is max(|v + v'|, |T|)/4. QED

Every edge is horizontal in two views. Count in **units of 1/4**. The budget of slope 4 is 3 units for each edge, so

  slack of a strand = sum over its edges of (3 - m1 - m2), where m1, m2 are the two maxima of the edge.

Examples, flat strands: a run of length k >= 2 has slack k - 2, a run of length 1 between parallel steps (`b a b`, a *jog*) has slack 1.

*Test:* no difference from the program on any strand of 6000 packings with runs up to 3, and of 280 packings with runs of any length (`exact_units.py`).

### 21.2 What a crossing costs (runs up to 3)
On the same 6000 packings:
- In 5931 of them the crossing cost is exactly 1 unit for each pair (jog `b a b`, straight piece `a a a`) where the jog edge lies next to the **middle edge** of the straight piece. In the other 69 there are 1 or 2 units more, from longer common runs such as `aabaa` against `babab`.
- Every strand has slack >= (number of jogs) + (number of middle edges). Equality is frequent.

So for this class slope 4 with the window rule means: **the slack of all strands is at least the number of pairs (jog beside a middle edge) + the rare longer crossings.**

- The simpler count "pairs <= jogs + middle edges" is **false**: `2 4 4 0 enedsdenedsd 8 uwssswuuwnnnwu` has 8 pairs, 4 jogs, 2 middle edges. Its slack is 10. So the slack at corners in space is needed.
- With longer runs or infinite lines there are more costly crossings, so 21.2 does not hold there.

### 21.3 Geometry of the pairs (elementary, author-checked)
- A jog `b a b` can lie beside a middle edge only on the two sides +-(a x b): on the sides +-b its arm would hit the straight piece. So a jog is in at most 2 pairs, a middle edge in at most 4.
- Along a chain of pairs all jogs and middle edges have the same direction a and the same a-coordinate. So everything happens in one slab of thickness 1. The middle edges are at positions (2i, 2j) of a plane grid, and a jog with 2 pairs is an edge of this grid, at its midpoint. Then pairs - jogs - middles = (edges of the grid graph) - (its vertices).
- The two arms of a jog end at the two corners (odd, odd) beside it: one corner on the lower side of the slab, the other corner on the upper side. If no two arms meet in a corner, each square of the grid graph has at most 2 of its 4 edges. Two arms can meet only if the strand goes `b a b c A c` (A opposite to a). These strands have more slack.

**What to do next (N1).** A discharging proof: every jog gives 1/2 to each of its pairs and is then never in debt. Every middle edge with 3 or 4 jogs is in debt by 1/2 or 1 and must be paid by slack near by, in the same slab. All quantities are integers and local, so the rule can be searched by computer (patches of the slab and its neighbours) and perhaps checked by hand.

### 21.4 The slack by types of runs
Cut a strand (no reversals, not a straight line) into its straight runs. For a run of length 1 with step a, between steps p (before) and n (after): type **S** if n = p, type **T** if n is perpendicular to p. An **X window** is four consecutive steps x, p, a, x' with x' opposite to x and p, a runs of length 1.

**Formula.** slack = sum over runs of length k >= 2 of (k - 2) + #S + #T - 2 #X.

*Why (sketch, from the lemma in 21.1).* Each run of length k adds k to one edge of each neighbour run, in the view along its own direction: together 2L. In the third view each corner of a run of length >= 2 costs 1, so 2 for the run; for type S the two turns cancel, and for type T there is no such view. The maxima differ from this only when a neighbour run has length 1 and the two turns seen along it have the same sense. These are the X windows, each counted at both of its middle edges. So the cost is 2L + 2 #(runs of length >= 2) + 2 #X, and 3L minus this is the formula.

*Test:* no difference on 148432 strands with runs of any length (`exact_slack.py`).

A T run in two X windows gives five steps of a hexagon, whose ends are neighbours. The search programs exclude this as not shortest. (Not proved: another strand could pass through the hexagon.)

**The counting problem.** Give each edge in the middle of a straight run (M) and each S run the charge 1 - deg/2, where deg is its number of pairs, and each T run the charge 1 - (number of its X windows). For runs up to 3 the total charge is slack - pairs. Without five-step hexagons only M edges with 3 or 4 jogs have negative charge (-1/2 or -1). **To prove: the total charge is >= 0** (and then the rare longer crossings).

### 21.5 Exact solver
All these are patterns of at most 6 edges, so a constraint solver (OR-tools CP-SAT) can decide small cases completely.

| question | answer |
|---|---|
| least total charge on the torus 4 x 2 x 2 | 0, **complete** (`exact_torus.py`) |
| the same on 3 x 3 x 2 | 0, **complete** |
| 4 x 3 x 2 | stopped after 9 minutes, no answer |
| 3 x 3 x 3 | least charge found 0, lower bound only -45 after 38 minutes: open |
| M edge with 4 jogs (or 3), no positive charge at all within distance 2 | **possible** (`exact_box.py 4 2 70 z`) |
| the same within distance 3 | **possible**, for 4 jogs and for 3 |
| the same within distance 4, 4 jogs | **possible** |
| a whole torus with no positive charge and an M edge with >= 3 jogs: 5 x 5 x 5, 6 x 5 x 5 (`exact_torus_zero.py`) | **impossible**, complete |
| the same: 8 x 4 x 4, 7 x 5 x 5 | **impossible**, complete |
| the same: 6 x 6 x 6 | no answer in 50 minutes |
| the same on 19 random skew cells of volume 40 to 140 (`exact_skew.py`) | **impossible**, complete; but see 21.6 |

So a rule that lets only strands within distance 4 pay does not exist. The patches found do not have to extend to a whole packing. **Danger:** a whole torus of this kind would have cost above 3L/4 and would refute the window rule for runs up to 3. The torus rows test this. "Complete" is the claim of the solver; no separate certificate was made.

### 21.6 The counting statement is false
**The window rule fails for runs of 3 as well.** Status: computed, checked by two independent programs.

The search over random skew cells (`exact_skew.py`, 543 cells of volume 40 to 700 solved) found 536 impossible and **7 with a packing that has no positive charge and an M edge with at least 3 jogs**. Unrolled to ordinary boxes they are in `violators_runs3.txt`. Runs at most 3, no reversals. Cost / (3L/4) by `no_reversal_attack.cpp` and by `check_table_on_packings.py`, same values: 1.0056, 1.0041, 1.0040, 1.0036, 1.0034, 1.0028, 1.0022. The first has 26 pairs against slack 24 in a cell with 118 edges (lattice (10,0,0), (5,4,0), (2,0,4)).

- So Section 21.5 cannot be completed: there is no proof of slope 4 with the plain window heights for runs of 3 or more. For runs up to 2 nothing is known against it.
- The annealing (2.9 thousand million evaluations) missed these packings. Its tori had at most 150 vertices and no skew. **Lesson:** use skew cells and an exact solver before trusting such a search.
- The formulas in 21.1 and 21.4 stay valid.

## 22. Back to one table of offsets
Status: **experiment, floating point. No proof.** No reversals; runs of any length and infinite lines allowed.

Two old tables of Section 14 (cycles 13 and 15) were tried on the 7 violators, which they had never seen: largest cost 0.755 and 0.839 of the limit. So the offsets repair these packings with much room.

`table_attack.cpp` is the fast attack program with a table (it gives the same values as `check_table_on_packings.py`). It broke the old tables on flat strands that jog often (1.105, `4 4 2 0 wwnwnnwn 5 eesesses`). `table_train.py` repeats: attack, add the worst packings, fit again. Short test, offsets at most 1, 16 attack seconds in each cycle:

| cycle | packings | fit: largest | attack: largest |
|---|---|---|---|
| 0 | 304 | 0.889 | 1.167 |
| 1 | 344 | 0.889 | 1.048 |
| 2 | 358 | 0.889 | 0.963 |
| 3 | 362 | 0.889 | 0.944 |

This pool did not contain `eeuunn`, which keeps every table at 1 or more.

### 22.1 Long training
With `eeuunn` in the pool, 50 minutes for each table, 2 attackers of 60 s in each cycle (`table_train_log.txt`):

| table | offsets at most | cycles | packings | broken in cycles | after that |
|---|---|---|---|---|---|
| A (`table_A.txt`) | 1 | 41 | 478 | 0 and 1 | 39 attacks, none above 1 |
| B (`table_B.txt`) | 1/2 | 45 | 486 | 0 and 1 | 43 attacks, none above 1 |

The largest value is always `eeuunn`, which is exactly 1. Mean of the fitted packings about 0.76.

### 22.2 Skew cells
`table_attack.cpp` now handles skew cells (`SKEW=1`; format `L a b c s t u` for the lattice (a,0,0), (s,b,0), (t,u,c)). It gives the seven violators of Section 21.6 the same values in the small skew cell as in the unrolled box. Attack on the tables, 4 runs of 100 s, 50 million evaluations: **largest 0.933** (table A) and 0.929 (table B), nothing above 1. The seven violators have 0.70 to 0.72.

So both tables pass every test so far, for runs of any length, without reversals. This is evidence, not proof.

### 22.3 The statement to prove: every single strand
Give each strand its joints and **half** of the cost of each of its real crossings. If this is at most 3/4 for each edge of the strand, in every packing, then the packing is below 3L/4. This statement is local: one strand and the strands that cross it.

- Tables A and B were not trained for it. Attack: 1.083 at most.
- `strand_train.py` trains one table for exactly this. First two cycles: fit 0.941 and 0.977, attack 1.124 and then 1.034. See 22.4.
- If such a table exists, the next step is a complete check: for one strand, the largest cost over all ways to place the neighbours. The neighbours needed are short pieces only, because a crossing depends on one edge of context.

### 22.4 Training for single strands
Status: experiment, floating point. `strand_train.py`, 75 minutes for each table (`strand_train_log.txt`).

| table | offsets at most | last fit: largest | attacks |
|---|---|---|---|
| S1 (`table_S1.txt`) | 1 | 1.0000 | 7 cycles without a break (16, 17, 20 to 24 among the last 13), last breaks 1.0048, 1.0030, 1.0044 |
| S2 | 1/2 | 1.0039 | always above 1 |

**Error found afterwards.** The attack in this mode forgot the fixed cost of infinite straight strands (1/2 for each edge); the fit had it. Corrected in `table_attack.cpp`. With the correction table S1 has strands up to **1.025**, all found so far from a small family of skew cells, and a new training stays at 1.0037 after 3 cycles. So "half of each crossing" may be impossible at exactly 1. A split that depends on the crossing is still free. A value of 1.0037 would mean slope 3.985.

### 22.5 The form of a finite proof
Give the cost of a strand to its edges:
- each edge of a straight run gets 1/2 (from the view along the run);
- a joint gives its cost, minus 1/4 for each edge of the two runs beside it, to the shared edge;
- half of each crossing goes to the cell where the crossing is cheapest, at the end nearer to the other strand.

The sum over a strand is its cost (checked to 1e-12). Then take averages over m consecutive edges, and for each window of 2R+1 edges the largest average over all packings. If every cycle of windows has mean at most rho * 3/4, every strand is below rho * 3/4, and the slope is 4/rho. **rho < 18/17 = 1.0588 beats 34/9.**

`window_charges.cpp` finds the largest charges **seen in attacks**, and `window_mean.py` the largest cycle mean (table S1):

| R | m | rho from the seen maxima |
|---|---|---|
| 2 | 1 | 1.69 |
| 3 | 1 | 1.47 |
| 3 | 3 | 1.27 |
| 3 | 5 | 1.19 |
| 3 | 9 | 1.04 |

**These are lower bounds for rho, not upper bounds**: the attacks did not see every packing, and for large m they see less. They only show that this form of proof is not excluded. A proof needs a complete list of the neighbours of a block of m edges.

### 22.6 Direct attack on blocks
Status: search, no proof. `window_charges.cpp` with `BLK=m` (`block_attack.sh`) maximises the mean charge of **one block of m consecutive edges** (charges of 22.5, table S1). 3 runs of 400 s for each m, about 150 million evaluations for each m, skew cells.

| m | largest block / budget of slope 4 | slope if this were the true maximum |
|---|---|---|
| 9 | 1.162 | 3.44 |
| 17 | 1.031 | 3.88 |
| 25 | 1.030 | 3.88 |

So the value 1.04 for m = 9 in the table of 22.5 needs the cycle mean (overlapping windows); a single block of 9 can be worse. For 17 and 25 nothing above 18/17 = 1.0588 was found. The starting packings of the search (scratch pool `p4`) were partly trained examples; `table_pool.txt` in the repository is a smaller pool.

**How local are the crossings?** Over a sample from the same attack (table S1): all of the crossing cost, up to rounding, comes from strands at distance 1 (distance 2: at most 0.076 for a crossing, share below 0.0001; distance 3 or more: none seen). Shared stretches of 1, 2, 3 cells give 48 %, 40 % and 9 % of the cost; 4 cells 2 %; more than 5 cells below 0.1 %. The largest cost of one crossing is 0.5.

### 22.7 Plan for the complete check
1. List all pieces of a neighbour strand that pass at distance 1 from the block (with one edge of context) and their crossing cost. Bound distance 2 and more, and long shared stretches, by a separate finite list.
2. For a block of the strand, bound the largest total by a linear program: at each lattice point near the block at most one state (one of 15 pairs of edges, or empty), and pieces must agree with the states.
3. Do not list all blocks (610,000 windows of 11 edges up to symmetry). Start with cheap bounds, find the worst cycle of windows, compute only its windows exactly, repeat.
4. If the largest cycle mean is below 18/17, make the numbers exact. Then add reversals.

### 22.8 Training with the corrected cost
Eleven cycles from table S1: fit between 1.0034 and 1.0043, attacks up to 1.0195, about 700 to 1,200 strands above 1 in each attack. The value 1 is not reached with offsets up to 1 and equal halves; the fits stay near 1.004.

(End of this training, 33 cycles: fit 1.0047, attacks still up to 1.0074. The value 1 was not reached.)

## 23. A guaranteed limit for a strand
Status: **computed, floating point; the gaps are listed in 23.4. Not a proof.** This replaces the plan of 22.7: no list of blocks is needed.

### 23.1 The method
Take one periodic strand S and one table of offsets.
1. A **contact** is a point s of S and a neighbour point p that is not on S. A strand N through p crosses S over a chain of cells. Give the half cost of the crossing in equal parts to those cells of the chain where N is at distance 1. Each such cell is one contact.
2. For each contact, list all pieces of N (the two edges before p and the two after it) and the largest part that a crossing with this piece can give, over all ways to continue N. `strand_limit.cpp` does this by a search with pruning.
3. Linear program: a weight for each piece of each contact and for each state (pair of edges) of each lattice point near S. At most one state for each point; the pieces of one contact that use a state (or an edge) at a point weigh at most as much as that state (edge); an edge has the same weight at both ends; no edge goes into S. Maximise the total.

Every real packing around S gives a solution with weights 0 and 1. The average over all shifts along S is again a solution, so **neighbours that are not periodic are covered too**. Joints of S plus the maximum is therefore a limit for the cost of S.

### 23.2 Results
Plain window rule (no table), limit divided by the budget of slope 4: `e` 1, `en` 0.833, `een` 1, `enu` 0.667, `eeen` 1.083, `eenn` 1.083, `eenu` 0.833, `eneu` 0.833.

One table (`table_K5.txt`, offsets at most 1/2), trained with cutting planes (`strand_limit_train.py`) for all 16 periodic shapes with at most 5 edges, no reversals: **largest limit 1.0075** (`eeenn`); next `eeeen` 1.003, `eenn` 1.001, `e` 1. 34/9 needs 18/17 = 1.0588.

Test (`strand_limit_test.py`): 23 strand shapes from real packings of the attacks, same table: the limit was never below the cost seen in a packing; smallest margin 0.020. This table is not trained for longer shapes (`eennuu`: packing 1.146, limit 1.206).

**All 81 shapes of up to 7 edges** (`table_K7.txt`, offsets at most 1/2, 18 rounds, log `table_K7_log.txt`; stopped by a restart of the machine when it was nearly level): largest limit **1.0340** (`eeeenn`), next `eeeeenn` 1.0332, `eeenn` 1.0329. The linear program that proposes tables was at 1.031, but that number is not a lower limit for all tables. 1.0340 would mean slope 3.868.

`strand_limit_unseen.py` computes the limit for shapes that were not in the training.

| `table_K7.txt` on unseen shapes | shapes | largest limit | above 1.0588 |
|---|---|---|---|
| all with 8 edges | 133 | 1.0348 (`eeennnuu`) | 0 |
| random, 9 to 16 edges | 512 | 1.0667 (`eeennuuwwndd`) | 1 |

`strand_limit_loop.py` repeats: train on the worst shapes, compute all known shapes again, search for bad shapes by small changes of the worst ones, add them. (It was written for the scratch folder; file names are in the script.)

**Correction about the first two rounds of the loop** (`table_loop_round1_log.txt`). They reported largest limits 1.0404 and 1.0792, and 0 and 2 changed shapes above 1.0588 (`eenennen` 1.0792, `eeneenennen` 1.0682). These rounds were not complete: the evaluation stopped after 900 s, and the shapes it had not reached (more than 200 each round) were dropped from the test set without a message. `eenennen` was also not in the training set; its limit was 1.034 with `table_K7.txt` and rose to 1.0792 with the new table. So a table gets worse on shapes that are left out. The loop now never drops a shape, trains on 140 shapes instead of 90 (chosen by the largest limit ever seen), and prints how many shapes it really computed.

**Two program errors, found and fixed.** `strand_limit.cpp` lost some pieces: (1) a cell kept the offsets of its previous word while the left part was built, so a pruning limit was wrong; (2) a chain of more than 7 cells raised the value against which *all other* pieces were pruned. On six test shapes the largest loss of a piece was 0.029. Now long chains get their own partial upper limit, so they are no longer dropped. Check: with short chains (at most 3 cells, vertical runs at most 2) the program with pruning and the one without agree on all 8077 pieces. All 214 shapes of up to 8 edges were computed again with `table_K7.txt`: the largest limit is still 1.0348, none is above 1.0588, and the largest change of an 8-edge shape is +0.0051. The 512 random shapes of the table above were **not** computed again, except `eeennuuwwndd` (1.0670).

### 23.3 The window version (not finished)
Take m consecutive sites of S and only the pieces at these sites; sites outside the block are forgotten. The limit is still valid, and it also covers strands that are not periodic. If c letters are known on each side, a piece that runs past the known word gets its partial upper limit. Means over all positions of a repeated shape, `table_K7.txt`, limit divided by the budget of slope 4:

| c | m | `een` | `eenn` | `eeenn` | `eennenn` | `eeeenn` |
|---|---|---|---|---|---|---|
| 8 | 4 | 1.0442 | 1.0416 | 1.0584 | 1.0297 | 1.0556 |
| 10 | 4 | 1.0287 | 1.0348 | 1.0473 | 1.0262 | 1.0552 |
| 10 | 8 | 1.0279 | 1.0308 | 1.0404 | 1.0235 | 1.0467 |
| whole strand | | 1.0255 | 1.0273 | 1.0329 | 1.0203 | 1.0340 |

So blocks lose little (0.003 to 0.013 with c = 10, m = 8).

**Block lemma.** Let rho be fixed. Suppose for every strand S and every starting point there is an m <= M such that the limit of the block of m sites after this point is at most rho * (3/4) * m. Then the mean cost of S is at most rho * 3/4: cut S into such blocks one after the other. No repetition of S is needed.

This turns the claim into a search tree: extend the known word on the left or right until some m works. Size estimated by random descents (`strand_blocks_size.py`, words of at most 18 letters, first letter fixed, other symmetries not used):

| rho | descents | leaves (estimate) | open at 18 letters |
|---|---|---|---|
| 1.2 | 49 | 2.2e7 | 0 |
| 1.12 | 36 | 4e8 | 0 |
| 1.0588 | 28 | 5e9 | 3 |

The estimates are rough (28 to 49 samples). Most words are decided with 12 to 15 letters, but this is about 1000 times too many. **Tried and dropped:** letting the piece search continue the strand itself where the known word ends. It is far too slow and is worth about one or two more known letters.

Ideas to make the tree smaller: extend the side whose unfinished pieces cost most; a potential at the block ends, so that a cheap part pays for a dear one next to it; use all symmetries; a table trained for the blocks and not for whole strands.

**Sharper limits for unfinished pieces.** Four changes, all in `strand_limit.cpp`:
1. If the next cell of S is only partly known (a vertical run of known least length), all its possible forms are tried. Before, nothing about it was used.
2. If only the first or last letter round a cell is unknown, the offset is the worst over the possible letters, not the largest offset of the table.
3. The same in the partly known cell.
4. A pattern that cannot cross counts 0, not 3.

Check (`strand_window_test.py`): on 73 random words, a longer known context never gave a larger value (226807 comparisons). This is a test, not a proof.

**Free cuts.** Not every starting point must work; it is enough that S can be cut *somewhere* into good blocks. `strand_cuts.py` computes the best mean over all cuttings of a periodic strand if each block with its context sees N letters (`table_K7.txt`):

| shape | N=11 before | N=11 now | N=12 now | N=13 now |
|---|---|---|---|---|
| `een` | 1.1825 | 1.0707 | 1.0426 | 1.0413 |
| `eeenn` | 1.2647 | 1.0789 | 1.0577 | 1.0491 |
| `eeeenn` | 1.2605 | 1.0960 | 1.0731 | 1.0611 |
| `eenn` | 1.1760 | 1.0888 | 1.0835 | 1.0594 |
| `eennenn` | 1.1755 | 1.0815 | 1.0570 | 1.0449 |

18 random shapes of 9 to 14 edges get at most 1.0588 first at N = 10 (2 shapes), 11 (4), 12 (9), 13 (2), 14 (1). Before the change, 9 random shapes needed 12 to 15, one of them more. There are 38407 words of 10 letters up to symmetry, and each further letter multiplies this by about 3.9. The best cutting of one strand uses the whole strand; for a proof the cuts must follow from a finite rule (a potential on words, or a finite set of good cuts). That rule is not made yet.

**Tried:** extending the side whose unfinished pieces cost most: the middle number of letters falls from 13 to 11, but a few long branches dominate the estimated size, which does not fall. A potential that depends on 2 to 6 letters round the cut, fitted on 334 sampled windows: overfitted, no use at this sample size (2 of the windows were not even self-avoiding).

**Training, first full round with the repaired program:** the 140 trained shapes came down to 1.0327, but 8 of 1205 known shapes, 44 of 2880 changed shapes (largest 1.0941) and 2 of 679 random ones were above 1.0588. Offsets that no trained shape uses can drift; the training now has a small price for leaving the start table, and the core shapes always stay in the pool.

### 23.5 A finite cut rule
This makes the free cuts of 23.3 into something that covers **every** strand without reversals, periodic or not.

**Rule.** Fix N and rho. Let v(x,a,b) be the block limit for the sites a..b-1 of a word x of N letters, seen only through x. For each word x and each cut position p (3 <= p <= N-3) keep a number u(x)[p] >= 0 with

    u(x)[p] >= min( max over y of u(y)[p+1] ,  min over a<p of u(x)[a] + v(x,a,p) - rho (p-a) ),

where y runs over the words that can come one step before x. For the last position p = N-3 only the second part is available.

**Lemma.** If a finite u exists, every strand without reversals has mean cost at most rho.
*Proof.* Walk along the strand. Suppose that for the window y at step t each position p has a cutting of the strand from the start up to p into blocks with (sum of limits) - rho (number of sites) <= u(y)[p]. Then the same holds for the next window x: if the first part gives the minimum, keep the cutting that y had for the same place; if the second part does, add the block a..p to the cutting up to a. At the start take u = 0 and the empty cutting. So the cost of L sites is at most rho L + max u + a constant for the ends. Divide by L.

**Computing it.** Start with u = 0 and only raise it. It either stops (this proves the statement for that rho, up to rounding of the numbers) or runs away. Bisection on rho gives the threshold. Words are counted up to the 48 symmetries; the limits do not change under them (12 random checks, difference 0). Programs: `strand_words.py`, `strand_word_limits.py`, `cut_rule.py`, `cut_rule.cpp` (fast; also lists the words on the worst cycles, so that only these need more letters).

| N | words | threshold | note |
|---|---|---|---|
| 9 | 9889 | 1.3205 | all words; Python and C++ programs agree |
| 10 | 38378 | 1.1617 | all words |
| 11 | 149423 | 1.12 | 4275 words refined; at 1.11 it is stuck on strands made of runs of length 2 (`eennuu` and relatives) |
| 12 | 582155 | 1.11 | 4635 words refined; 32000 words were not yet enough for 1.10 |

These numbers used an older `strand_limit.cpp`, which was wasteful:

**A loose limit, fixed.** On the stuck strands the whole-strand limit is only 1.017 (`eennuu`) and 1.007 (`eennuueessdd`). With 4 known letters on each side, crossings that run off the *left* end were charged 0.15 to 0.21 per site; seen with a long view they are worth about 0.01. The cause: when the left end was unknown the program gave its limit at once and did not use the known letters on the right. Now it goes on to the right (cell by cell, with the unknown left cell as one more condition), and it uses the side on which S and its neighbour separate when that is known.

Tests of the new program (table H0): longer view never gives a larger limit (638122 comparisons); never below the value of the old program with 12 letters of context on *finished* crossings (1829628 comparisons). A first version of this test reported thousands of violations. They came from the old program, which marks chains of more than 7 cells as finished although they are only upper limits; with those marked correctly there are none.

| shape, best cutting | N=11 old | N=11 new | N=12 old | N=12 new |
|---|---|---|---|---|
| `eennuu` | 1.1289 | 1.0862 | 1.1078 | 1.0718 |
| `eennuueessdd` | 1.1232 | 1.0802 | 1.0962 | 1.0620 |
| `eeenneeeuu` | 1.0842 | 1.0735 | 1.0670 | 1.0617 |
| `eeennuuwwndd` | 1.1065 | 1.0573 | 1.0782 | 1.0360 |
| `eeeenn` | 1.0803 | 1.0697 | 1.0610 | 1.0576 |

Thresholds with the new program (the table above is from the old one). Every strand without reversals is covered; floating point.

| N | threshold or smallest bounded rho | words refined at this N |
|---|---|---|
| 9 | 1.1680 | all |
| 10 | 1.1086 | all |
| 11 | 1.09 (stuck at 1.08: every word on the worst cycles found was already refined) | 2373 |
| 12 | 1.08 (stuck at 1.07 after 15969 words) | 189 |
| 13 | **1.07** | 550 |

At N = 13, rho = 1.06 is out of reach with these limits: the periodic strand `eennuu` (two up, two across, two back) already needs 1.0674, with all its words refined. For comparison its best cutting is 1.0562 at N = 14, 1.0515 at N = 15 and 1.0480 at N = 16, and 1.0173 for the whole strand.

**A longer view for a few words only.** Every strand that runs through a word x of N letters runs through some longer word l x r, with one letter added on each side. So for each block of x, the maximum over all possible l x r of the limit of that block computed inside l x r is again a limit for x. The states stay words of N letters, and only the words on the worst cycles pay for the longer view (at most 25 extensions, 16 for `eennuueennuue`; repeating it gives two letters on each side). For `eennuu` at N = 13 this lowers the best cutting from 1.0674 to 1.0527, below the target 18/17 = 1.0588. This is a limit for this one strand only; the run for all strands is in progress. Programs: `strand_word_limits_extended.py`, `cut_rule_refine_extended.py`.

**Result (computed, floating point, not a proof): 1.0585 is bounded for all strands without reversals**, N = 13, with 48530 words refined and 1459 of them with the longer view. Largest excess 0.8563. This is just below 18/17 = 1.0588; as a slope 4/1.0585 = 3.7789 against 34/9 = 3.7778. The margin is thin, and 1.055 is still unbounded (its worst cycles are long and mostly made of words that are not refined).

**A bug found and fixed on the way.** `strand_limit.cpp` computes the turning cost of a strand by trying longer words when a straight run leaves the view. From 14 letters on it gave up and counted the open case as cost 0, which is too low. This affected 8667 of the 48530 refined words with 13 letters (up to 0.136 at one site), 2511 of 15969 with 12, 76 of 2373 with 11, 8 with 10 and 3 with 9. All limits in `cut_rule_limits` are corrected; the thresholds for N = 9 to 12 in the table above were computed before the fix and were not recomputed. The program now goes on to 26 letters; the values are the same for 24, 28 and 34 letters. That they stay the same for every longer run still needs a short argument (the heights repeat with the run length modulo 4).

**Checks after the fix.**
- `cut_rule_check.py` (separate Python program, no shared code with `cut_rule.cpp`) tests the finished table at every word: 2270363 words, 8856090 predecessor links, 0 violations. Write the table with `DUMP=u.bin ./rule 13 C 1.0585 1.5 5 1 val*.txt`.
- 270 words compared with random views longer by 1 to 3 letters on each side: 7560 blocks, no limit is exceeded. This is the test that found the bug.
- 70 corrected words computed again from scratch: largest difference 9e-7.

These test the cut rule and the limits against each other. They do not test the crossing cost model itself.

**To resume.** In `corridors/best_heights`, copied to a work folder: build with `g++ -O2 -o strand_limit strand_limit.cpp` and `g++ -O2 -pthread -o rule cut_rule.cpp`; unpack `cut_rule_limits/*.xz` (the limits for all words computed so far, with `table_H0.txt`); make the word lists with `python3 strand_words.py 12` and `python3 strand_words_last_step.py > /dev/null && mv words13.tmp words13`; then `EXE=./strand_limit OMP_NUM_THREADS=1 python3 cut_rule_refine_extended.py table_H0.txt 13 6200 1.055 1.05`. The limits belong to this table only; another table needs them all again. N = 14 would have about 9 million words.

**Table.** The training round with the core shapes always kept gave `table_H0.txt`: 4323 known shapes max 1.0408, 2080 mutants max 1.0408, 679 random shapes max 1.0353, none above 1.0588. All numbers here use it.

### 23.6 Mixing with 6 alpha <= L + C, and what files 18 to 20 add

Files 18 to 20 were read and partly checked here: `check_pareto_and_pinwheel.py` passes; 24 alpha <= 7 L - C holds on the 498 stored polygons; the Width-1 Band numbers of file 20 for the 498 stored polygons (`BEST4` 4.4118 and 4.5, `MEAN4` 4.3784) are reproduced. The written proofs of file 18 were read, not refereed.

**The mix.** The curve of this section gives 3 alpha <= (sum of strand costs), and `six_alpha_le` (Lean) gives 3 alpha <= (L + C)/2 for the same polygon. So any weighted average with weight b on the second is a bound too. Per site, in units of 3/4, the second costs 2/3 at a straight site and 4/3 at a corner, so exactly 1 on a strand with C/L = 1/2, such as `eennuu`. The limits already computed can be used again: `MIX=b ./rule ...`.

| shape | C/L | table, N = 13 | table, N = 16 | mix b = 0.1 (N = 16) | b = 0.2 |
|---|---|---|---|---|---|
| `eennuu` | 0.50 | 1.067 | 1.048 | 1.043 | 1.038 |
| `eennuueennddeenndd` | 0.50 | 1.062 | 1.042 | 1.037 | 1.033 |
| `eeennn` | 0.33 | 1.041 | 1.040 | 1.025 | 1.010 |
| `een` | 0.67 | 1.044 | 1.037 | 1.044 | 1.052 |
| `eneu` | 1.00 | 0.918 | 0.918 | 0.959 | 1.001 |
| `enenueu` | 1.00 | 0.972 | 0.962 | 0.999 | 1.037 |

These are best cuttings of single periodic strands, floating point. They suggest that about 1.045 is possible for all strands, a real margin below 18/17 = 1.0588. For all strands nothing below 1.0585 is computed yet: with the mix the rule is unbounded at 1.05 until the strands with many corners are refined (they were never on a worst cycle before). That run is in progress (b = 0.12).

**Reversals: use the clamp of file 19 (Angle A2, Obstacle 1).** Set the offset to 0 on every piece next to a vertical run that doubles back. At those pieces the curve is the window curve of the Lean proof, so the turn costs what it costs there. To do: compute the strand limits for words with reversals under this rule. Not tested. A warning: the estimate 3.90 in file 19 is based on the 0.7689 of Section 22.5, which leaves out reversals and runs longer than 3; the limits of this section for all runs are the ones to use.

**Why file 20 matters here.** Its linear program shows that payments between single vertices stop at 34/9 also for the Width-1 Band. The strand limits of this section are not of that kind: they bound the cost along a whole piece of a strand with its neighbours consistent. The band itself is a candidate for a second curve in the mix.

### 23.7 Where slope 4 is tight for two curves (computed on examples)

`crystals_two_curves.py`, the 1176 periodic crystals of file 20, both curves, **without** closing the net flux. Unit 3L/4, so 1 is slope 4. Cut: near-window heights found by annealing, so an upper value. Sharp: linear program.

| | above 1 | largest |
|---|---|---|
| cut | 0 | 1, only `eennuu` and `ennuue` (the same strand up to symmetry and direction) on the side-3 box |
| sharp | 3 (`enneuu`, `ennuwunn`, `enuuwuun`) | 1.1111 |
| mix, weight 0 to 0.6 on sharp | 0 | 1, only the same strand |

- On the three crystals that beat the sharp curve, the cut curve costs 0.6667, the least possible (only the vertical part L/2).
- On `eennuu` both curves cost exactly 1. So a **local** proof with these two curves cannot give more than slope 4, and must be exact there. Nothing seen here forbids slope 4.
- The band of file 20 has at least the sharp cost used here, so it cannot do better on `eennuu` either.
- The constant +4 cannot come from such a local argument. If for one shortest polygon of each nontrivial knot the band cost satisfied S <= 3L/4 - 2 (file 20: true on the 498 stored polygons, equality at the trefoil), then 3 alpha <= 3L/4 - 2, and because alpha is an integer and L is even, Len >= 4 alpha + 4. This is tested on many polygons of real knots in branch `research/band-save-knots`.
- **The choice of the shortest polygon matters.** S <= 3L/4 - 2 is **false** for some shortest trefoil polygons without the forbidden patterns: `nwwsdseennwnuussdddeeuuw` (L = 24) has S = 3L/4 - 1. Square moves of equal length lead from it to polygons with S = 3L/4 - 3 = 15 = 3 alpha. Both values were checked with the exact Python cost. So the statement to aim for is about a shortest polygon with the smallest S (normal form of file 15). Programs and fixed batches: `corridors/band_runs/` (`run_batches.sh`).

**Large sets of real knots (search, not a proof).** `corridors/band_runs/run_sets.sh 1 249 80` made shortest polygons up to symmetry (383,941 classes, 18.4 million polygons) for the 249 knots up to 10 crossings, and longer polygons up to L + 8. The cost does not change under the 48 symmetries, reversal and start point (23,904 images). For 24 of 41 knots the number of shortest polygons equals the published one (3_1: 3328, 4_1: 3648, 5_1: 6672, 5_2: 114912, ...). The other sets are only partly complete. Files: `sets_1_249.tar.xz`, `sets_1_249.txt`.

| statement | about 21.7 million tests (repeats included) |
|---|---|
| one view: smallest BEST4 <= L/4 - 1 (gives Len >= 4 alpha + 4) | never false; equality at some polygons of 3_1, 4_1, 5_2 |
| S <= 3L/4 - 2 | false for a few polygons of 3_1, 5_1, 5_2; for every knot some shortest polygon satisfies it |

**The band alone is not enough for large polygons.** `band_crystals.py` (835 crystals of side 4, each view separately, unit L/4): the packing of staircases `enu` costs 1.333 in **every** view, and 9 crystals are above 1 in every view. A large polygon that is mostly such a packing would break the one-view statement. It is not known if a shortest polygon can look like this. On these 9 the cut curve costs 0.667, and the smaller of (band in the best view, cut mean over the views) is at most 0.75 on all 835. On the side-3 box `eennuu` stays at exactly 1 for both. So the statement to prove is: **for some shortest polygon, one of the two curves in one of the three views costs at most L/4 - 1.**

**Consequence for the table.** `table_H0` was trained alone. With the mix it need not be good on straight strands, where 6 alpha <= L + C already helps. `strand_limit_train_mix.py` trains the table for the mix (`MIX=b`). Result `table_M25.txt` (b = 0.25; the other weights 0.15, 0.35, 0.45 gave 1.0175, 1.0120, 1.0583 when stopped):

| shapes (mix 0.25, limits of whole periodic strands, no reversals, floating point) | number | largest | above 1.0588 |
|---|---|---|---|
| trained | about 90 | 1.0065 | 0 |
| shapes known from the older loop | 3491 | 1.0247 | 0 |
| random, 8 to 20 edges | 731 | 1.0361 (`eennuwwssu`) | 0 |
| changed copies of trained shapes | 1548 | 1.0335 (`eneunwnd`) | 0 |

For comparison `table_H0` without the mix has 1.0408 on its training set. 1.0361 would be slope 3.86, but this is a sample of shapes, not all strands; the search over all strands with this table is running. The bad shapes can be added to the training.

### 23.4 What is missing
- Longer shapes, and strands that are not periodic. For these the block search of 23.3 must be made small enough to run.
- Crossings with no cell at distance 1 (very small in 22.6, not bounded).
- The search stops at vertical runs of more than 6 edges inside a crossing, but chains of more than 7 cells on one side now get an upper limit.
- Exact arithmetic. Reversals. The gluing details (N5).

**Strand search with the mix-trained table (`table_M25.txt`, b = 0.25), state on 29 December.**
- Going from the 10-letter limits straight to N = 13 stalls: after 18606 refined words (and 1593 with a longer view) rho = 1.0585 is still unbounded, and the number of words on the worst cycles does not fall (29917, 32272, 40143, 36378, 44645). A sample of 600 cycles met 113936 different words, 112414 of them not refined. This is slow refinement, not evidence of a bad strand.
- N = 11 cannot get below 1.10: the three words left, `eneusuwnwds`, `enuwusesdwd`, `enunwdwsuse`, all fully refined, spell `eneusuwnwdsd` repeated. That word closes up after 12 steps, so it is not a strand; 11 letters are too few to see it. Words with 12 or more letters exclude it.
- So the search now refines N = 12 first (one 12-letter limit covers about four 13-letter words) and then N = 13 (`cut_rule_refine_mix_ladder.sh`).
- Corner-heavy strands, where the mix is most expensive: 129 random periodic strands of 4 to 16 letters, largest mixed cost 1.0314 (`eenunwnd`), none above 1.0588 (`corner_strands_test.py`).
All of this is floating point and leaves out reversals.

**Ladder result.** With 16357 words of 12 letters refined, N = 12 is bounded at rho = 1.10, not at 1.08. N = 13 (28206 words refined) is not bounded at 1.08 either. At N = 12, rho = 1.08, only 1 of 921 different worst cycles has all its words refined: the coil `eneusuwnnndwswunuesssd` (period 22). Its cost as a whole strand is 1.0299, so the excess comes from the short view (`cut_rule_cycles.py`). Next: the table is trained again with this coil and the 59 other hardest unseen strands added (147 shapes in all); a new table needs new word limits.

**Retrained table `table_M25b.txt`** (147 shapes, `training_shapes_M25b.txt`; same mix b = 0.25). Largest mixed cost on the training shapes 1.0059; the linear program gives 1.0058 as the best possible with these cuts. On shapes it was not trained on:

| unseen shapes | number | largest | above 1.0588 |
|---|---|---|---|
| known hard shapes (the part done in 500 s) | 892 | 0.9998 | 0 |
| random, 8 to 20 letters | 713 | 1.0103 | 0 |
| changed training shapes | 1571 | 1.0257 (`eenuuessd`) | 0 |

The old table reached 1.0361 in the same kind of test. Floating point, no reversals, and no statement about all strands: the word search has to start again with this table.

**Word search with `table_M25b.txt`, N = 12.** All words of 9 and 10 letters, about 20000 of 12 letters and 1184 of them with a longer view: bounded at rho = 1.09 and at **1.08** (`cut_rule_refine_mix.py`). The table before it was bounded only at 1.10 at this length. 1.08 with the mix gives slope 4/1.08 = 3.704, so nothing new yet; below 18/17 = 1.0588 is needed. Not yet checked with the independent program. Floating point, no reversals.

**Where this search stopped (29 December).** rho = 1.07 is not bounded: at N = 12 after 31732 refined words, at N = 13 after 16800 more. The number of words on the worst cycles did not settle (between 9918 and 23399 at N = 13), and nearly all of them are not refined. So the smallest level reached with this table is still **1.08**; the smallest with any table is 1.0585 (`table_H0.txt`). Neither proves anything beyond 34/9.

**To resume.** Copy `corridors/best_heights` to a work folder. Build `g++ -O2 -o strand_limit strand_limit.cpp` and `g++ -O2 -pthread -o rule cut_rule.cpp`. Unpack `cut_rule_limits_M25b/*.xz` (all limits for this table; `val12` includes the longer views, `val13x1` holds those for 13 letters). Make the word lists as in Section 23.5. Then, with N = 13:

`MIX=0.25 WC=24 OMP_NUM_THREADS=1 EXE=./strand_limit python3 cut_rule_refine_mix.py table_M25b.txt 13 6200 1.07 1.065 1.0585`

One 13-letter round takes about 10 minutes on 4 cores; `cut_rule_cycles.py 13 1.07` lists the worst cycles and spells the fully refined ones. These commands were tried in an empty folder, with the word lists copied and a short refinement at N = 12. The limits of one table are not valid for another.
