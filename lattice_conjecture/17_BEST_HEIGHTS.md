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

## 3. Pinwheels
Values are summed over the three views; slope 4 needs at most 3L/4.

| Packing | L | window rule | allowed for slope 4 | **best found** |
|---|---|---|---|---|
| bad pinwheel, `violators_204.txt` line 11 | 44 | 34 | 33 | **14** |
| stuck pinwheel, largest charge (0.2457) | 58 | 43.25 | 43.5 | **19.5** |

For the first packing the value is the same when pairs up to level distance 5, 9 and 13 are charged (tested in the first version of the model). For two other bad packings the program found no solution in the time given.

So the pinwheel, which stopped all attempts in file 16, is far from the limit when the heights are good. The Blocker Lemma may be avoidable.

## 4. What this suggests
> **Target.** Find a rule for heights and orders on the all-cut curve with total cost <= 3L/4 for every polygon without closed loops nearby, or with a normal form.

1. The rule must be local or an average of simple rules, so that it can be bounded.
2. A natural first step: begin with the window rule and allow local corrections (change one height by 1 where this lowers the cost), then count what is gained at the joints that block 34/9.
3. The best solutions often do not climb half a unit per level. In the first packing two views climb a full unit per level.

What is **not** shown: that the best choice costs at most 3L/4 for every shortest polygon. For the known knots it says only alpha(K) <= L/4, which we know from the table.
