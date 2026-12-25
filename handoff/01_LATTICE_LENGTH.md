# Lattice length and arc index

> **Full handoff for this conjecture:** folder `lattice_conjecture/` on branch `research/arc-index-conjecture`. It replaces this short page and problems L1 to L5, and sign-ups for them go into its own `CLAIMS.md`.

Target: Len(K) >= 4 alpha(K) + 4 for nontrivial knots. Best proved: Len(K) >= (29/9) alpha(K), 29/9 = 3.222.
Full account with all details: `arc_index/WORKING_NOTES.md` (Sections 1 to 18). This file is the short version.

## The method (it is also the base of the ropelength proof)
1. **Dynnikov-Prasolov**: TB(K) + TB(mK) = -alpha(K), TB = greatest Thurston-Bennequin number, mK = mirror image.
2. Take two contact structures on R^3 that turn about the vertical axis at the same speed in opposite senses. Horizontal lines are Legendrian exactly at certain heights that depend on their direction. Vertical lines are always Legendrian.
3. Keep the projection of the curve and change only the heights, so that the curve becomes Legendrian, once in each structure, without changing the over/under information. Then alpha(K) <= (difference of the two contact framings), and this is a count of half-turns along the vertical pieces.
4. Average over several choices of heights and over the directions of projection.

So the task is always: **choose heights that keep the order at every crossing and have small total variation.**

## Results
| Bound | Status | Remark |
|---|---|---|
| 6 alpha <= L + C | WRITTEN PROOF | four choices of heights, three axes; gives 3 alpha <= L |
| Len >= 4 alpha if some shortest polygon has C <= L/2 | WRITTEN PROOF | corollary; 188 of the 249 stored polygons qualify |
| Len >= (19/6) alpha | WRITTEN PROOF, superseded | join every second vertex ("halving") |
| **Len >= (29/9) alpha** | WRITTEN PROOF | better choice of shifts; word computation `arc_index/check_words.py` |
| Len >= (18/5) alpha, (300/83) alpha | **GAP** | see below; do not cite |
| Len >= (58/9) b(K), b = braid index | WRITTEN PROOF | from alpha >= 2b (Cromwell) |

## Evidence for the conjecture
- Table of 801 knots up to 11 crossings (`experiments/inv.csv`): len - 4 alpha is 4 for 3_1 and at least 6 for all others. The lengths are lengths of known polygons, so they are upper bounds for Len; a shorter polygon could still break the conjecture. "literature" or "this project" in the column `source` says where the polygon comes from.
- 249 stored polygons up to 10 crossings (`arc_index/polygons.txt`): 6 alpha + 6 <= L + C holds, with equality at 3_1 and 9_40. SEARCH: also when polygons are lengthened to remove corners.
- Searches for long polygons with small L / alpha (`experiments/lattice_heights/*.cpp`) found no counterexample.

## The gap in 18/5 (Section 14 of the working notes)
Cutting corners puts half-edges next to vertical runs. Their heights can leave the window of their level, so the order at a crossing with such a half-edge is not controlled. Any new proof with cut corners must treat this. Halving the polygon avoids it, because no half-edges occur.

## Why the known methods stop
| Method | Ceiling | Reason |
|---|---|---|
| Heights only, any polygon | about 3 (heuristic) | interleaved blocks of parallel staircases saturate the linear program on all three axes |
| Cut corners, fixed directions | 15/4 = 3.75 | turning alone reaches 0.30 per edge (COMPUTED, exact) |
| Halving | 60/17 = 3.529 | even if straight steps cost nothing |
| Halving mixed with the axis bound | 10/3 | the word `dseendwssednwwsdennw` costs 0.3 L in one bound and 0.325 L in the other |
| Payment rule for single strands | none found below 1/3 per edge | the two strands of a conflict must be treated together |

## What a proof of slope 4 needs
Turning plus conflicts at most L/4 (three axes together), for **shortest** polygons. Known helpful facts:
- A shortest polygon of a nontrivial knot has no edges a, b, -a in a row (WRITTEN PROOF).
- Giving each monotone staircase one direction lowers the greatest turning to 0.2125 per edge (COMPUTED for periods up to 10 only).
- For layers of parallel staircases the conflicts cost at most 1/8 per site, half of what is allowed (heuristic).
- "Statement S" (certified by `allwords_v1.cpp`): for all words, directions can be chosen so that turning plus payments is at most 1/4 per edge, **but** the payment rule in it does not cover all conflicts (Section 13).

The constant "+4" is a separate problem. A natural form is 6 alpha + 6 <= L + C. It cannot be found axis by axis: `enuenwdnwsdwseus` has equality without the 6 on one axis.
