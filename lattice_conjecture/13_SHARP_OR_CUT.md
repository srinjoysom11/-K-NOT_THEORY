# Sharp or cut: a plan that would give 4 alpha <= L

**Status.** The best bound with a written proof is still 34/9 (file 11). This file has a new construction, argued by hand, and one inequality, tested by computer. **If both are proved, then 4 alpha(K) <= Len(K) for every nontrivial knot.** The conjecture has + 4 on top; this file says nothing about that constant.

## 1. The construction
Fix an axis (a *view*). As in file 10, a cell is a site of the plane where the polygon enters by one side and leaves by another, with a vertical run of l edges between. A cell *turns* if the two horizontal edges are perpendicular. For every turning cell with l = 0 or 1 choose freely, in each view:
- **cut** (the rule of files 10 and 11): one piece between the midpoints of the two sides, in a diagonal direction, at level k + d/2;
- **sharp**: two half pieces through the site, in the directions of the two edges, at levels k and k + d. The joint between them is at the site.

All other cells are as before. All cut is the old rule. All sharp has T + F = C/2 in all examples computed, which is Theorem 1 (6 alpha <= L + C). So the two bounds are the two ends of one family, and a change from one kind to the other costs only what the joints show.

The heights are those of file 10: a piece of direction phi at level m/2 gets the height in its window for c, and the mean cost of a joint is max(|D|/2, |t|). Let X be the turning excess plus the mean number of wrong crossings, summed over the three views. As before

    3 alpha <= L/2 + X.

**Crossings in a chain (corrected).** An earlier version let a crossing use any half piece of a sharp strand. That is wrong in a mixed cell; the Lean agent found the gap. Let two strands run through common sides. At each common side one of them is left of the other; we may choose which. The choice fixes the crossings in each cell:
- *Both cut, or both straight:* no crossing if the order stays, one crossing of the two pieces if it changes.
- *Both sharp, turning together:* the crossings are at right angles, so they are never in the wrong order (`below_of_perp` in Lean).
- *One sharp, one cut, turning together:* the sharp strand passes through the site, outside the diagonal. At each of the two sides where it is on the inner side, it crosses the diagonal once with its half piece at that side, at an angle of 1/4. This can be wrong. It is free only if the sharp strand is outside at both sides.
- *Cells where the strands separate:* if one is cut, a needed crossing uses the half pieces at the common side. If neither is cut and one is sharp, it is at a right angle and free.

The cost of a chain is the least number of wrong crossings over all choices of the orders, the same choice for both structures, for each of the four phases of c. Chains with a free end count too, since a mixed cell can cost without a change of order. Program: `chain` in `corridors/sharp_or_cut_sides.cpp`.

*Still to be written carefully:* several strands in one square, crossings of strands without a common side, and closed chains (they occur in the periodic test packings, not in polygons; the program does not count them).

## 2. The inequality
**Conjecture S.** For a closed lattice polygon without a,b,-a, some choice of sharp and cut cells has X <= L/4.

*It gives slope 4:* 3 alpha <= L/2 + L/4 = 3L/4. A shortest polygon of a nontrivial knot has no a,b,-a (`open_moves`, proved in Lean).

**The simple rule fails.** "Least turning, and then as many sharp cells as possible" does not look at the neighbours. With the correct cost of mixed cells it breaks the limit by up to 0.06 per edge: on the 4x4x3 torus, strands `nuneddenunnuneddenun` from 0, `eueede` from 1, `eddssddeeuunnuue` from 5, it gives X = 13, while 10.5 is allowed and all cut gives 9. So the choice must depend on the neighbours, or avoid mixed cells.

## 3. Tests (all with the corrected cost)
| Test | Result |
|---|---|
| Packings that broke earlier targets (A, J25, J34, the three regions of file 12) | best choice X <= L/4 in all. Packing A: X = 18, allowed 24.75, old rule 27 |
| All cut, all sharp | give the old T + F' and C/2 on these packings |
| Search against the best choice (`sharp_or_cut_search.cpp`, 29 runs on tori with sides 3 to 6; excluded: a,b,-a, box words, short cuts in thin boxes, closed strands) | no violation; equality reached in 20 runs |
| Search against the simple rule | fails, see above |
| 273 stored polygons of 249 knot types without a,b,-a | best choice: X <= L/4 always (least room 1.5, at the trefoil), and (L/2 + X)/3 is never below the known arc index |

"Best choice" is found by local descent, so it is an upper bound for the true minimum; this is the safe side. The searches do not prove Conjecture S.

## 4. How to prove it
1. *Construction.* Write Section 1 in full; in Lean, a cell builder with a free choice per cell.
2. *A rule.* Find a local rule for sharp and cut cells that uses the neighbour strand. First candidate: start with all cut, and make a corner sharp only where a tight chain of file 11 ends or passes (a straight strand against a,b,b,a).
3. *Crossings.* List the chains that can still cost under this rule.
4. *Payments.* Use `cell_lp.py` with the new list. All words with T = L/4 should then be free of payments. If a local payment scheme with total L/4 exists, the proof is a finite check as in file 11.
