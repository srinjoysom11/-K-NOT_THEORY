# Sharp or cut: a plan that would give 4 alpha <= L

**Status.** The best bound with a written proof is still 34/9 (file 11). This file has a new construction, argued by hand, and one inequality, tested by computer. **If both are proved, then 4 alpha(K) <= Len(K) for every nontrivial knot.** The conjecture has + 4 on top; this file says nothing about that constant.

## 1. The construction
Fix an axis (a *view*). As in file 10, a cell is a site of the plane where the polygon enters by one side and leaves by another, with a vertical run of l edges between. A cell *turns* if the two horizontal edges are perpendicular. For every turning cell with l = 0 or 1 choose freely, in each view:
- **cut** (the rule of files 10 and 11): one piece between the midpoints of the two sides, in a diagonal direction, at level k + d/2;
- **sharp**: two half pieces through the site, in the directions of the two edges, at levels k and k + d. The joint between them is at the site.

All other cells are as before. All cut is the old rule. All sharp has T + F = C/2 in all examples computed, which is Theorem 1 (6 alpha <= L + C). So the two bounds are the two ends of one family, and a change from one kind to the other costs only what the joints show.

The heights are those of file 10: a piece of direction phi at level m/2 gets the height in its window for c, and the mean cost of a joint is max(|D|/2, |t|). Let X be the turning excess plus the mean number of wrong crossings, summed over the three views. As before

    3 alpha <= L/2 + X.

**Crossings in a chain.** Two strands with common sides cross at most once, at a place of our choice in the chain. In a cell where a strand is sharp, the crossing may use either of its half pieces.
- Perpendicular pieces are never in the wrong order (`straight_crossing` in Lean), so a sharp cell next to a straight strand often makes the crossing free.
- Two sharp strands that turn together: the one that turns first meets the other at a right angle, so this crossing is free too.

*Still to be written carefully:* the planar picture of these crossings, several strands in one square, and that the choice of places does not depend on the structure (the Lean agent has an argument for the last point).

## 2. The inequality
**Conjecture S.** For a closed lattice polygon without a,b,-a, some choice of sharp and cut cells has X <= L/4.

*It gives slope 4:* 3 alpha <= L/2 + L/4 = 3L/4. A shortest polygon of a nontrivial knot has no a,b,-a (`open_moves`, proved in Lean).

**Fixed rule.** Take least turning, and among those choices the largest number of sharp cells. By hand, for l = 0: a corner stays sharp unless the cell just before or after it turns the opposite way (left next to right). So the rule should depend only on a few edges. This locality is not proved, and cells with l = 1 are not worked out.

## 3. Tests
| Test | Result |
|---|---|
| Packings that broke earlier targets (A, J25, J34, strands B, the three regions of file 12) | X <= L/4 in all. Packing A: X = 18, allowed 24.75, old rule 27 |
| Search against the best choice (`sharp_or_cut_search.cpp`; 31 runs on tori with sides 3 to 6; excluded: a,b,-a, box words, short cuts in thin boxes, closed strands) | no violation; equality reached in 20 runs |
| Search against the fixed rule (`sharp_rule.cpp`, 32 runs, 16 million evaluations) | no violation; equality reached in 23 runs |
| 273 stored polygons of 249 knot types without a,b,-a | (L/2 + X)/3 is never below the known arc index (least difference 0.5), and X <= L/4 always (least room 1.5, at the trefoil) |

"Best choice" is found by local descent, so it is an upper bound for the true minimum; this is the safe side. The searches do not prove Conjecture S. They cannot see violations that need large cells or long strands. Unlike file 12, no flip lemma and no shortest polygon is needed so far.

## 4. How to prove it
1. *Construction.* Write Section 1 in full; in Lean, a cell builder with a free choice per cell.
2. *Turning alone.* Show T <= L/4 for the fixed rule; the linear program of file 11 already gives this for the old rule.
3. *Crossings.* After the fixed rule only chains without a sharp cell can cost: both strands run through straight cells and through left-right alternations. List them.
4. *Payments.* Use `cell_lp.py` with the new list. All words with T = L/4 should then be free of payments. If a local payment scheme with total L/4 exists, the proof is a finite check as in file 11.
