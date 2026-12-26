# Three routes from 34/9 to 4

Status of this file: searches by computer and plans. **Nothing here is a proof of a bound better than 34/9.**
Notation as in file 11, Section 7: T turning excess, F' real wrong crossings, C corners, L length. For a periodic packing these are counted per period.
- Rule: 3 alpha <= L/2 + T + F'. Per edge it gives r = (1/2 + (T+F')/L)/3.
- Theorem 1: 6 alpha <= L + C. Per edge it gives q = (1 + C/L)/6.
Slope 4 needs 1/4. File 11 shows two obstacles: packing A (r = 0.258, q = 0.227) and strands B with many corners (r <= 1/4, q about 0.29 to 0.30). One fixed mix of r and q cannot serve both.

All searches: simulated annealing on tori with sides 3 to 6, strands that wind around the torus, no a,b,-a, no box word, no path to a neighbouring vertex inside a thin box. T, F', C are computed by `eval`, which gives the known values on packing A. A search without a hit is evidence, not proof.

## Route 2: new shortening lemmas
**Flip lemma (proved in Lean from the isotopy extension theorem: `flip_shortens`, `lean/lattice`).** Let two consecutive edges a, b of the polygon form a corner, and let the opposite vertex of their unit square be free. Replace a, b by b, a. This is an isotopy with the same length. If the new polygon has a word a,b,-a or a box word, it can be shortened. So a shortest polygon has no such corner.

| Search for T + F' + C/6 > L/3 | Result |
|---|---|
| known words only (`dense_search.cpp`, then square moves) | violations in 30 of 45 runs. Every one shrinks strongly under square moves that keep the isotopy type, e.g. 144 to 42 edges |
| with the flip lemma (`dense_flip.cpp`) | 1 violation in 42 runs, and it shrinks from 28 to 20 |
| small tori, and no shortening by square moves (`dense_flip_strict.cpp`) | 3 violations in 34 runs; one shrinks later (37 to 31), **two are jammed** |

The two jammed packings:
- J25, torus 3x3x3, 25 of 27 sites: `uwwdswuuwsddssuwsddswu` from vertex 0 and `uuu` from vertex 3. T = 5, F' = 1, C = 16.
- J34, torus 4x3x3, 34 of 36 sites: `nnuneddndenuesseu` from 0 and `wndnnwdsddswuuwsd` from 4. T = 7, F' = 0, C = 28.

(Vertex number = (x*Ny + y)*Nz + z.) No edge can be removed by square moves in blocks of 8 and 27 copies (`unjam.cpp`, up to 60 million steps). But if one strand is taken out of a block of 27 copies, the rest collapses: 867 to about 375 edges for J34 and 666 to 450 for J25 (`unjam_defect.cpp`).
So the flip lemma does not save the fixed mix. With J25 and J34 the fixed mix is limited to 3.971 and 3.988, instead of 3.927.
Idea, not tested: a finite polygon has a boundary, so a large jammed part could be loosened from outside. This would give 4 alpha <= L + (error of the size of the boundary), not a constant c. **Correction (26 December 2026):** such errors are harmless if they are small against L: by the lemma in file 17, Section 5, they still give Len >= 4 alpha - 8.

## Route 3: the better bound in each region
A and B are bad for different bounds. Suppose one curve could use the rule in one part of the polygon and Theorem 1 in another part, at no extra cost. Then the obstacle would have to be one region with r > 1/4 and q > 1/4.

| Search for min(r, q) > 1/4 | Result |
|---|---|
| any strands (`dense_region.cpp`) | largest excess 0.0036 per edge, i.e. slope 3.94 without any use of shortest polygons |
| the three violations, square moves | shrink: 23 to 15, 264 to 200, 280 to 152 |
| with the flip lemma and square moves (`dense_region_flip.cpp`) | **no violation in 32 runs**; the value 1/4 is reached exactly in 6 of them |

The jammed packings J25 and J34 are harmless here, since r < 1/4.

**Two things are needed for a proof. Both are open.**
1. *Hybrid curve.* Build one curve that follows the rule on some parts and the construction of Theorem 1 on others, with alpha <= sum over the parts of the bound chosen there. Both constructions give heights over the same polygon, but they place the corners differently. The danger is wrong crossings between a strand of one kind and a neighbour of the other kind, and the cost of changing the kind along a strand.
2. *Local inequality.* Show that in a polygon without flip shortenings the kinds can be chosen so that the total is at most L/4.
The search tests min(r, q) for a whole packing. A real polygon also needs parts of different kinds side by side; the search does not test the cost of that.

## Route 1: a better cutting rule on packing A
Argument by hand, for one axis, not a full proof: see A along z. The straight strands lie at even levels, all with direction 0. Between two of them, one above the other, there is a staircase in the plane between, whose piece at the site has direction 0 too. If nothing crosses wrongly, its height must differ from both by a positive integer, so the two straight strands are at least 2 apart. The rule raises heights by 1/2 per level, so they are 1 apart. To make it 2 one has to stretch the staircases that climb; this costs 1 per 11 edges for this axis, and the wrong crossings cost only 1/2. So within the rule, with any choice of integer heights, we see no gain on A. A gain must come from another way to draw the curve; the construction of Theorem 1 is one. This leads back to Route 3.

## Order of work
1. Done: the flip lemma is proved in Lean.
2. Try the hybrid curve on packing A next to a strand of type B: compute the real cost of the change.
3. If the change is cheap, find the local inequality by a linear program as in `cell_lp.py`, with two kinds of cells.
