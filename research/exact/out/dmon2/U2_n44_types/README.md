# Knot types of the U2 words at n = 44

Input: the 193 041 words of the U2 run at n = 44 (`out/dmon2/U2_n44/` on branch `claude/dmon-experiments`,
256 parts, union sha 1274c97a70f9f504).

1. `identify6.py --chir` on four chunks. Every word is a closed self-avoiding polygon with 44 edges; the identified
   set equals the word set; 0 INCONSISTENT, 0 errors. Per word: `U2_n44.identify6.txt.gz`; tally: `U2_n44.tally.txt`.
2. The 1 470 words whose diagram does not simplify to at most 6 crossings were grouped by the crossing number of the
   simplified diagram, the Alexander polynomial and the Jones-type polynomial f(A) (`fpoly_groups.py`, output
   `U2_n44.unresolved_groups.txt`, one example word per group).

| diagram crossings | Alexander polynomial | f(A) groups (words) | type |
|---|---|---|---|
| 7 | 1 -1 1 -1 1 -1 1 | 168 + 134 (mirror pair) | 7_1 |
| 7 | 1 -5 9 -5 1 | 13 + 13 | 7_7 |
| 7 | 4 -7 4 | 6 + 5 | 7_4 |
| 7 | 2 -3 3 -3 2 | 4 + 3 | 7_3 |
| 8 | 1 -2 3 -2 1 | 3 + 3 | 8_20 |
| 8 | 1 -1 0 1 0 -1 1 | 609 + 509 | 8_19 |

How the type follows. A diagram with 7 crossings means crossing number at most 7. Among the knots with crossing number
at most 7, the Alexander polynomial determines the type: the only coincidence is between 3_1#3_1 and 3_1#-3_1,
whose polynomial does not occur here. That second step is taken from the standard knot tables, not computed here.
For the 8-crossing diagram with polynomial 1 -2 3 -2 1, the knots with at most 8 crossings and this polynomial are
8_20, 3_1#3_1 and 3_1#-3_1. f(A) excludes both composites. The square knot has a symmetric f, and the one here is not
symmetric. The granny knot has f equal to the square of the trefoil's f, which is a different polynomial. The
8-crossing groups with polynomial 1 -1 0 1 0 -1 1 have the two f polynomials of the 8_19 words at n = 42
(A^12 + A^20 - A^32 and its mirror).
