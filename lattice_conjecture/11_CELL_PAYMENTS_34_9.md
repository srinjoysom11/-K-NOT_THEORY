# Payments by cell: Len(K) >= (34/9) alpha(K)

34/9 = 3.7777... Status: **written proof with a finite integer computation; checked only by its author.**
It improves 117/32 = 3.656. The curve, the heights and the turning are the same as in `10_CORRIDORS_AND_117_32.md`; only the bookkeeping of wrong crossings (Lemma 5 there) is replaced. Read Sections 1 to 4 of that file first.

**Theorem.** For every nontrivial knot K, 34 alpha(K) <= 9 Len(K).

## 1. Two losses in the old bookkeeping
1. A chain with several steps down cost at most 1/4 in total, but each step down was paid for.
2. A group a, b^m, a paid for its own chain. Two groups that overlap in a cell cannot both have a chain on the same side, because each cell has at most one strand next to it on each side. So a *cell* should pay, not a group.

## 2. Payments
Look along the vertical axis. A *cell* of a strand is a site where it has a piece of type H or T. Each cell makes one payment to the strand above it and one to the strand below it. The payment depends only on the two edges before and the two edges after the vertex (H) or the vertical edge (T).
The table gives the payment to **above**, in units of 1/120. It is the same for words that differ by a symmetry of the horizontal plane or by reversing the direction of travel. The payment to **below** is the payment to above of the word with u and d exchanged. All other cells pay 0.

| cell | pays | | cell | pays |
|---|---|---|---|---|
| ee.ee | 10 | | en.en | 9 |
| ee.ed, ee.eu, ee.en | 6 | | en.ed, en.eu, ee.ne | 9 |
| en.ne | 4 | | ee.u.nn | 9 |
| ee.nd, ee.nu, ee.nn | 2 | | | |

(The dot marks the cell. `ee.u.nn` is a T cell.) The values came from a linear program (`corridors/cell_lp.py`), but the proof does not use that.

## 3. Every chain is paid for
**Lemma 5'.** The payments that the two strands of a chain with positive cost make to each other in the cells of the chain add up to at least 30, that is 1/4.

*What the chains are.* By file 10, Section 4, a chain costs at most 1/4, and nothing unless the following holds, up to these symmetries: rotations and reflections of the plane, and the half-turn about a horizontal axis together with reversing the travel (this exchanges the lower strand s and the upper strand t). All of them preserve the payments.
There is an axis direction p. In the first cell s goes from p+ to p and t from p to p, where p+ is the direction a quarter turn (90 degrees) to the left of p.
Then the common directions in the cells are p.p, p.p+ or p+.p. After each p+ the next edge is p, because p+.p+ is not in the interval.
It can happen that s goes straight on along p with one step down, at a cell v, and t turns from p to p-, with one step down, at the next cell; there is one edge between them. After that p- takes the place of p, by the table of intervals in file 10.
(The quarter that was called theta there is p. If theta is a diagonal, the half-turn above exchanges the roles.)
In the last cell the last common edge is p; then t goes on along p and s turns to p+.
*Why the last cell is as stated.* s has the larger direction there, both directions lie in the interval, and the interval contains only the directions p.p and p.p+ (or p+.p).

*The check.* `corridors/check_cells.py`, Part A, lists all chains of this form with at most 6 cells and all beginnings of longer ones with 6 cells (a step down counts two cells). It takes for each strand the least payment over all possible edges before and after. The least sum is 30. Payments are not negative, so longer chains are paid for by their beginnings. QED

*No payment is used twice.* A cell has at most one piece with g < 2 above it and at most one below it (file 10, Section 4), and a cell with its neighbour above lies in one chain only.

So F_z is at most the sum of all payments for the axis z.

## 4. The computation
Let T be the turning excess of file 10 and F the sum of all payments over both sides and the three axes. Then 3 alpha <= L/2 + T + F.

**Lemma 6'.** 120 T + 120 F + 8 C <= 40 L for every polygon as in Section 1 of file 10.
`check_cells.py`, Part B, finds an integer potential on the 9246 words of 6 edges (38574 arcs, largest value 16). It takes one second and uses only integers.

**End of the proof.** 120 · 3 alpha <= 60 L + 120 T + 120 F, and 8 · 6 alpha <= 8 L + 8 C. The sum is 408 alpha <= 68 L + 40 L = 108 L. Divide by 12: 34 alpha <= 9 L. QED

## 5. Tests
`corridors/test_cells.py` compares the payments with the brute-force cost of random pairs of strands (the cost program does not know the theory of chains).

| pairs | with a conflict | largest cost - payment |
|---|---|---|
| 49628 random | 1253 | -1/60 |
| 70414 aimed at steps down | 595 | -1/30 |

## 6. The rule tester, and what it says about the way to 4
`cell_lp.py K r` takes the cutting rule, lists all chains with up to K cells, and finds the best payments that depend on r edges on each side of a cell. It needs a few seconds. `cell_dual.py` prints the words that block the value together.

- **34/9 is the limit of this cutting rule with this kind of payment.** r = 1 gives 58/17 = 3.41; r = 2 and r = 3 both give 34/9; K = 5 to 10 makes no difference. (floating point)
- **Chains with steps down do not matter any more.** Only two kinds of chains are tight: a straight strand against a, b, a and against a, b, b, a.
- `chain_payments.py`: repairing only the first loss gives 15/4, the ceiling of payments by groups.

What did not help:
| Idea | Result | Script |
|---|---|---|
| Mix in the halved polygons | weight 0 | `halving_mix.py` |
| Press heights by lambda in [1/2, 3/4] instead of 1/2. Conflicts then cost 3/4 - lambda | 3.778, 3.692, 3.600, 3.467, 3.360, 3.273 for lambda = .5, .55, .6, .65, .7, .75; a mix puts all weight on 1/2 | `lambda_mix.py` |
| lambda < 1/2 | not run. By hand: perpendicular strands start to conflict, at a cost of 4 mu for a straight strand against a gain of mu, for lambda = 1/2 - mu | |
| Flat corners a, a, b, b | see file 10, Section 8 | `flat_rule.py` |

**Moving the curve off the midpoints: tried, does not help.** The two tight chains cross at 45 degrees because the curve goes through midpoints of faces. The hope was that a shifted curve crosses more steeply and turns less.
`shift_gen.cpp` and `shift_lp.py` test this. An edge followed by a corner is shifted towards the corner, by t2 after a straight edge and by t1 after a single vertical edge. The program finds the conflicts from the geometry alone, for all pairs of strands that share at most n faces, so its values are optimistic (longer chains are left out).

| n | t1, t2 | value |
|---|---|---|
| 2 | 0, 0 | 3.7778 (the same as the theorem, found without the theory of chains) |
| 2 | 0.1, 0 | 3.00 |
| 1 | 0, 0 | 3.818 |
| 1 | 0.05 to 0.15, 0 | 3.818 |
| 1 | 0.25, 0 | 3.791 |
| 1 | 0, 0.04 | 3.286 |
| 1 | 0, 0.167 / 0.25 / 0.5 | 3.341 / 3.397 / 3.191 |
| 1 | 0, -0.04 | 3.273 |

Already a very small shift is bad. *Why:* at the midpoints, strands that lie over each other coincide, and we may choose their order freely for each c. After a shift the order is given, and many pairs are forced to cross at small angles. So the midpoint is a special point, and small changes of it cannot work.
A first version of this program gave 3.43 at 0, 0. It fixed the place of the crossing before c was known. The proof lets it depend on c, and this matters.

**Next.** Both tight chains need a long straight strand and a jog next to it. Ideas that keep the midpoints:
1. Use three strands. Can the packings that the dual solution asks for (`cell_dual.py`) exist? A strand that jogs over a straight strand in most of its cells needs many parallel straight strands at the same level. If this forces other words, the bound improves.
2. Let the choice of the curve depend on the place (for example on the parity of the site), because strands over the same site know the same place. The strands then still coincide.
