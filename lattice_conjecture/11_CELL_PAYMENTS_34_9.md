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
A step of the levels takes two neighbouring cells v, v' with one edge between them (file 10, Section 4). There are two kinds, and a chain can contain both:
- *Down:* s goes straight on along p with one step down at v, and t turns from p to p- with one step down at v'. After that p- takes the place of p.
- *Up:* t turns from p to p+ with one step up at v, and s goes straight on along p+ with one step up at v'. After that p+ takes the place of p.

*Why.* Let theta be the direction p.p, and [a, a+1/2) the interval in a cell with two pieces H, so theta lies in [a, a+1/4), because theta and theta + 1/4 are both in the interval at the first cell. The intervals are

| | v | v' | after |
|---|---|---|---|
| down | [a, a+1/4) | [a-1/4, a) | [a-1/2, a) |
| up | [a+1/4, a+1/2) | [a+1/2, a+3/4) | [a+1/2, a+1) |

Each interval at v, v' contains one multiple of 1/4: theta, theta - 1/4 (down) and theta + 1/4, theta + 1/2 (up). After the step the new interval contains theta - 1/2 and theta - 1/4, or theta + 1/2 and theta + 3/4, so theta - 1/2 or theta + 1/2 takes the place of theta.
(If theta is a diagonal, the half-turn above exchanges the roles of s and t.) The first cell alone shows that a chain costs at most 1/4.

In the last cell the last common edge is p; then t goes on along p and s turns to p+.
*Why the last cell is as stated.* s has the larger direction there, both directions lie in the interval, and the interval contains only the directions p.p and p.p+ (or p+.p).

*The check.* `corridors/check_cells.py`, Part A, lists all chains of this form with at most 6 cells and all beginnings of longer ones with 6 cells (a step down counts two cells). It takes for each strand the least payment over all possible edges before and after. The least sum is 30, also with 7, 8 and 9 cells. Payments are not negative, so longer chains are paid for by their beginnings. QED

*Correction (25 December 2026).* The first version of this file and of `check_cells.py` listed only steps down. Reading a chain backwards turns steps up into steps down, but a chain can have both; the smallest has 7 cells: s = `nedesseuen`, t = `eeedssueee`. The agent that formalizes the proof in Lean found this. With the steps up the least sum is still 30, so the table and the bound did not change.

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

`corridors/brute_chains.py` goes through all pairs of strands up to 10 cells with all steps up and down, without using the list of chains. The least payment is 30.

## 6. The rule tester, and what it says about the way to 4
`cell_lp.py K r` takes the cutting rule, lists all chains with up to K cells, and finds the best payments that depend on r edges on each side of a cell. It needs a few seconds. `cell_dual.py` prints the words that block the value together.

- **34/9 is the limit of this cutting rule with this kind of payment.** r = 1 gives 3.418, r = 2 gives 34/9, also for K = 9, with steps up and down. r = 3 gave 34/9 when only steps down were listed; more chains cannot raise it, and the table for r = 2 pays for all of them. (floating point)
- **Chains with steps down do not matter any more.** Only two kinds of chains are tight: a straight strand against a, b, a and against a, b, b, a.
- `chain_payments.py`: repairing only the first loss gives 15/4, the ceiling of payments by groups. (It lists only steps down, so 15/4 is not established by it. The theorem above makes it unnecessary.)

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

*Only the corners that are long on both sides* (shift t2 only at a, a, b, b): for n = 1 the values are 3.429 for t2 = 0.02, 0.125, 0.25, 0.375 and 3.185 for t2 = 0.5, against 3.818 without a shift. To repeat it, change `side` in `shift_gen.cpp` and `ofs` in `shift_lp.py` so that t2 needs two equal edges after the corner.

## 7. How far can this cutting rule go? (a target for slope 4, withdrawn)
Let F' be the mean number of wrong crossings that really occur, instead of the payments F. T is the turning excess, C the number of corners. File 10, Section 4, proves 3 alpha <= L/2 + T + F' (the *rule*). Theorem 1 is 6 alpha <= L + C.

**Correction.** An earlier version of this section proposed the target T + F' + C/6 <= L/3 (which would give 4 alpha <= L from 3/4 of the rule and 1/4 of Theorem 1), and said that two examples force the share 1/4. Both are withdrawn:
- The target fails for infinite strands, already with T and C alone (below).
- The staircase e,e,n,n,u,u,s,s gives exactly 1/4 in the rule and in Theorem 1, so it is neutral for every share. It forces nothing.

**Packing A** (`corridors/packing_3_11.py`): straight strands along x at (y, z) with y, z even; staircases e,e,n,n in the planes z odd and e,e,u,u in the planes y odd. Per 11 edges T = 2, F' = 1, C = 4. The rule alone gives only 3.882 there, so slope 4 needs a share of at least 1/4 of Theorem 1.

**Strands B** (`corridors/strand_mix_limit.py`, found by `corridors/dense_search.cpp`): periodic strands with many corners. Example, period 28: `eunednwwddwwndenuesuwwsswwus`, T = 7, C = 22, so T + C/6 - L/3 = 4/3 > 0. It does not meet itself and has no subword that our lemmas shorten (windows up to 11 edges). The rule gives exactly 1/4 there, but Theorem 1 gives 0.298, so no share of Theorem 1 is possible.

**Consequence.** A long curve with about 61% of A and 39% of B gives at most slope 3.927, whatever the shares. So the rule and Theorem 1, used with bounded pieces and our present shortening lemmas, cannot prove more than 3.927. With all words of length 7 allowed (linear program) the limit is about 3.91.
What this does not say: we do not know if a shortest polygon of a knot can contain long parts like A or B. The conjecture itself is not touched. T, C are exact and agree in three programs; F' for A was computed in two programs.

**On real knots** (`corridors/target_four.py`) the inequality T + F' + C/6 <= L/3 has no violation on the 249 table polygons, nor on the 270 of the 1295 stored polygons that have no a,b,-a and no box word. So it may hold for shortest polygons, but a proof must use more about them than we know.

**What is needed for 4** (continued in `12_THREE_ROUTES_TO_FOUR.md`): a cutting rule that gains on A (staircases around a straight strand), or new shortening lemmas that forbid B, or a bound that replaces Theorem 1 where there are many corners.

**Next.** Both tight chains need a long straight strand and a jog next to it. Ideas that keep the midpoints:
1. Use three strands. Can the packings that the dual solution asks for (`cell_dual.py`) exist? A strand that jogs over a straight strand in most of its cells needs many parallel straight strands at the same level. If this forces other words, the bound improves.
2. Let the choice of the curve depend on the place (for example on the parity of the site), because strands over the same site know the same place. The strands then still coincide.
