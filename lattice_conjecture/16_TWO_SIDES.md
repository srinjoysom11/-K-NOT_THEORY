# Two sides are enough: what is missing for slope 4

**Status: a conditional result (finite part checked in integers). Slope 4 is not proved.** The proven bound is 34/9 (in Lean).

## 1. The statement
A *straight joint* is a vertex where the polygon goes straight on: a, a. Seen along the two axes perpendicular to a, it has four *sides*: above and below in each view. A side is *used* if a chain of file 10 that costs something passes there, so that the joint may have to pay.

> **Conditional bound.** Take the curve with all corners cut (the one of the 34/9 proof, in Lean). If K has a shortest polygon in which at most **two** of the four sides are used at every straight joint, then 4 alpha(K) <= Len(K).

This is the payment program of file 11 (`corridors/two_sides_lp.py`) with one change: at a straight joint there is one inequality for each choice of S sides, in place of one inequality with all four.

| Sides that may be used | Payment sees 2 edges, chains up to 5 cells | sees 3 edges, up to 4 cells |
|---|---|---|
| 4 (no condition) | 3.774 (34/9 with longer chains) | 3.778 |
| 3 | 3.863 | 3.864 |
| **2** | **4.000** | **4.000** |
| 1 | 4.000 | not run |

- All chains are counted. Nothing is left out for a third strand, and no sharp corners are needed. So for this route files 13 and 13 Section 7 are not needed.
- Longer chains are cut off and must pay in full, which is on the safe side.
- With an *average* of k sides (`two_sides_average_lp.py`, only a hint, because the average is weaker than the exact condition; chains without a sharp corner) the slope is 3.984 for k = 2.1, 3.962 for 2.25, 3.931 for 2.5. So two is the exact threshold there.
- Exact integer certificate: Section 6, `two_sides_exact.py`.

## 2. Is the condition true?
Not for every shortest polygon that we can imagine, and not literally in the tests. `pinwheel/sides.py` counts at straight pieces a,a,a on how many sides a jog lies over the middle edge (this is a pattern in the packing, close to "used" but not the same):

| Packings | Straight pieces | 0 | 1 | 2 | 3 | 4 sides |
|---|---|---|---|---|---|---|
| the 204 pinwheel packings above or near the limit | 1236 | 0 | 0 | 0 | 0 | **1236** |
| 59 packings that no sequence of <= 4 square moves improves (`breed5.cpp`) | 399 | 228 | 63 | 93 | 2 | **13** |

So the least-cost normal form (file 15) removes nearly all of the bad pieces, but some full pinwheels stay. They stand in packings with X/L <= 0.232, so there must be room elsewhere.

**Three moves are not enough.** The same search with sequences of <= 3 moves finds X/L = 0.273 again and again; with <= 4 moves the largest of 59 runs is 0.232. The first move that opens a pinwheel is the swap (4 moves).

## 3. The lemma to prove
> **Two-Sides Lemma (open).** In a shortest polygon of least cost, a straight joint with three or four used sides has room near it: the joints within a fixed distance have enough unused budget to pay for the extra sides.

Plan:
1. Take a full pinwheel around a,a,a. Write down the swap for each of its four sides: which sites must be free.
2. If one swap is free, it must not lower the cost (least cost). Compute the change of cost from the surroundings.
3. If all are blocked, each block is a further vertex at a known place. List what can stand there, and count its budget.
4. Put the result into the program as a payment between strands (from the blocking strand to the straight piece), and make it exact.

## 3b. How much room is needed
`two_sides_room.py` fixes slope 4 and asks for the least extra budget per straight joint (floating point; the values are simple fractions):

| Payment sees | joint with 3 used sides | joint with 4 used sides |
|---|---|---|
| 2 edges, chains up to 5 cells | 1/24 | 1/12 |
| 3 edges, up to 4 cells | **1/36** | **1/18** |

So **every used side beyond two needs 1/36**. For comparison, the budget of one edge is 1/4. The full pinwheel over a,a,a has two such joints and needs 1/9 from outside.

**An average over all straight joints is not enough** (`two_sides_avg.py`). If each unused side below two gave back what a used side above two takes, slope 4 is not reached, for any exchange rate and for averages 1, 1.5, 2 and 2.2 (0.5 also failed with 2 edges). The program is infeasible: some straight joints have no budget left even with fewer than two used sides. So the room must be found at particular joints near the pinwheel.

## 3c. The all-cut curve on packings
The condition uses the all-cut curve, so its cost T + F must itself stay below L/4 in the normal form (least T + F). Tests without closed loops, no improving sequence of <= 4 square moves:

| Start | Runs | Largest (T + F)/L |
|---|---|---|
| known packings (`breed5c.cpp`) | 60 | 0.231 |
| random (`breed4c.cpp`) | 15 | **0.242** |
| known packings, only single moves excluded | see file | 0.286, above 1/4 |

The case 0.242 is `3 4 3 0 wwndessuusednddesseeuuwndeennwu`: 31 edges on 36 sites, cost 7.5, allowed 7.75. In cells two and four times as large, and with sequences of up to 6 moves (search cut off at 300,000 packings), nothing improves it.

## 3d. The swap
On pinwheel A of file 13 the improving sequence is: strand 1 bulges out over one edge (+2 edges), the bulge slides on by one edge, then strand 2 folds in over the two squares that became free (-2 edges). The cost falls from 12 to 10 (allowed 11).

## 4. Why it may fail
- The tests use small repeating packings. A bad packing with a large cell could have been missed: a first search (file 15) missed even the known ones.
- Linked closed loops reach the limit exactly (Hopf link). They satisfy or break the condition at places that look like a clasp of a knot.

## 5. One list of payments for all known packings
A proof by payments needs one list (a payment for each local shape) that (a) covers every chain that costs and (b) never charges a normal-form polygon more than 1/4 per edge. Test of (b) on known packings (`corridors/contest/payments.py`, floating point): 98 packings without closed loops that no sequence of <= 4 moves improves; 17 more were left out because they contain a word that no shortest polygon has. A side pays **only where a chain that costs passes**. The list must also obey the two-sides rows of Section 1.

| Payment sees | Largest charge per edge with the best list |
|---|---|
| 2 edges, chains up to 5 cells | **0.24359** |
| 3 edges, up to 4 cells | **0.24359** |

Allowed: 0.25. The value is 19/78, from a packing with L = 26 and X = 6: (L/2 + X)/(3L). The charge is never below (L/2 + X)/(3L), so for these packings no list can do better.

**A mistake on the way:** a first version charged a side whenever the neighbour strand shares an edge there. It settled at 0.2556, because of a bundle of straight strands that costs almost nothing.

## 6. The contest: 32 rounds, no packing above 1/4, but 1/4 is reached
Each round: the program finds the best list (payments see 3 edges, chains up to 4 cells, with the two-sides rows); then four searches of 55 seconds look for a normal-form packing (no closed loop, no improving sequence of <= 4 moves) that the list charges more. Log: `corridors/contest/contest_log.txt`.

- The search beat the current list once (round 14). The packing was added, the value rose from 0.24359 to **0.25000**, and in the 18 rounds after that nothing was charged more than 1/4.
- **There is no room in general.** Two packings have true cost exactly 1/4:
  - `3 3 3 0 eeuunneeuunneeuunn` : the strand e,e,u,u,n,n repeated, wound around copies of itself; L = 18, X = 4.5;
  - `4 4 4 0 eesswwuueesswwuu 1 eendwwdneendwwdn 19 nddnnddn` : L = 40, X = 10.
  They are not an effect of the small cell: in cells up to 8 times as large no sequence of up to 8 moves improves them (searches with 6 and 8 moves were cut off at a fixed number of packings).
- So Conjecture N (file 15), if true, is sharp also without closed loops, and the remark there that such strands have room is wrong. A proof must be exact on these two.
- They contain no straight piece of three edges, so they are not pinwheels. They satisfy the condition of Section 1, where the program gives exactly 4.

**What this is.** Evidence that one list of payments may work for all normal-form polygons. It is not a proof: the search sees small repeating packings only, and it is random.

**Next.**
1. **Done in integers:** `two_sides_exact.py 5 2 1` finds a list whose payments are multiples of 1/16 (payments see 2 edges, chains up to 5 cells). All 1513 chain rows hold and no cycle of the word graph is charged more than 1/4, both checked with integers (potentials). The same works for 3 edges and 4 cells. So the conditional bound of Section 1 no longer rests on floating point. Its text proof (that file 11 goes through with "used sides") still has to be written out, and nothing of it is in Lean.
2. The Two-Sides Lemma: a joint a,a with three or four used sides.

## 7. The pinwheel: every swap is blocked or lowers the cost
A side is *used* here if a chain that costs passes there (`contest/used_sides.cpp`, `used_sides.py`).

| Packings | Straight joints | used sides 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|---|
| normal form for <= 4 moves (111) | 1949 | 1587 | 119 | 166 | 15 | 62 |
| the 204 bad pinwheel packings | 4862 | 2390 | 0 | 0 | 0 | 2472 |

(This replaces the count of jogs in Section 2.)

For each joint with 3 or 4 used sides, `contest/open_pinwheel.cpp` lists all changes of equal length by <= 4 square moves within distance 2 that leave the joint with at most 2 used sides ("open it").

| Packings | Joints with > 2 used sides | no change opens it | best change of cost |
|---|---|---|---|
| normal form | 77 | **77** | - |
| bad packings | 2472 | 16 | -2 at 1466 joints, -1.5 at 990 |

So in these packings a change that opens the pinwheel, if there is one, lowers the cost. In a least-cost polygon every pinwheel is therefore closed.

**What a swap needs.** Let the straight piece be p0 p1 p2 p3 and look at the plane across it through p0 or p3. In all 8944 opening changes found, exactly three new sites are used, they lie in one such plane, and they form a path: from a site next to the end (p0 or p3) to the diagonal corner of that site, and one step further, straight on (cost -2, rarely -1.75) or bent (cost -1.5). (Cells of side 4 were used, so sites at distance 2 and -2 are the same there.)

> **Swap Lemma (to prove).** At a pinwheel, if the three sites of such a path are free, the swap can be done and lowers the cost by at least 3/2.
> **Consequence.** In a polygon of least cost every such path at a pinwheel has an occupied site.

This is local: the change of cost depends on a bounded neighbourhood, so it can be proved by a finite list. What remains after it:

> **Blocker Lemma (to prove).** If all paths at a pinwheel have an occupied site, the strands there have 1/9 (payments that see 3 edges) of unused budget for each pinwheel, not counted twice.

The second lemma is the real difficulty. The 77 closed pinwheels in `contest/survivors.txt` are the test cases.

## 8. The room is near: within distance 3
**Attack on closed pinwheels.** 80 runs, started from the packings with closed pinwheels, tried to push the charge above 1/4 (4 moves, fixed list of payments). 79 results contain a pinwheel. Largest charge 0.2444.

**How far must the excess go?** (`contest/reach.py`) Take one list of payments that obeys the two-sides rows at slope 4 and balances on all 135 known normal-form packings. Give every edge its charge plus the change of potential, minus 1/4. Only edges at joints with more than two used sides can be positive. Ask for the least distance R (sum of the coordinate differences) such that all excess can be moved to edges with room at distance <= R, none used twice (a flow problem, one for each packing).

| Least R that suffices | Packings |
|---|---|
| no excess at all | 78 |
| 1 | 15 |
| 2 | 33 |
| 3 | 9 |
| more than 3 | **0** |

The numbers are the same for payments that see 2 edges and 3 edges. Floating point. The cells are small (many have side 4, where distances are at most 6), so R = 3 is not proved to be enough elsewhere.

So the Blocker Lemma of Section 7 can be stated locally:

> **Blocker Lemma, local form (to prove).** Around a closed pinwheel the excess can be paid by edges at distance <= 3, and one rule for this works for all pinwheels at once.

**Way to a proof.** (1) Choose the rule: which edges pay, as a function of the neighbourhood, by a linear program on the known packings. (2) Look for a neighbourhood that breaks it with a SAT solver (strands in a box around one pinwheel, all paths of Section 7 blocked, no forbidden word), add it, repeat. (3) If the solver finds none, the lemma is proved by a finite computation. Step 2 is a search over all neighbourhoods, not over repeating packings, so its answer "none" is a proof.

## 9. A uniform rule: first attempt, not good enough
Section 8 moves the excess separately in each packing. A proof needs one rule. `contest/rule.py` looks for it by a linear program, together with the list of payments: an edge near a joint with more than two used sides pays an amount that depends only on its type. Edge by edge on 135 packings (7014 edges):

| The payer is described by | types | worst edge above 1/4 |
|---|---|---|
| distance <= 3, 7 letters | 495 | 0.0045 |
| distance, 5 letters, number of sides on which it pays itself | 198 | 0.0022 to 0.0027 |
| also the position relative to the piece, 3 letters | 150 | 0.0032 |
| also the position relative to the piece, 5 letters | 467 | **0** (payments see 3 edges), 0.0015 (2 edges) |

**The last rule has only learned the examples by heart.** Fitted on two thirds of the packings and tried on the pinwheel packings left out, it was broken by 40 of 57 (three splits; worst edge 0.08 above 1/4). A first version of this test was wrong (the packings left out were still enforced) and looked good; its numbers are not used.

So no rule is known. Section 8 shows that the room is near in each packing, not that one simple rule finds it. Needed: many more packings with closed pinwheels, and a rule with few types, best one that is understood geometrically (who blocks the paths of Section 7).

### More packings: this kind of rule is a dead end
A further search gave 128 different packings, 123 with closed pinwheels (largest charge 0.24856). Now 210 packings are usable.

- **Section 8 still holds:** one list of payments balances on all of them (0.25, reached by the strand e,e,u,u,n,n), and the excess can always be moved within distance 3 (128 packings with excess: 34 at distance 1, 67 at 2, 27 at 3, none further; payments see 3 edges).
- **The rules of this section get worse.** Fitted on about two thirds of the packings:

| The payer is described by | types | payments see | worst edge above 1/4, packings used | pinwheel packings left out and broken |
|---|---|---|---|---|
| 3 letters, position, own payments | 168 | 2 edges | 0.0058 | 76 of 76 (two splits) |
| 5 letters, position, own payments | 629 | 2 edges | 0.0029 | 76 of 76 (two splits) |
| 5 letters, position, own payments | 629 | 3 edges | 0.0022 | 35 of 35 |
| 7 letters, position, own payments | 1639 | 3 edges | 0 | 21 of 35 |

A likely reason: the amount is fixed by the type of the payer, but a payer can have several pinwheels near it, and a pinwheel can have many or few payers. The flows of Section 8 share this out differently in each packing.

**Other forms, not tried.** (a) The pinwheel asks first those who can pay most (amount depends on what is there). (b) A statement about a whole cluster of pinwheels in place of single joints. (c) Pay from the strands that block the paths of Section 7 only.

## 10. Adaptive sharing passes the tests, but they are weak and the check is too large
**Rule.** Every edge with room shares it equally among the joints with excess within distance R; what is not needed goes back and is shared again. Nothing is fitted except the list of payments (`contest/adaptive.py K r h`, files `fit*`, `tst*`: h = 0, 1, 2 is the third left out).

**Test on packings left out** (payments see 2 edges, chains <= 5 cells; three splits, together all 210 packings, 128 of them with excess; floating point):

| | result |
|---|---|
| the list of payments keeps the mean charge <= 1/4 on packings left out | 210 of 210 |
| R = 3, up to 10 rounds | 125 of 128 paid in full |
| R = 4, one round | 123 of 128 |
| **R = 4, up to 10 rounds** | **128 of 128** |

(With one list fitted on all packings, 3 rounds were enough at R = 4.) So the list of payments has not merely learned the examples.

**Why this proves little about pinwheels.** Every one of the 128 packings has a side of length <= 4. In a cell of 4 x 4 x 4, distance 4 reaches 57 of 64 sites, so "paid within distance 4" says hardly more than "the mean is at most 1/4". A knot could have a crowd of pinwheels in one place with a different surrounding. No packing of that kind has been tested. The same holds for Section 8.

**Why the plan of Section 8 does not work as it stands.** A finite check must contain all that decides who pays. One round at R = 4 depends on all sites within distance 8 of the pinwheel (833 sites) and more for the charges themselves; one round is not enough in the tests, and each further round adds to the radius. A complete search over all strands in such a box is far beyond the solver sizes used here. So the Blocker Lemma needs one of these:
1. a rule that sees much less (one round, R <= 2), perhaps after a better cost or a better curve;
2. a normal form that excludes more closed pinwheels (moves longer than 4, or choosing among polygons of equal cost);
3. an argument by hand for a cluster of pinwheels.

The status of slope 4 is unchanged: conditional on the Swap Lemma and the Blocker Lemma, both open.

## 11. Proof of the conditional bound
**Theorem (conditional).** Let K be a nontrivial knot with a shortest polygon P of L edges in which every straight joint has at most two used sides. Then 4 alpha(K) <= L.

*Proof.* We use Sections 1 to 4 of file 10 and Section 3 of file 11 for the all-cut curve of P.
1. **Rule.** For each axis z, alpha(K) <= E_z/2 + T_z + F_z (file 10, Section 4), where F_z is at most the sum of the costs of the chains. Summed over the axes: 3 alpha <= L/2 + T + F.
2. **Chains.** A chain costs at most 1/4, and only chains of the form listed in file 11, Section 3, cost anything (the list has steps down and steps up). A *side* of a cell is the place above it or below it in one view. A side is *used* if a chain that costs passes there. By file 11, no side of a cell belongs to two chains.
3. **Payments.** The certificate (`corridors/two_sides_5_2.npz`, all values multiples of 1/16) gives each side of each cell a payment f >= 0 that depends only on the edges next to the cell. For each chain that costs, the payments of the lower strand to above and of the upper strand to below, over the cells of the chain, sum to at least 1/4. (1513 integer inequalities. Chains with more than 5 cells are covered by their beginnings, because payments are not negative.) So F is at most the sum of the payments over the *used* sides.
4. **Edges.** A straight joint pays on at most two sides, by hypothesis, so at most the largest sum of two of its four payments. Every other cell is counted with all its sides. Let p(e) be the amount paid at the edge e in this way, and T(e) its share of T. The certificate also gives an integer potential on the words of 6 edges, and for each edge, with h, h' the potentials of the words before and after it,
   (1/2 + T(e))/3 + p(e)/3 - 1/4 <= h' - h.
   The words that the shortening lemmas of file 10 exclude are left out; this is allowed because P is shortest and K is not trivial.
5. **Sum.** Around P the potentials cancel, so (L/2 + T + F)/3 <= L/4. With step 1, alpha <= L/4. QED

The integer inequalities of steps 3 and 4 were run again on 26 December 2026 (`two_sides_exact.py 5 2 1`: 0 of 1513 violated, potentials exist). Checked only by its author, not in Lean. The hypothesis is **not** known for any class of knots, and Section 7 shows packings in normal form where it fails.

## 12. Longer moves remove most pinwheels, not all
Section 7 used sequences of <= 4 square moves. `contest/longer_moves.cpp` allows <= 10 moves (at most 250,000 packings for one step, never more than 2 edges longer), and also passes to a packing of equal length and cost with fewer joints of more than two used sides. All 130 packings with such joints:

| Result | Packings |
|---|---|
| all such joints gone | 48 |
| fewer such joints | 23 |
| same number of such joints, but cheaper or shorter | 14 |
| no change at all (search complete, not cut off) | **45** |

So 85 of 130 are not of least cost or can be exchanged for a better one.

In these tests a move is made in all copies of the cell at once. For the 45 the cell was doubled in each direction and moves were allowed only within distance 2 of one such joint, <= 12 moves, up to 4 edges longer (`longer_moves_local.cpp`): **3 of 45 open, 42 stay** (for 14 of them some searches were cut off at 60,000 packings). Moves that need more room than distance 2 were not tried.

**What the 42 look like.** 33 of them contain one of two groups of strands (up to symmetry):
- **helices** (27): two strands `endwdsesdwdn`, each going down 4 per turn of 12 edges;
- **zigzags** (6): three or four strands of the type `ennwnn`, in different planes.

The other 9 are mostly nearly full cells with a side of 3. **Caution:** the searches started from a small number of packings (`seeds.txt`, `survivors.txt`), so these groups may be common only because the starts had them.

The largest charge among the 42 is 0.2457, so they are not counterexamples to X <= L/4; the difficulty is only to show where the room is. This suggests treating these two groups by hand, and asking from random starts which other groups occur.

## 13. Random starts: the two groups are not the only ones
To see if the helices and zigzags of Section 12 are common only because of the starts, `contest/random_starts.cpp` begins with random straight strands and looks for many joints with more than two used sides (packings that no sequence of <= 4 moves improves; 100 runs of 70 seconds, sides 3 to 5, most of them 4).

| | |
|---|---|
| no such joint found | 40 runs |
| 1 to 6 such joints | 60 runs, largest charge T + F per edge 0.2121 |

The 60 packings with <= 10 moves (as in Section 12): 40 lose all such joints, 7 some, 5 become cheaper or shorter with the same number, **8 stay**. With local moves in the doubled cell (distance 2, <= 12 moves, up to 4 longer) 1 of the 8 opens. Of the other 7, the search was cut off for 4 and complete for 3: the packings `4 3 4` (charge 0.189), `4 4 4` (0.173) and `4 3 3` (0.212) in `contest/random_stuck_8.txt`.

**None of the 8 contains two helices or three zigzags.** So the bred packings gave a one-sided picture, and a proof that treats only these two groups cannot be complete. How many kinds there are is not known; three new ones in 100 runs do not suggest a short list.

**In favour:** without breeding, joints with more than two used sides are few and their packings are cheap (at most 0.2121, limit 0.25).

**Consequence for the plan.** Going through the closed pinwheels one kind after the other is not a promising proof. What is needed is one argument for all: why must a packing with a closed pinwheel be cheap elsewhere? No such argument is known. The status of slope 4 is unchanged.

## 14. Sharp corners do not help at pinwheels
Can the curve with sharp and cut corners (file 13) replace the Blocker Lemma? `contest/compare_curves.cpp` computes the cost per edge for both curves (limit 1/4):

| Packings | Number | mixed curve cheaper | largest, all cut | largest, mixed |
|---|---|---|---|---|
| bad pinwheel packings (`violators_204.txt`) | 204 | **0** | 0.2727 | **0.2727** |
| stuck, bred (Section 12) | 45 | 6 | 0.2457 | 0.2457 |
| stuck, random starts (Section 13) | 8 | 1 | 0.2121 | 0.2121 |
| all bred packings with such joints | 130 | 52 | 0.2457 | 0.2457 |

So at pinwheels the rule of file 13 cuts nothing off the cost. **The inequality of file 13 is false for general packings** (0.2727); it too needs the normal form, and then it meets the same obstacle: a reason why a stuck pinwheel has room near it. The two routes to 4 do not avoid each other's difficulty. In the packings listed, most of the cost is turning (for example T = 8, F = 4 at 0.2727), so better crossings alone cannot repair it: with F = 0 the cost there would be 0.18, but any new curve must lower T + F together.
