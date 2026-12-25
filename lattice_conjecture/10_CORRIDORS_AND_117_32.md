# Corridors, and Len(K) >= (117/32) alpha(K)

117/32 = 3.65625. Status: **written proof with a finite integer computation; not reviewed by a second person.** It replaces the withdrawn 18/5 and closes its gap (half-edges next to vertical runs).
It uses the Empty-Box Lemma of `09_NEON_FINDINGS_AND_LEADS.md` for the word a,b,c,-a,-b, and the first theorem 6 alpha <= L + C.

**Theorem.** For every nontrivial knot K, 117 alpha(K) <= 32 Len(K).

Lemma names such as `lem:general` refer to `../arc_index/arc_index_bound.tex`. Directions and turns are measured in half-turns.

## 1. The polygon
Let P be a shortest polygon of type K, L = Len(K). P contains no a,b,-a (`lem:uturn`) and no a,b,c,-a,-b with a,b,c along three different axes.
*Proof of the second fact.* The five edges lie on the boundary of a unit cube and their ends are joined by a sixth edge e of the cube. Together they form a hexagon H on the boundary. The cone over H from the centre of the cube is a disc.
The open cube contains no point of the lattice graph, so the disc meets P only in P ∩ H. If e were in P, P would be H, which is unknotted. So the disc meets P in the five edges only, and they can be replaced by e. This is shorter, a contradiction.

## 2. The smoothed curve
Fix the vertical axis z. Every site v of the lattice has a closed unit cube around it. The union of the cubes of the sites above each other on one vertical run is a *column*.
P enters and leaves each cube through the midpoints of faces. For a horizontal edge e let p(e) be its midpoint; it lies on the common face of two cubes. Replace P by a curve Q made of *pieces*:
- **H**: two consecutive horizontal edges e, e' at level k: the segment from p(e) to p(e') at level k. Its direction is an axis (*straight*) or a diagonal (*bent*).
- **T**: e, one vertical edge between levels k and k+1, e': the segment from p(e) to p(e') in projection, at level k + 1/2.
- **V**: e, a vertical run of length l >= 2, e' with e' not opposite to e: the same segment at the middle level of the run.
- **Reversal**: e' = -e. Then l >= 2, and p(e), p(e') have the same projection. No piece, only a vertical segment there.

Pieces that follow each other are joined by vertical segments over the points p(e).

**Lemma 1.** Q has type K.
*Proof.* Inside one cube, or one column, P and Q are arcs with the same ends on the boundary. (Push the vertical segments at p(e) slightly into the column they belong to.) Both arcs have monotone height, so linear interpolation at equal height moves one to the other inside this convex box. Different boxes have disjoint interiors. An edge between two vertical runs of opposite sense may be met at a level between k and k+1 instead of k; the two columns share the face at these levels, so this is the same argument. QED

**Lemma 2 (levels).** If two pieces of Q lie over the same site, their levels differ by at least 1. The difference g is 1 only for H, H; it is 3/2 for T, H; in all other cases, and whenever a V is involved, g >= 2.
*Proof.* A run occupies its site at all its levels, and a site has one strand. A piece over a run from k to k+l has level k + l/2, and other strands have levels <= k-1 or >= k+l+1 there. QED

**This is what closes the old gap.** The segments next to a vertical run belong to T and V pieces. Nothing else passes through the column, so they may lie at levels in between.

## 3. Heights and turning
Give a piece of level m and direction phi in xi_R the unique height congruent to phi mod 1 in [c + m/2, c + m/2 + 1), and in xi_L the unique height congruent to -phi in the same window. Average over c in [0,1).

**Lemma 3.** At a joint with level difference D and turn t the mean cost (|D_R - t| + |D_L + t|)/2 is max(|D|/2, |t|).
*Proof.* D_R - t is a difference of two integers of the form ceil(c + x) - ceil(c + y) with x - y = D/2 - t. It takes only the two integers next to D/2 - t and has this mean, so the mean of its absolute value is |D/2 - t|. The same holds for D_L + t with D/2 + t. Half the sum is max(|D|/2, |t|). QED

Two pieces that meet at a side turn by at most 1/2. If one or several reversals lie between two pieces, all their vertical segments stand over one point, and we treat them as one joint. (Several in a row have the same sense, because a vertical edge, a horizontal edge and the opposite vertical edge do not occur.) There t is the turn seen from above, |t| <= 1, and |D| >= 2, so the cost is |D|/2.
Give every vertical edge the amount 1/2: a T gives 1/4 to each of its two joints, a V gives l/4 to each, a reversal l/2 to its joint. Joints with a V or a reversal cost no more than they receive (l >= 2). What the other joints cost beyond this is the *turning excess*:

| joint | received | excess |
|---|---|---|
| H, H | 0 | abs(t) |
| H, T | 1/4 | max(0, abs(t) - 1/4) |
| T, T (always both up or both down) | 1/2 | max(0, abs(t) - 1/2) |

Let T_z be the sum of the excesses. The mean cost of all joints is at most E_z/2 + T_z, where E_z is the number of vertical edges.

## 4. Wrong orders
In the projection of Q many pieces overlap. Move the points p(e) sideways by small amounts along the face. At one projected side the edges have different levels. Only edges with levels k, k+1 belong to pieces with g < 2, together with levels k, k+2 when level k+1 is empty at this side (then a T is involved). So the relative position of any two such neighbours in the stack can be chosen freely, independently for each side. The two edges of a reversal must keep the same position; this is allowed, because between their levels the side is empty.

These choices may depend on c and on the structure. `lem:general` uses f_R = w + ½ sum |D_R - t| and f_L = w - ½ sum |D_L + t| with the same writhe w and the same turns t. Let two choices have writhes w, w' and turns t, t'.
- A small shift changes the turns by small amounts, except that a turn close to 1 at a reversal can jump to a turn close to -1. If there is no jump, the two diagrams are joined by a regular homotopy with only second and third Reidemeister moves, because Q stays embedded. So w = w'.
- At a jump at a reversal that goes up, w - t/2 stays the same: move the directions of the two pieces past each other and let the heights follow continuously. This is an isotopy of Legendrian curves (the two pieces have a level difference of at least 2, so their order is right), and its framing number w + ½(D_R - t) + ... does not change, nor does D_R. So the jump of w is the jump of t/2. Because D_R - t >= 0 and D_L + t >= 0 for both values of t (|D|/2 >= 1 >= |t|), the difference f_R - f_L is the same as if both structures used the same t. If the reversal goes down, change the signs.

So the formula for f_R - f_L holds with one common t, up to errors that vanish with the shift.

If two pieces cross and their heights are in the wrong order, lift the upper one by 1 on a short segment at the crossing. By `lem:general` this costs 1 (in that structure, already halved). So

    alpha(K) <= E_z/2 + T_z + F_z,   F_z = mean number of wrong crossings, both structures together.

**Lemma 4.** Let pieces of levels m < m' = m + g cross, the lower with direction phi_s, the upper with phi_t.
(a) If g >= 2 the order is never wrong.
(b) In xi_R it is wrong exactly if phi_s, phi_t have representatives with phi_t < phi_s in I = [c + m'/2, c + m/2 + 1), an interval of length 1 - g/2. In xi_L the same with -phi_s, -phi_t.
(c) If the angle between them is at least 1 - g/2 it is not wrong. In particular a crossing of T with H at an angle of 1/4 or 1/2 is never wrong, and a crossing of H with H at a right angle is never wrong.
*Proof.* Compare the windows. Both heights lie in the common part of the windows exactly if they lie in I. QED

*Pieces without a common side* cross only if both are straight, at a right angle. By (c) this is not wrong.

*Reversals.* If t reverses over a site v, it has no piece there. Another strand s that comes through the same side has a piece in v, but t is only a point there. So the order of s and t at this side is free, and a chain that ends in this way needs no crossing. The two edges of t at this side have the same position; both conditions on s (below) and on another strand (above) can be met. The two parts of t that leave the reversal together have a level difference of at least 2 at first, so their crossing, if they need one, is put there.

*No closed chains.* A chain that never ends would pair every piece i of P with a piece f(i) over it, along the whole polygon. If f(i) = i + n (mod the number of edges), the level of edge i + n is above that of edge i for every i, but both have the same sum over i, a contradiction. If f(i) = n - i, then f(f(i)) = i, so i would lie both below and above f(i), a contradiction.

*Pieces with common sides.* Let s (lower) and t (upper) run together. Cut their common way at every site where g >= 2. A maximal part is a *chain*. If the strands have to change sides along a chain, one crossing is enough, and it can be put into any cell of the chain, including the two end cells.
- If the chain ends at a cell with g >= 2, or if the strands separate in a cell that has a T, put the crossing there. It is not wrong.
- So assume that at both ends the strands separate in a cell with H, H, g = 1.

The crossing always has the same sense, so in every cell the same strand u has the larger direction (by a very small amount where they run together). By Lemma 4(b) all these crossings can be wrong only in one of the two structures. By reflection assume that it is xi_R; then u = s.
The chain has a wrong crossing only if the directions in *every* cell lie in the interval I of that cell. All directions are multiples of 1/4.

**Lemma 5.** A chain has mean cost at most 1/4. If it is positive, the payments defined below, which s makes to its upper side and t to its lower side on this chain, sum to at least 1/4.

Payments in units 1/116 (so 1/4 = 29), for each side (above, below) separately:

| who | pays |
|---|---|
| straight H in a horizontal run of at least 3 edges in one direction | 9 |
| a, b^m, a at one level, a orthogonal to b | 11 if m = 1, 2 if m = 2 |
| straight T, for an end where the next piece is H and bent (*) | 5 |
| bent T, for an end where the next piece is H and straight (*) | 6 if the piece after that is H and straight too, otherwise 24 |

(*) Only if the turns of the strand near this T go in one direction, as in the proof. The end that pays decides the side: lower end = payment to above, upper end = payment to below. In the straight case the piece at the other end must be H; in the bent case too.

*Proof, no T in the chain.* All cells have the same I, of length 1/2. It contains exactly two multiples of 1/4, theta (an axis) and a neighbour, theta' (a diagonal). So the mean cost is at most 1/4: at an end cell the directions differ by 1/4, and both must lie in I. At an end cell the directions differ, so one strand is straight and one is bent, and u has the larger one.
So the same strand is straight at both ends, and the other is bent at both ends. All straight pieces have the direction theta, so the common edges are b^{j1}, a, b^{j2}, a, ..., b^{jk}, where b has direction theta and each a is a single edge perpendicular to b.
- k = 1, m = j1: the strand that is bent at the ends has a, b^m, a. The other is straight over m + 1 sites in a run of m + 2 edges. Sum: 2·9 + 11, 3·9 + 2, or at least 4·9. All are >= 29.
- k >= 2: both strands have b, a, b, which gives 22. The first group gives 11 more if j1 = 1, and at least 2·9 from the strand that is straight at the end if j1 >= 2. Sum >= 29.

*Proof, with T.* Let g_e be the difference of levels at a common side. It is 1 at the first and last side. It changes only at cells T, H, by 1. The value 0 is impossible. From 2, a cell H, H has g = 2, and a change to 3 has g = 5/2; both cut the chain. So a cell T, H from 1 to 2 is followed at once by a cell T, H from 2 to 1.
If the same strand made both changes it would contain a vertical edge, a horizontal edge and the opposite vertical edge, which is excluded. So, reading the chain in a suitable direction, s goes down at a site v and t goes down at the next site v'.
With a = c + (k+1)/2, where k is the level of s before v, the intervals are

| cells before v | v | v' | cells after v' |
|---|---|---|---|
| [a, a+1/2) | [a, a+1/4) | [a-1/4, a) | [a-1/2, a) |

up to the next such pair. The interval at v has length 1/4, so the mean cost is at most 1/4. Each quarter contains one multiple of 1/4. Let theta be the common direction at v. Then the common direction at v' is theta - 1/4. Directions before v are theta or theta + 1/4, after v' they are theta - 1/4 or theta - 1/2.
- *theta an axis.* s has a straight T at v, then a bent H at v', and before v an H. All its turns there go to the right. So it pays 5 to above. t has a straight H at v, then a bent T at v', and after v' an H. It pays 24 to below, or 6. In the last case t is straight also over the site before v, so it has a run of 3 edges and pays 2·9 there. Sum: 5 + 24 or 5 + 6 + 18, that is 29.
- *theta a diagonal.* The same with the roles of s and t exchanged, reading backwards. QED

*No payment is used twice:* each piece has at most one piece with g < 2 above it and one below, and the groups a, b^m, a and the T ends lie inside the chain that they pay for.

So F_z is at most the sum of all payments for the axis z.

## 5. The finite computation
Add over the three axes: 3 alpha <= L/2 + T + F, with T, F the sums of the excesses and of the payments. Both are sums over windows of 7 consecutive edges.

**Lemma 6 (computation).** 116 T + 116 F + 20 C <= 50 L.
`corridors/check_corners.py` lists all words of 7 edges that are embedded and contain neither a,b,-a nor a,b,c,-a,-b, and finds an integer potential on the 9246 words of 6 edges (38574 arcs, largest value 18). It uses integers only and runs in a second.

**End of the proof.** 29 · 3 alpha <= 29(L/2 + T + F) and 5 · 6 alpha <= 5(L + C). The sum is 117 alpha <= 14.5 L + 5 L + (29 T + 29 F + 5 C) <= 14.5 L + 5 L + 12.5 L = 32 L. QED

## 6. Tests (they do not replace a review)
| Test | Result |
|---|---|
| `ver.py 999`: 249 stored polygons. Least number of wrong crossings by exact elimination, chain by chain; turning from the actual pieces | turning equals the word count exactly; worst chain 1/4; payments always enough; bound never below alpha |
| `adv.py 75 200`: 255919 random pairs of strands, 6532 with a conflict | cost - payments at most 0, with equality |
| `adv2.py 80 900`: 162900 pairs, aimed at descending pairs; 1424 conflicts, in 287 of these pairs half-level pieces of one strand lie over or under the other strand | the same |
| `check_corners.py` against the separate program `a6.py`, `a9.py` | equal on 6000 random windows |

An earlier run of `adv.py` reported an underpaid pair. The conflict was at the cut end of the random word, where payments cannot be read. Such chains are now left out.

## 7. What a referee should attack
The author went through the proof a second time, step by step (25 December 2026). The first version did not treat strands that meet a reversal, closed chains, consecutive reversals, or the jump of the turn at a reversal. These are now in Sections 3 and 4. The constant did not change. This is not an independent review.
1. "These choices may depend on c and on the structure" (Section 4). If this is rejected, a chain without T still has cost 1/4, but further kinds of chains may cost something.
2. The claim that the orders at different sides are independent, with edge levels k, k+1, k+2.
3. The jump at reversals in Section 4, and Lemma 1 at reversals.
4. Lemma 5: distinctness of payments.

## 8. How far this goes, and what we learned on the way to 4
- **Ceiling of this rule: 15/4.** Without the payments of T pieces the linear program gives 3.75, stopped by words like `eddd`. Turning alone gives exactly 4 (`eennuuss`). So fixed diagonal corners cannot give slope 4. (floating-point linear programs)
- **A flatter rule does not help** (`corridors/flat_rule.py`). Cut a corner a,a,b,b from site to site instead of midpoint to midpoint, with its own payments, alone or mixed with the rule above. The value stays 3.75 without T payments (blocked by `dedd`, `eddd`) and 3.65625 with them (blocked by `eesdds`).
- **Corridors.** The proof allows any curve inside the cubes, not only midpoints. With free positions on the faces the forced turning is almost 0: at most 0.0174 per edge over all repeating words up to length 8, instead of 1/4 (`corr.py`, grid of positions, so an upper bound). **The whole problem of slope 4 is the price of wrong crossings.**
- **On real polygons wrong crossings are rare.** For the rule above they add up to 82 on all 249 polygons, against payments of 1690. The proved cost is at most 0.2408 L on each of them, below L/4.
- **Payments that see only one strand are too pessimistic.** `pr.py`/`opt.py` choose positions and payments together by alternating linear programs (local optima, no proof). They stay near 3.4 to 3.6, also for the single word `een`. The dual solution shows why: it puts different upper strands over neighbouring sites that could not be there at the same time.
- **Cut angle known to the strand** (`dm.py`, `dopt.py`): for one fixed c, turning costs 1 only when the strand passes the cut direction, and a crossing costs 1 only if both strands lie in the same quadrant in the wrong order. Strands may use different curves for each c and each structure. This contains all rules above, but with one-strand payments it was not better (3.6 for `een`).
- **Halving** with the Empty-Box Lemma: 96/29 = 3.31 with the charges of the paper (floating point, not certified). Its ceiling is 3.79. Not worth more work.

**Next step to 4 (idea).** Let the payment of a strand depend on what lies over a strip of width 3 around it, not on one partner at a time. For a periodic word this is a transfer matrix. First test: `een` against all layers above it. If its price with corridor curves drops below 1/4, slope 4 is within reach of this method.
