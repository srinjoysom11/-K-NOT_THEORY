> Raw notes. `../ropelength` and `../length_volume` named below are on branch `research/handoff`.

# A lower bound for lattice length by arc index

Status: the best bound with a complete proof is Theorem 1, 6a <= L + C, so Len >= 3a (see arc_index_bound.tex). Theorem 7 (18/5) and Remark 8 (300/83) have a GAP, see Section 14: treat them as not proved.
The target Len(K) >= 4a(K) + 4 is **not** proved. Section 5 says exactly what is missing.

Notation: K is a knot, a(K) its arc index, Len(K) its least length in the cubic lattice.
P is a lattice polygon of type K with L edges. A *corner* is a vertex of P where the two edges are perpendicular.
C is the number of corners, so C <= L.

## 1. Statements

**Theorem 1.** If K is nontrivial, every lattice polygon P of type K satisfies  6 a(K) <= L + C.

**Corollary 2.** Let K be nontrivial. (i) Len(K) >= 3 a(K).
(ii) If some shortest polygon of K has C <= L/2 (its straight pieces have mean length at least 2), then Len(K) >= 4 a(K).

Proof of the corollary. (i) Use C <= L. (ii) Then 6a <= 3L/2.

## 2. Tools

Let xi+ = ker(cos(pi z) dx + sin(pi z) dy) and xi- = ker(cos(pi z) dx - sin(pi z) dy) on R^3.
One is a positive and the other a negative contact structure, and both are the standard tight one up to diffeomorphism.
A reflection carries xi- to a positive structure and K to its mirror image mK.
Both contain the vertical direction. They rotate about it at the same speed in opposite senses.
In both, a horizontal line in direction x is Legendrian exactly at one class of heights mod 1, and a line in direction y
exactly at that class + 1/2. After a vertical shift: x-lines at integer heights, y-lines at half-integer heights.

**Dynnikov-Prasolov.** TB(K) + TB(mK) = -a(K), where TB is the greatest Thurston-Bennequin number.

So if P+ is a Legendrian curve of type K in xi+, and P- one in xi-, with contact framings f+ and f-, then
**a(K) <= f- - f+**  (signs chosen so that xi+ is the positive structure). (1)

## 3. New heights for the horizontal sticks

Fix the axis z. Cut P into vertical sticks and maximal horizontal straight sticks (x-sticks and y-sticks).
Between two consecutive horizontal sticks s, s' there is a *joint*: a vertical stick of length l >= 1, or a corner (l = 0).
A height function H gives each x-stick an integer and each y-stick a half-integer.
Replace every horizontal stick by the same stick at height H, and join consecutive ones vertically.

**Lemma 3.** Suppose H(s) < H(t) whenever s, t are perpendicular, not consecutive, their projections to the xy-plane meet, and s is
lower than t in P. Then the new curve has the type of K.

*Proof.* Move each line of the projection sideways by a small amount, so that parallel sticks on one line that are not joined
become disjoint, and joined ones stay joined. This changes neither knot type. Now crossings of the projection occur only between perpendicular
sticks that met before, so by hypothesis both curves have the same diagram with the same over/under information.
(Two perpendicular sticks at the same level of P meet only if they are consecutive.) QED

**The turn t of a joint**, from s to s', in half-turns, left positive: 0 if the direction is kept, +1/2 or -1/2 for a
left or right quarter turn, and for a reversal either +1 or -1. For a reversal we choose the sign, the same for both structures.
Let D be the change of H along the joint.

**Lemma 4.** Let H+ and H- satisfy Lemma 3, with changes D+ and D-. Then
a(K) <= (1/2) * sum over joints of ( |D+ - t| + |D- + t| ).

*Proof.* Horizontal sticks at the heights above are Legendrian, and so are vertical sticks. At each joint the contact plane contains
both directions, so corners can be smoothed. Compare the contact framing with the blackboard framing of the common diagram. Along
a horizontal stick both are vertical. Along a joint of height D in xi+ the contact plane turns by D half-turns about the vertical, while
the diagram turns by t. The relative twist is |D - t| / 2 full turns, always with the same sign, because reversing the
direction of travel also reverses the axis of rotation. Here |D| >= |t| whenever D is not 0: the parities force |D| >= 1/2 for a
quarter turn and |D| >= 1 for a reversal. When D = 0 the joint is straight (no twist) or a reversal, which is made by one cusp and costs 1/2 = |0 - t|/2.
In xi- the rotation is opposite, which replaces t by -t. The blackboard terms are equal and cancel in f- - f+. Use (1). QED

## 4. Four choices of heights

Let k be the level (z-coordinate) of a stick. Choose a parity p in {0,1} and a sign g in {+1,-1}. An x-stick at level k is *matched* if k + p is even,
a y-stick is matched if k + p is odd. Put (up to the constant p/2)

    H+ = k/2 if matched,  k/2 + g/2 if not;      H- = k/2 if matched,  k/2 - g/2 if not.

These have the right parities. They satisfy Lemma 3: let s be at level k and t, perpendicular, at level k' > k. If k' = k + 1, then s and t are both matched
or both unmatched, so H(t) - H(s) = 1/2. If k' >= k + 2, the difference is at least 1 - 1/2 = 1/2.

**Lemma 5.** Averaged over the four choices, the cost (|D+ - t| + |D- + t|)/2 of a joint is l/2 for a vertical stick of length l, and 1/2 for a corner.

*Proof.* We may assume the vertical stick goes up. The offsets of H+ and H- are opposite, so D+ + D- = l.
Hence the cost is l/2 as soon as D+ - t >= 0 and D- + t >= 0.
- Parallel sticks, direction kept (t = 0). D+ and D- are l/2 (l even) or (l-1)/2 and (l+1)/2 in some order (l odd). Both are >= 0.
- Parallel sticks, reversal. If l >= 2, both D+ and D- are >= 1, so either sign works. If l = 1, one is 1 and the other 0.
  Take t = 1 if D+ = 1 and t = -1 if D- = 1.
- Perpendicular sticks (t = +1/2 or -1/2). If l is odd, D+ = D- = l/2 >= 1/2. If l >= 2 is even, D+ and D- are l/2 + 1/2 and l/2 - 1/2 in some order, both >= 1/2.

At a corner exactly one stick is unmatched, so D+ = +1/2 or -1/2 and D- = -D+. The cost is |D+ - t|, which is 0 or 1. Changing g changes the sign of D+, so
the average is 1/2. QED

*Proof of Theorem 1.* Let E_z be the number of vertical edges and C_z the number of corners between an x-edge and a y-edge. Lemmas 4 and 5 give
a(K) <= E_z/2 + C_z/2. The same holds for the other two axes. Add the three: E_x + E_y + E_z = L and C_x + C_y + C_z = C, so 3a(K) <= (L + C)/2. QED
(K is nontrivial, so P is not planar and there are sticks and joints for every axis. For the unit square the bound fails: 12 > 8.)

## 5. What is missing for 4a + 4

1. **Many corners.** For shortest polygons with C > L/2 the four choices are not enough. Let W_z be the least value of Lemma 4 over *all* allowed H+, H-.
   It would suffice that every nontrivial knot has a shortest polygon with W_x + W_y + W_z <= 3L/4 - 3. This is a statement about polygons only.
2. **The constant.** Theorem 1 would have to improve to 6a + 6 <= L + C. The trefoil is then an equality: 24 + 12 = 30 + 6.

*Evidence (computation, not proof).* On the 249 stored polygons (up to 10 crossings) min W is never below a(K) and equals it on 219;
W_x + W_y + W_z <= 3L/4 - 3 on all of them, with the greatest value attained at the trefoil; and 6a + 6 <= L + C on all of them. 188 of the 249 have C <= L/2.

*Warning.* Statement 1 is likely false for arbitrary polygons. It fails for short unknots, and a heuristic count suggests that very long polygons made
of blocks of stacked parallel staircases can have min W close to L/3. Parallel staircases carry little knotting, so this does not
contradict the conjecture, but it means that a proof must use that P is shortest, or first simplify P.

## 6. Where the attempt on the full statement stands

**(A) 6a + 6 <= L + C for nontrivial K** (would replace Theorem 1). In a search that also lets L grow to remove corners, there was no violation on
the 249 knots, and equality at two of them: 3_1 (24 + 12) and 9_40 (54 + 18). So (A) cannot be improved by a constant.
The argument of Section 4 gives it only without the +6. The missing 6 cannot be found axis by axis for general polygons: `enuenwdnwsdwseus` (L = 16) has
W_z = E_z/2 + C_z/2 exactly.

**(B) Some shortest polygon has C <= L/2.** (A) and (B) together give Len >= 4a + 4. Moving among polygons of the table length, (B) was reached for
245 of 249 knots. Not reached: 9_1 (28 corners, L = 54), 10_125 (29, 54), 10_71 (32, 62), 10_77 (32, 62). So (B) may be false as stated, and even if true
no argument for it is known here.

**Why better heights alone will probably not do it.** The least cost over all heights is a linear program whose dual is a flow: up at crossings, down along vertical edges,
with capacity 1/2 on each vertical edge. A block of parallel staircases stacked in direction z can carry such a flow through all its corners, and staircases
of the two other kinds can carry it back down. If the three kinds of block are interleaved, all three axes appear to be saturated at once, with cost near L/3 for
each. (This is a count, not a checked example.) A proof of the constant 4 therefore needs an input about the knot, or about shortest polygons, and not only about heights.

## 7. Second idea: cut the corners, and use that P is shortest

**Lemma 6 (proved).** A shortest polygon P of a nontrivial knot never contains three consecutive edges a, b, -a.
*Proof.* These edges are three sides of a unit square. Both ends of the fourth side lie on the path, and each vertex of P has only two edges, so the fourth side is an edge of P only if P is
the square itself. The square is flat and contains no other point of P. Replace the three edges by the fourth side: same knot, two edges fewer. QED

**Cutting corners.** Replace P by the curve through the midpoints of consecutive edges. This is an isotopy, because the triangle cut off at a corner meets P nowhere else. The contact planes of xi+ and xi- contain every horizontal
direction at some height, so the new diagonal pieces are allowed. A staircase becomes a straight line and has no turning cost, and
stacked parallel staircases no longer cross. This removes the obstruction described in Section 6.

**Heights.** At level k use heights in the window [c + k/2, c + k/2 + 1), with the cut c uniform in [0,1), and the opposite rule for xi-. A piece of direction phi has exactly one height in the window. The average cost is
E_z/2 + T_z + F_z, where
- T_z is the turning: |t| for a turn t inside a level, and max(l/2, |t|) - l/2 at a vertical run of length l;
- F_z is the cost of wrong order. It arises only where two strands at adjacent levels run along the same edges in projection, one entering and leaving straight and the other turning at both ends, with all
  directions within a quarter turn. Each such place costs at most 1/4 on average.

**Bounds (first draft; superseded by Theorem 7 in Section 10).** By Lemma 6 the words a, b, -a do not occur. An exact maximum-mean-cycle computation over all remaining words gives T_x + T_y + T_z <= 0.3 L + const
(0.375 L if Lemma 6 is not used). Sharing each F-cost between the edges involved gives T + F <= 0.375 L + const, hence
**Len(K) >= (24/7) a(K) - const**, about 3.43 a.

**Slope 4 needs exactly T + F <= L/4 + const for shortest polygons.** Computed on the stored polygons: this holds for all 249, with const = 0 (greatest value of
[L/2 + T + F]/L is 0.722, at 9_1). On 1295 polygons the bound is never below the arc index, as it must be.

**What is left for slope 4.** The words that exceed 1/4 are coils such as s u u s w d n n d w (turning 0.3 per edge). An isolated coil is not shortest. So the next step is to exclude coils
by moves longer than the one in Lemma 6, or to show that whatever passes through the coil pays for it. After that the constant "+4" still remains.

## 8. Coils, and a better rule for directions

- Rule 1 (Section 7: every vertex gets its own direction) is **not** enough for slope 4. The coil (s u u s w d n n d w)^m has turning 0.30 per edge. With a straight closing strand
  the excess over 3L/4 stays constant (-2, for m = 2, 4, 8, 12), only because the straight edges pay for the coil. If the closing strand were also a coil, the count says the excess would grow with m.
- In a shortest polygon each turn u u s w d of the coil needs another strand through the site that a corner flip would use. Otherwise the flip
  creates a, b, -a, and Lemma 6 shortens the polygon.
- Rule 2: give each maximal monotone staircase in a plane **one** direction in its quadrant. The turning of the coil falls from 0.30 to 0.025 per edge.
  Over all repeating words of period 3 to 10 that are embedded and have no a, b, -a, the greatest turning is **0.2125 < 0.25** per edge (word e n u w w d s w u u, directions on a grid).
  This is a finite computation for short periods, not a bound for all words.
- Open point: rule 2 has fewer turns but more order conflicts F, because two staircases of the same quadrant at adjacent levels can have equal directions. The slack 0.25 - 0.2125 is
  small. A proof of slope 4 needs: (1) turning <= 1/4 - delta for all words under rule 2; (2) F <= delta per edge, probably by lifting whole
  staircases instead of single crossings.

## 9. Crossing staircases of one quadrant: a density estimate (heuristic, homogeneous layers only)

Let every staircase run with a fraction p of y-edges have direction phi = p/2 (0 for an x-line, 1/2 for a y-line).
Consider two adjacent levels filled by parallel staircases with fractions p and q, all sites used.
1. *Crossings per site.* The mean displacement per site is (1-p, p) in one layer and (1-q, q) in the other. The number of crossings per site is the absolute value of the determinant, |p - q|.
2. *Cost per crossing.* It is in the wrong order with probability 1/2 - |p - q|/2, in one of the two contact structures, and then costs at most 1.
3. *Cost per site.* At most |p - q| (1 - |p - q|) / 2 <= **1/8**, half of the allowed 1/4.

So similar slopes cross rarely, and different slopes are rarely in the wrong order. Large stacks of staircases, the obstruction of Section 6, satisfy slope 4 with room to spare: 1/2 + 1/8 < 3/4 per edge.

*Not proved:* the same estimate when runs are short, end at vertical edges, or turn. There the turning cost T and this cost F occur together, and T + F <= 1/4 per edge is still needed.
Step 2 also uses that a wrong-order crossing can be repaired locally at cost 1, which belongs to the unfinished part of Section 7.

## 10. Theorem 7: Len(K) >= (18/5) a(K)

This section replaces the draft of Section 7. Status: complete argument plus one finite exact computation (`turn5.py 5 4`). Not yet reviewed.

**Theorem 7.** For every nontrivial knot K, 5 Len(K) >= 18 a(K).

Let P be a shortest polygon. By Lemma 6 it has no edges a, b, -a in a row. Fix the axis z. Angles are measured in half-turns.

**Step 1, pieces.** Cut the corners. Each vertex of P inside a level gives a horizontal *piece*: along the axis if P goes straight, diagonal at a corner. A horizontal edge with vertical edges at both ends gives a piece in its own direction.
Consecutive pieces are joined inside a level or by a vertical run of length l.

**Step 2, heights.** For c in [0,1), a piece at level k with direction phi (mod 1) gets the unique height H+ in [c + k/2, c + k/2 + 1) of class phi. Put H- = const + k - H+, which has class -phi and lies in windows that also rise by 1/2 per level.
For a joint with turn t let X = D+ - t and Y = D- + t. These are integers and X + Y = l. The cost is (|X| + |Y|)/2. For c uniform, D+ has mean l/2 and X takes at most two adjacent values,
so the average cost is max(l/2, |t|). For a reversal, t may be changed by 2 for each c. Then 0 <= X <= l can always be reached and the cost is l/2. By Lemma 6 a reversal has l >= 2.

**Step 3, order.** At levels that differ by 2 or more the windows give the right order. At levels k (strand s) and k+1 (strand t) the order is wrong only if both directions lie, as classes mod 1, in the half-circle
I = [c + k/2 + 1/2, c + k/2 + 1), and then H_t - H_s is their difference in I.
- Two strands that share no projected edge cross only as x-line and y-line. These are never both in I.
- Otherwise they share a maximal projected path of edges e_1..e_r and cross once if they leave it on different sides. If a strand goes vertical at an end of the path, the crossing can be made
  where the levels differ by 2 or more. (The two strands cannot be the two sides of one reversal, since then l >= 2.)
- If t passes from right to left, H_t - H_s is 0 or 1 inside the path or positive at an end, and xi+ allows the crossing. If t passes from left to right, xi+ allows it unless *all* directions along the path, of both strands, lie in I.
  The probability is at most 1/2 minus the spread of these directions. In xi- the two cases are exchanged, so a crossing is bad in only one of the two structures.

**Step 4, repair.** In a bad case lift t by 1 on a very short part of the shared path, cross s there, and go down again. The lifted part has the same direction, so it is Legendrian, and it is above s. On this short part no other strand crosses s or t, so nothing else changes.
The two vertical joints have t = 0 and height 1, so together they cost 1.

**Step 5, which edges are involved.** At an end of the path the pair of directions of (s, t), relative to the path edge, is (0, -1/4), (1/4, 0) or (1/4, -1/4). The last has spread 1/2 and is never bad. If (0, -1/4) and (1/4, 0) both occur relative to one direction, the spread is again 1/2.
So a bad path has spread 1/4, bad probability at most 1/4, and average cost at most **1/4**. One strand is straight at both ends and the other has corners at both ends. The path is either straight, or a staircase
starting and ending in the same direction with single edges across it. Share the cost 1/4 = 12/48 as follows:

| path | share |
|---|---|
| straight, r = 1 | 4/48 to the straight strand's edge (type S: straight on both sides), 8/48 to the other edge (type Z: edges a, b, a) |
| straight, r = 2 | 4/48 to each of the two S edges, 2/48 to each of the two edges of the other strand (type C: one side straight, one corner) |
| straight, r >= 3 | 4/48 to three S edges |
| with a cross edge | 6/48 to a cross edge of each strand (type Z) |

An edge lies in at most two such paths for each axis, one with the strand above and one with the strand below.
So per axis for which the edge and both its neighbours are horizontal, the load is at most 8/48 (S), 16/48 (Z), 4/48 (C), 0 otherwise.

**Step 6, finite computation.** The turning cost |t| inside levels and the excess max(l/2,|t|) - l/2 (nonzero only for l = 1) depend on at most 5 consecutive edges. The loads depend on 3. On the graph of all words of 5 edges that are
embedded and have no a, b, -a (2262 states, 9534 steps), an integer potential certifies that every closed walk has total turning + load <= L/3.

**Step 7.** Lemma 4 on the three axes gives 3 a(K) <= L/2 + L/3 = 5L/6. QED

*Limit of this sharing.* The value 1/3 is reached by a straight line with staircases on all four sides and by staircases with straight lines on both sides, so better bounds need Rule 2 of Section 8 or facts about whole neighbourhoods.
Slope 4 needs 1/4 in place of 1/3.

## 11. Counting conflicts by vertices, and the limit of fixed directions

**Remark 8 (small improvement, 300/83 = 3.614...).** A lattice site holds one strand. So on one side of a strand, two different conflict paths have no common vertex. Charge the cost 12/48 of a path to its vertices:
14/5 to each straight vertex, 16/5 to each corner next to a Z edge, 2/5 to each end of a corner-straight-corner path. Every path in the table of Section 10 is paid: r = 1: 2(14/5) + 2(16/5) = 12; r = 2: 4(14/5) + 2(2/5) = 12;
r >= 3: at least 4(14/5) + 2(14/5) > 12; with a cross edge: at least 2(14/5) + 2(16/5) = 12. The exact computation `turn7.py 6 14/5` gives turning + load <= 33/100 per edge, so **Len(K) >= (300/83) a(K)**.

**Why fixed directions stop below 4.**
- Turning alone, with diagonal corners and also with lone straight vertices kept diagonal inside a staircase, reaches 0.30 per edge (`turn8.py 6 0`, exact). Even with no conflicts at all this would give only 15/4.
- Such words (for example s d d n d d, or coils) turn back and forth although they advance along a line. There the piece should follow the line of advance.

**Next rule to try: directions chosen by price.** Let each strand choose its directions to minimise turning plus conflict payments. If a strand crosses the path to one side with angle psi >= 0 (0 = along the edge, 1/2 = across), it pays 1/2 - psi for that path,
and a strand that is straight along the whole path pays nothing. Two strands with angles psi, psi' then pay at least the cost 1/2 - psi - psi'.
(This payment rule is wrong; see the correction in Section 12.)
Slope 4 would follow if the least total price is at most 1/4 per edge for every word without a, b, -a. This is a statement about single words, with no reference to neighbouring strands. It is **not** checked yet.

## 12. The single-word statement: corrected rule and evidence

(This replaces an earlier Section 12, which called the statement false. That came from a direction grid that was too coarse.)

**Correction to Section 11.** The payment rule there is wrong. A strand with a corner at only one end of a conflict path can cross another such strand, so it must pay. In particular s d d n d d does not have price 0; it costs 1/6.

**Corrected rule.** For a conflict path let psi >= 0 be the largest angle of the strand towards the side it crosses to, measured from the middle direction of the path. The strand pays
- max(0, 1/2 - psi) if it has corners, on the crossing side, at both ends of the path;
- max(0, 1/4 - psi) if it has such a corner at one end;
- 0 if it has none.
Two strands that cross have such corners at both ends between them, so together they pay at least 1/2 - psi - psi'.

**Statement S (certified by computer for all words, see Section 13; but the payment rule is not sufficient, see there).** For every word without a, b, -a, the directions can be chosen so that turning plus the greatest total payment (disjoint conflict paths, both sides, three axes) is at most L/4, up to a constant for words that are not repeated.

**Evidence** (`price.cpp`, `price2.cpp`; computations with floating-point sums, not proofs). A choice of directions found by the program gives an upper bound for the price of that word.
- All repeating words up to relabelling: price <= 1/4 for periods 2-9 (grid 1/4) and 10-11 (grid 1/8). With the coarse grid, four words of period 10 and 11 looked too expensive (0.30 and 0.2727); with grid 1/8 they cost 0.25 and 0.2273.
- Random climbing that tries to raise the price, periods 12, 14, 16, 20, 24, four runs each: the greatest value was 0.25 exactly, never more.
- 1/4 is reached by the staircase (e n)^m and by many other words.

(Update: Section 13 certifies (1) below, and shows that (2) fails for this payment rule.) **What a proof of slope 4 needs.** (1) Statement S for all words. (2) A full proof that the payments cover all conflicts: the count of Section 10, Step 3, was made for fixed directions and must be redone for chosen directions, including pieces that point backwards along the path.
Then 3a <= L/2 + L/4 + const, that is Len(K) >= 4a(K) - const. The "+4" needs a separate argument.

## 13. All words at once: a certificate for Statement S, and why it does not yet give slope 4

**Method** (`allwords_v1.cpp`). Read a word edge by edge. For each axis keep a set of choices of directions, with the cost so far (relative to the best choice) and the open conflict paths. Up to symmetry only finitely many
situations occur. They form a graph; a word is a walk in it, and the cost is the sum of integer weights. Deleting choices can only raise the computed cost, so an upper bound stays valid. An integer potential on the graph then bounds all words, of every length.
Words that contain a, b, -a, or that return to a visited site within h steps, are excluded.

**Result.** With direction grid 1/8 (G = 2) the certificate is: price <= L/4 + const for all words. Two runs: h = 8, at most 250 choices kept, 183336 situations; h = 10, at most 120 choices, 312452 situations.
So Statement S holds with the payment rule of Section 12, if the program is correct. The program agrees with `price.cpp` on seven test words. It has not been reviewed.

**Two holes in the payment rule of Section 12.** Checking the geometry for chosen directions showed that the rule does not cover every conflict:
1. A straight strand may lean away from the side it crosses to. Then psi < 0 and the probability of a conflict is larger than 1/2 - psi - psi' with psi cut off at 0.
2. If two directions differ by more than 1/2, there is a conflict in the *other* contact structure.
The proof of Theorem 7 is not affected: there the directions are fixed, straight pieces do not lean, and two directions on a path differ by at most 1/2.

**Corrected rules, tested** (`allwords_v2_corrected.cpp`):
- straight strands may not lean: the price reaches 1/2 (word n n e e);
- leaning allowed, psi may be negative, extra payment max(0, psi - 1/4): on the coarse grid (G = 1) the price is <= 0.3875 L + const (h = 10) and some words reach 0.3846. On grid 1/8 the runs did not finish (out of memory, out of time).
  This rule also does not yet charge a possible conflict between levels that differ by 2 when a strand leans the wrong way.

**What is left for slope 4.** A payment rule that is both sufficient and at most 1/4 per edge. The present split charges both strands for the worst neighbour; n n e e is expensive only because the neighbour is assumed to lean badly.

**Other splits, tested** (`allwords_v3_split.cpp`). Let a straight strand pay A - psi, a one-corner strand 1/4 - psi and a two-corner strand 1/2 - A - psi, with the corrections above. Upper bounds for the price per edge:
A = 0: 0.3875 (grid 1/4); A = 1/4: 0.5 (grid 1/4); A = 1/8: 0.45 and A = 1/4: 0.5 (grid 1/8, only 25 choices kept, so these two may be too high).
None is below the 1/3 of Theorem 7. In these tests, moving payment to the straight strand made the bound worse. This suggests, but does not prove, that a rule for single strands is not enough and that the two strands of a conflict must be treated together.

## 14. Gap in the proof of Theorem 7 (Section 10)

Step 3 says that when a strand goes vertical at the end of a shared path, the crossing can be made where the levels differ by 2 or more. This is not justified.
Next to a vertical run the strand has half-edges from the midpoint of an edge to the lattice site. For the turning cost of Step 2 (one turn t across the whole joint) their heights must be h(piece) +- 1/4, which can lie outside the window of their level.
Then the order at a crossing with such a half-edge does not follow from the windows, not even for levels that differ by 2. The problem appears when one strand above and one strand below both need to cross near the same vertical run.
So Len >= (18/5)a and Len >= (300/83)a are not proved. Theorem 1 does not use this step.
A second point in Step 3, that all crossings can be placed independently, can be repaired: only strands at adjacent levels restrict each other, and these restrictions form a path, so an order on each edge always exists.

## 15. Slope 19/6: halving the polygon

Proved in Section 8 of `arc_index_bound.tex` (not yet reviewed by anyone else): Len(K) >= (19/6) a(K) for nontrivial K.
1. Join every second vertex. The two halved polygons have type K. Vertices over one site now differ in level by at least 2, so levels can be pressed by 1/2.
2. With heights in the window [c + m/2, c + m/2 + 1), m the level of the midpoint, crossings between diagonal steps are never in wrong order. No half-edges next to vertical runs occur, so the gap of Section 14 does not arise.
3. Straight steps can cause wrong orders. A repair costs 1, and the mean number is at most 1 per straight step and view. This needs a special choice of the small shifts.
4. A finite integer computation (`check_words.py`) gives 6T* + C <= 11L. So 36a <= 23L - 13C. Together with 6a <= L + C this gives 19a <= 6L.

`check_order.py` tests steps 2 and 3 on the 249 stored polygons (floating point, illustration only). It needs: concavity 1/M >> random nudge >> eps. With eps larger than the nudge, collinear steps that meet end to end appear to cross.

**Where it can be improved.** The measured load of a straight step was at most 0.7, not 1. If straight steps cost nothing, the word computation alone would allow 60/17 = 3.529 (window of 5 edges). So this method as it stands does not reach slope 4.

## 16. Slope 29/9 = 3.222

Written out in full in Section 8 of `arc_index_bound.tex`, in place of 19/6 (not yet reviewed by anyone else).
Compared with Section 15, the side to which a vertex is shifted over a straight step is now chosen well. A column of vertices is next to at most two parallel straight steps, one below and one above, so the choices do not disturb each other.
- Mean number of wrong orders per halved polygon and view: at most N/2 + h/4 (N straight steps, h hooks c,a,a,-c), instead of N.
- Word computation: 12T* + 5C + 3h* <= 25L (`check_words.py`). Hence 72a <= 37L - 17C, and with 6a <= L + C: 29a <= 9L.
- `check_order.py` uses exactly the shift rule of the paper. It passes on the 249 stored polygons and on 150 dense random polygons in boxes of side 3 to 5.

Without any charge for straight steps, the word computation alone gives 60/17 = 3.529 (5-edge words). So slope 4 needs a different idea, not a better charge.

## 17. Attempts to go from 29/9 towards 60/17 (no gain)

60/17 = 3.529 is the value the halving method would give if straight steps cost nothing. It is a ceiling, not a bound that has been proved.
1. **Different payment.** Let the straight step pay x per contact and let the vertex w pay the rest, depending on the four edges at w. Tested x = 0, 1/16, 1/8, 3/16, 1/4: x = 1/4, the choice in the paper, is best.
2. **Different squeeze.** Use heights mu*m instead of m/2, 1/2 <= mu <= 1. By hand (not written out) the charge per contact becomes (1-mu)/2. A linear program over mu = 1/2, 13/24, ..., 1 and the axis bound returns 29/9 again, with mu = 1/2 only.
3. **What blocks.** The periodic word dseendwssednwwsdennw costs 0.3 L in the axis bound and 0.325 L in the halved bound. So any rule that only mixes these two bounds, or picks the better one, gives at most 10/3.
Not tried: heights that depend on the type of a step; keeping some corners uncut.

## 18. Bounds by other invariants

**Braid index.** Diao (arXiv 1901.10663, Theorem 3.1) proves B(K) < Len(K) < 14 R(K), R = ropelength, thickness = radius. With a >= 2b (Cromwell) and 29a <= 9 Len we get Len >= (58/9) b, 6.4 times stronger than Diao's lattice bound. Now a corollary in `arc_index_bound.tex`. Least Len/b among the 801 table knots: 9.6 (8_3).

**Hyperbolic volume.** `../length_volume/length_volume.tex`: Len(K) > Vol(K)/305 and R(K) > Vol(K)/4270 for hyperbolic K, linear growth is best possible (closures of (s1 s2^-1)^k), and Vol(K) <= v3(722/3 L + 133 log2 L + 783). Not reviewed by anyone else.
A web search found no earlier inequality between lattice length (or ropelength) and volume. That is not proof that it is new. Related: Gromov-Guth, arXiv 1103.3423 (thickness of embeddings, branched covers); their Theorem 4.2 bounds the conformal length sup (1/r) length(K in B(x,r)) below by const*h*V, for a 3-fold branched cover with volume V and Cheeger constant h. It is close in spirit but a different statement; the paper cites it.
In our table of 801 knots the smallest known Len/Vol is 3.36 (K11a266, 68 / 20.23). So 305 is very far from what the data suggest, and for small knots the arc index bound is much stronger.

**Determinant.** The grid matrix of an arc presentation with a pages has determinant +-t^k (1-t)^(a-1) Delta(t). At t = -1 all entries are +-1, so det(K) <= D(a)/2^(a-1) <= a^(a/2)/2^(a-1), D(a) = largest determinant of a +-1 matrix of size a.
This is not new in substance: an REU report (SURIEM, Michigan State) links grid determinants to Hadamard's problem. Together with 29a <= 9 Len it bounds Len below by the determinant.
Checked on the 801 knots: no violation; equality for 3_1 (3 = 48/16) and 4_1 (5 = 160/32).

## 19. Ropelength: R(K) >= 2.7 a(K)

`../ropelength/ropelength.tex` (not reviewed by anyone else). R = length / radius.
For almost every direction v: a(K) <= integral of max(|z'|/2, |theta'|) ds, theta = direction of the projection in half-turns. The mean over v gives a <= c R with 0.3695 < c < 0.3699.
- Strands that cross in a projection are at least 2 apart, except the ends of short monotone arcs, which can be straightened. So heights can be pressed by 1/2 without any wrong order: no repairs, no charges.
- Corollaries: R >= 5.4 b(K) (Diao: 1/14); R >= 2.7(Cr + 2) for alternating knots (Diao: more than 1/56; a = Cr + 2 by Bae-Park and Morton-Beltrami, seen only in secondary sources).
- `check_curves.py`: no violation on 10 torus knots (600 views each) and 63 rounded lattice polygons (150 views each).
- Also, since max <= sum: a <= R/4 + (total curvature)/pi. Not in the paper.
- Extended to links. Dynnikov-Prasolov Theorem 7 and Corollary 3 are stated for links; different components are at least 2 apart (Lemma 3.2). For non-split alternating links R >= 2.7(Cr + 2), using only a >= Cr + 2 (Morton-Beltrami).
  Diao (arXiv 2208.00123v1, Remark 3.3) says that the linear bound for alternating links is open. A search in December 2026 found no later proof.
- Sanity: Hopf link a = 4, bound 10.8, true ropelength 8 pi = 25.1. Trefoil a = 5, bound 13.5; the known bound 31.32 (Denne-Diao-Sullivan) is better. The theorem is strong only for large knots.
- An AI referee read the whole paper (December 2026): minor revision, no fatal error; one small gap (size of the shifts in Lemma 4.1), repaired. It tested the framing formula on 14 curves and found f_R - f_L = a for the Hopf link, T(2,4) and the trefoil. No human expert has read the paper.
- The paper now leads with alternating links. The constant is proved by hand and in Lean (`lean/ropelength`); `check_constant.py` was removed.
