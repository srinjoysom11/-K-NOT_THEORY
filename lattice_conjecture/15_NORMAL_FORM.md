# A normal form for the bound 4 alpha <= Len

**Status: a definition, a conjecture and tests. Nothing here is a proof of a new bound.**

The idea is that of the paper on 5_2 (Chhabra, Som, arXiv 2612.27837, Section 3): do not study every shortest polygon, choose a convenient one. There the choice is "pushed down as far as possible". The bound for alpha(K) may use *any* shortest polygon of K, so here we choose the one with the least cost.

## 1. Definition
X(P) = turning excess + wrong crossings of P over the three views, with sharp and cut corners chosen by the rule of file 13 (Section 4). If the curve of file 13 is right, 3 alpha <= L/2 + X(P).

**Normal form.** Among all shortest polygons of type K take P with the least X(P). There is one: up to translation K has finitely many shortest polygons.

A *square move* changes the polygon across one unit square of the lattice (1 edge to 3, 2 to 2, 3 to 1; every new vertex must be free). It keeps the knot type. So for P in normal form:
- **(N1)** no sequence of square moves gives a shorter polygon;
- **(N2)** no sequence of square moves gives a polygon of the same length with smaller X.

In the tests two kinds of sequences do nearly everything:
- **flip**: one corner moves to the free fourth point of its square;
- **swap** (4 moves): a curtain a, s1..sk, -a is held open by one straight strand behind it. The strand bulges out by one (+2 edges) and the curtain is pulled in (-2 edges).

The curtain lemma of the 5_2 paper (Lemma 3.8; in Lean in `research/exact/lean`) is the case where nothing stands behind the curtain. On the pinwheel packings it never applies directly, because something always stands there. The swap is the version we need.

**Conjecture N.** Let K be a nontrivial knot. If P is in normal form, X(P) <= L/4. Together with the curve this gives 4 alpha(K) <= Len(K).
It is weaker than Conjecture S' of file 13, and it is enough.

## 2. Tests
Repeating packings of strands. From each, take the shortest sequence of at most 4 square moves, never more than 2 edges longer, that gives a shorter packing or the same length with smaller X. Repeat until none is left (`corridors/pinwheel/desc.cpp`).

| Start | Number | Ends shorter | Ends at X <= L/4 | Ends above L/4 |
|---|---|---|---|---|
| pinwheel packings from the SAT solver, few edges (`violators_204.txt`; 4x4x4, 4x4x8, 4x6x6) | 204 | 146 | 58 | **0** |
| packings exactly at X = L/4 from the random searches (`at_limit_25.txt`) | 23 | 22 | 1 | **0** |
| the two jammed packings of file 12 | 2 | 0 | 2 | **0** |

- This includes the packing that needed more than 1000 moves to get shorter (file 13, Section 6): X falls from 24 to 15.5 or less, allowed 23.
- **There is room in these packings** (not in all, see Section 2b). The largest X/L at which the process stopped is 0.227; the conjecture allows 0.25. 

## 2b. Harder tests: fix the tangle, then tighten it
Take a tangle, shorten it without changing its type, then look for the least X at that length. Both steps are random searches, so the values are upper bounds for the true least X at the length found; the length may not be least.

| Test | Tangles | Above 1/4 | Exactly 1/4 | Largest X/L |
|---|---|---|---|---|
| random tangles (`tight.cpp`) | 1151 | 0 | 0 | 0.1875 |
| bred for high X/L, closed loops allowed (`breed.cpp`) | 57 | 3 | 17 | 0.315 |
| bred for high X/L, **no closed loops** (`breed2.cpp`) | 51 | **0** | **0** | **0.227** |

- **Conjecture N is false for packings with closed loops.** The three packings above 1/4 fill every site of a 3x3x3 cell and contain 6-edge loops. A knot is one closed curve, so it contains no separate loop.
- **Hopf link:** two linked squares with 8 edges each have X = 4 = L/4. Its arc index is 4 and this polygon has 16 edges, so no bound c*alpha with c > 4 holds for all links.
- Without closed loops the largest value was 0.227. In 44 of these 51 runs X/L fell by more than 0.005 in a final longer search, so the breeding was rewarded for tangles that were not tight yet. It may have missed better ones. The cells are small (sides 3 to 6).
- A first run of `tight.cpp` had a wrong edge counter. Its results were thrown away and are not used here.
- All results: `corridors/pinwheel/bred_tangles.txt`.

**Again with longer tightening** (`breed3.cpp`, 19 runs, no closed loops): none above 1/4, largest again 0.227 (22 edges, two strands that clasp). 14 of the 19 values fell in the final check, so the quick search for the least X is still weak.

**Are short sequences of moves enough?** (`breed4.cpp`) A finite proof can only use short sequences. The search breeds packings, without closed loops, that no sequence of at most D moves improves:

| D | Runs | Largest X/L found |
|---|---|---|
| 1 | 10 | 0.207 |
| 2 | 10 | 0.159 |
| 4 | 7 | 0.120 (0.137 before the final check) |

**This search is weak evidence.** The pinwheel packings A and B of file 13, Section 6 have X/L = 0.273 and need 4 moves, so D = 1, 2, 3 are certainly not enough. The search did not find them. For D = 4 no packing above 1/4 is known.

**Correction (file 16, Section 6).** Later searches found strands without closed loops with X/L exactly 1/4 (cost of the all-cut curve). So there is no room in general.

## 3. What the tests do not show
- The packings are small and repeating, and the starts are chosen to be full of pinwheels. Other kinds of bad packings may exist.
- A packing is not a knot. For a knot the moves are the same, but the ends of the strands are not covered here.
- X is the cost in our model. That the curve with sharp and cut corners has this cost is not proved (file 13).

## 4. Plan for a proof
1. Write the flip and the swap as local lemmas: exact edges, exact free points, exact change of X. The change of X must be computed from a bounded neighbourhood.
2. Turn each into a condition: if the move would lower X, one of its free points is used. That vertex belongs to a further strand, and *that strand is new information* for the payments: it is the third strand that was missing in file 13, Section 7.
3. Run the payment program with these conditions. For strands without closed loops there may be room, so payments that are not sharp may be enough. But a rule that sees only a bounded neighbourhood cannot tell a closed loop from a long strand unless it sees the whole loop, so the Hopf link (8-edge loops) must be excluded by the neighbourhood or the payments must be sharp there.
4. The moves in Lean: square moves are there (`lean/lattice/Lattice/Moves.lean`, `Shorten.lean`).
