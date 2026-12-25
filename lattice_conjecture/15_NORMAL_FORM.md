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

**Conjecture N.** If P is in normal form, X(P) <= L/4. Together with the curve this gives 4 alpha(K) <= Len(K).
It is weaker than Conjecture S' of file 13, and it is enough.

## 2. Tests
Repeating packings of strands. From each, take the shortest sequence of at most 4 square moves, never more than 2 edges longer, that gives a shorter packing or the same length with smaller X. Repeat until none is left (`corridors/pinwheel/desc.cpp`).

| Start | Number | Ends shorter | Ends at X <= L/4 | Ends above L/4 |
|---|---|---|---|---|
| pinwheel packings from the SAT solver, few edges (`violators_204.txt`; 4x4x4, 4x4x8, 4x6x6) | 204 | 146 | 58 | **0** |
| packings exactly at X = L/4 from the random searches (`at_limit_25.txt`) | 23 | 22 | 1 | **0** |
| the two jammed packings of file 12 | 2 | 0 | 2 | **0** |

- This includes the packing that needed more than 1000 moves to get shorter (file 13, Section 6): X falls from 24 to 15.5 or less, allowed 23.
- **There is room.** The largest X/L at which the process stopped is 0.227; the conjecture allows 0.25. Before, many packings sat exactly at the limit, and a proof had to be sharp there. Now it does not have to be.

## 3. What the tests do not show
- The packings are small and repeating, and the starts are chosen to be full of pinwheels. Other kinds of bad packings may exist.
- A packing is not a knot. For a knot the moves are the same, but the ends of the strands are not covered here.
- X is the cost in our model. That the curve with sharp and cut corners has this cost is not proved (file 13).

## 4. Plan for a proof
1. Write the flip and the swap as local lemmas: exact edges, exact free points, exact change of X. The change of X must be computed from a bounded neighbourhood.
2. Turn each into a condition: if the move would lower X, one of its free points is used. That vertex belongs to a further strand, and *that strand is new information* for the payments: it is the third strand that was missing in file 13, Section 7.
3. Run the payment program with these conditions. Because there is room, payments that are not sharp may be enough.
4. The moves in Lean: square moves are there (`lean/lattice/Lattice/Moves.lean`, `Shorten.lean`).
