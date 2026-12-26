# The conjecture and the evidence

## 1. Statement
A lattice polygon is a simple closed polygon in the cubic lattice with unit edges. Its length L is its number of edges. A *corner* is a vertex where the direction changes; C is the number of corners.
Len(K) is the least L over all polygons of type K. alpha(K) is the least number of half-planes in an arc presentation of K; it equals the grid index.

Conjecture: Len(K) >= 4 alpha(K) + 4 for nontrivial K, equality only for 3_1 (24 = 4*5 + 4).

It was first noticed in November 2026 as the lower envelope of the table of 801 knots (`finer_research/README.md`, Section 4.1, on branch `finer_research`).

## 2. Which cases are settled
To settle arc index a one must show that no knot with that arc index has a polygon with at most 4a + 4 edges (at most 4a + 2 for the trefoil). So an exhaustive search up to length n settles all a with 4a + 4 <= n.

| alpha | needed: no such knot with L <= | Status |
|---|---|---|
| 5 (3_1) | 22 | known: Len(3_1) = 24, Diao 1993 |
| 6 (4_1) | 28 | known: Len(4_1) = 30, Scharein et al. 2009 |
| 7 (5_1, 5_2, 8_19) | 32 | follows from the search up to 38 below |
| 8 | 36 | follows from the search up to 38 |
| 9 | 40 | follows from the search up to 40 |
| 10 | 44 | prime knots: a C++ search at 44 found no new types except 7_1, 7_3, 7_4, 7_7, 8_20, none of arc index 10. Composite knots are not covered |
| 11 | 48 | open. Searches at 46 and 48 were aimed at a list of prime knots, not at a full list of types |

Sources in this repository (computer results of the project, not checked again for this handoff):
- Up to 38: "Every knot type other than 0_1, 3_1, 4_1, 5_1, 5_2 has Len >= 40", prime or composite. `research/exact/PROOF.md`, Section 7, branch `main`.
- At 40: the types with Len = 40 are exactly 6_1, 6_2, 6_3 and the two sums of two trefoils (all of arc index 8); every other type has Len >= 42. `research/exact/HANDOFF.md`, section "000", branch `claude/great-einstein-snvnnb`.
- At 44: `research/exact/DMON_RESULTS.md`, branch `claude/dmon-experiments`. It is stated there as conditional on completeness of the search.
- The newest account, with 37 prime knots and a Lean-checked search program, is `research/exact/paper/lengths.tex`, branch `claude/paper-37`. Its computation was **not complete** on 24 December 2026 and it states its bounds conditionally.

These branches move quickly. Read their current state before you rely on a row.

An older message of this project says that alpha = 8 is the first open case. That used only published lengths and is out of date.

## 3. The table
`experiments/inv.csv`: 801 prime knots with at most 11 crossings. 249 lengths come from the literature, 552 from this project's annealing. Except where Section 2 applies, they are upper bounds for Len.

| alpha | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|
| knots | 1 | 1 | 3 | 8 | 26 | 96 | 176 | 123 | 367 |
| least known L | 24 | 30 | 34 | 40 | 44 | 48 | 54 | 58 | 64 |
| 4 alpha + 4 | 24 | 28 | 32 | 36 | 40 | 44 | 48 | 52 | 56 |
| least L - 4 alpha | 4 | 6 | 6 | 8 | 8 | 8 | 10 | 10 | 12 |

Two families of best known lengths grow by exactly 10 when alpha grows by 2, that is with slope 5:
- torus knots T(2,n): 24, 34, 44, 54, 64 for alpha = 5, 7, 9, 11, 13;
- twist knots: 30, 40, 50, 60 (4_1, 6_1, 8_1, 10_1) and 36, 46, 56, 66 (5_2, 7_2, 9_2, K11a247).

**So the data suggest that the slope 4 is not reached by simple families.** No family with slope below 5 is known to us. Finding one, or explaining why none exists, would be progress (problem C10).

A least squares fit gives L = 2.80 alpha + 2.54 c + 2.2 on the 249 literature values, c = crossing number, error 1.24. For alternating knots alpha = c + 2, so the fit has slope about 5.3 there.

## 4. Sharper statements that imply the conjecture
Let P be a polygon of type K. For each axis let W be the least cost of heights (definition in `02_METHOD_AND_PROOFS.md`, Section 3). It is proved that alpha(K) <= W for every axis.

| Name | Statement | Evidence | Implies |
|---|---|---|---|
| **M** (one axis) | some shortest polygon has min(W_x, W_y, W_z) <= L/4 - 1 | true for all 249 stored polygons; equality only at 3_1 | the inequality at once |
| **S** (sum) | some shortest polygon has W_x + W_y + W_z <= 3L/4 - 3 | true for all 249; equality only at 3_1 | M |
| **A** | 6 alpha + 6 <= L + C for all polygons of nontrivial knots | no violation on 249 knots, also when L may grow; equality at 3_1 (24 + 12) and 9_40 (54 + 18) | together with B, the inequality |
| **B** | some shortest polygon has C <= L/2 | reached for 245 of 249 knots | see A |

Numbers behind M and S (`data/W_table.csv`, linear programs in floating point, all values were half-integers):
- min W = alpha for 218 of the 249, alpha + 1 for 30, alpha + 2 for one. **So optimal heights give almost exactly the arc index on these polygons.** (An older remark in the notes says 219; that run left out one type of constraint.)
- Greatest min W / L: 0.2097 (10_64). Greatest W / L on any single axis: 0.25 (8_12). Slope 4 needs 0.25.
- Values nearest to equality in M: 3_1 (0), 4_1 and 5_1 (1/2), then 5_2, 6_1, 6_2, 6_3, 7_1 and others (1).

M and S are false for some unknots, for example the unit square. A proof must use that K is nontrivial or that P is shortest.

## 5. Two remarks that save work
**Additive constants, and the reach of connected sums.** Suppose Len(K) >= 4 alpha(K) - c for all nontrivial K, with any constant c. Apply it to the sum nK of n copies of K. Then alpha(nK) = n alpha(K) - 2(n - 1) (Cromwell), and Len(nK) <= n Len(K), because Len is subadditive under connected sum (Janse van Rensburg-Promislow 1995, Lemma 1). So n Len(K) >= 4 n alpha(K) - 8(n - 1) - c, and n -> infinity gives **Len(K) >= 4 alpha(K) - 8**.
So in a proof of slope 4 you may ignore any additive constant until the end, and you lose at most 8. *Label: short argument from two published facts. We know both from secondary sources, so look them up before you use it.*
It cannot give the "+4": for that, each summand would have to save 12 edges, so that Len(nK) grows by at most Len(K) - 12 per summand. For the trefoil the best known lengths are 24 + 16(n - 1) for n <= 6 summands, so a join saves 8.

**Corner density decides the slope.** From 6 alpha <= L + C: if some shortest polygon has C <= rho L, then Len >= 6/(1 + rho) alpha.

| rho | 0.5 | 0.56 | 0.6 | 2/3 | 0.75 | 25/29 = 0.862 |
|---|---|---|---|---|---|---|
| slope | 4 | 3.85 | 3.75 | 3.6 | 3.43 | 3.222 |

Above 25/29 the second bound 72 alpha <= 37 L - 17 C takes over, so 29/9 holds always. The worst case for our proof has corner density 0.862, but in the data the greatest density is 0.577 for a stored polygon (9_49) and 0.519 after a search for polygons with few corners (9_1, 28 of 54). **Any proof that every knot has a shortest polygon of density below 0.862 improves the theorem at once** (problem C4).
