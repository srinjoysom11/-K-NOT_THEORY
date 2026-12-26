# Literature round, 2026-12-25

Searched: arXiv (19 queries), Crossref, web. Labels: **used** = the part named here was read; **abstract** = only the abstract was read; **not read** = found, text not opened or not free. PDFs are not stored here because of copyright.

## 1. What the search says about our result
We found **no published lower bound for the lattice length by the arc index**. Known are upper bounds in this direction (Hong, Kim, No, Oh, arXiv 1411.1845 and 1411.1849) and lower bounds of other kinds (Section 4). That a search finds nothing does not prove that nothing exists: check the papers marked "not read" before claiming that the result is new.

## 2. Ideas we can use now
**A. Take the best shortest polygon** (Chhabra, Som, *The knot 5_2 needs 36 steps on the cubic lattice*, arXiv 2612.27837; **used**: the list of their conditions, not the proofs). They choose one special shortest polygon and get more local conditions (their corner lemma, DMON7).
For us: among all shortest polygons take one with the least cost X. Then no flip that keeps the length may lower X.
*Tested* on the three pinwheel packings of file 13 (`corridors/pinwheel/equal_flips.py`):

| Packing | Allowed X | X | Least X after flips of equal length |
|---|---|---|---|
| A, 4x4x4, 44 edges | 11 | 12 | 12 (it has no such flips) |
| B, 4x4x8, 88 edges | 22 | 24 | 24 (it has no such flips) |
| C, 4x4x8, 92 edges | 23 | 24 | **23** |

C is the packing for which shortening needed a box of 5x5x5. So this idea removes the case that was hard before, and A and B get shorter in 6 moves. Three packings are a small test.

**B. Discharging found by a computer** (Stolee, *Automated Discharging Arguments for Density Problems in Grids*, arXiv 1409.5922; **used**: Sections 2 and 3 and the start of 4). Density bounds in plane grids: every local configuration of forbidden patterns gives a row of a linear program, and the unknowns are the amounts of charge that nearby objects exchange. This is our payment method with two differences we should copy:
- a payment depends on the *whole neighbourhood*, the other strands included, not only on the word of the strand that pays;
- forbidden patterns (for us: shortening patterns) simply delete rows.
His grids are plane and have two states per site, ours have three dimensions and 16 states, so the number of rows is the difficulty.

**C. Adequate links** (del Valle Vilchez, Lowrance, *On the arc index and Turaev genus of a link*, arXiv 2509.21274; **used**: Theorem 1.2, Proposition 3.1). For a non-split adequate link, alpha = c + 2 - 2 g_T, with the Turaev genus g_T; g_T = 0 for alternating links. With our theorem R >= 2.7 alpha for all links (`ropelength/ropelength.tex` (branch `research/handoff`)) this gives at once

R(K) >= 2.7 (Cr(K) + 2 - 2 g_T(K)) for every non-split adequate link K,

and in the lattice Len(K) >= (34/9)(Cr(K) + 2 - 2 g_T(K)) for non-split adequate knots, as far as 34/9 is proved. Not in the paper yet. Their paper is a preprint; check its proof before relying on it.

## 3. Moves and shortening
- Anan'in, Grishkov, Korshunov, *A note on lattice knots*, arXiv 2409.10691 (**abstract**): one type of local switch is enough for isotopy of lattice knots.
- Janse van Rensburg, Whittington, *The BFACF algorithm and knotted polygons*, 1991, doi 10.1088/0305-4470/24/23/021 (**not read**): the moves we use connect all polygons of a knot type.
- Janse van Rensburg, Rechnitzer, *BFACF-style algorithms ...*, arXiv 1011.3847 (**not read**).
- Ozawa, *Merge Trees of Length-Filtered Lattice Knot Spaces*, arXiv 2605.25322 (**not read**; only a search summary): how much longer a polygon must get before it can get shorter. This is our "barrier".
- Hsueh, *Monotone simplification of grid diagrams*, arXiv 2612.09626, and Christian, Rea, Stark, arXiv 2611.33834 (**abstract**): when grid diagrams get smaller without first getting larger.

## 4. Lengths of lattice knots and ropelength
- Diao 1993, doi 10.1142/S0218216593000234, and 1994, doi 10.1007/BF02188227 (**not read**): 24 edges for the trefoil.
- Scharein, Ishihara, Arsuaga, Diao, Shimokawa, Vazquez 2009, doi 10.1088/1751-8113/42/47/475006 (**not read**): 30 for 4_1 and 34 for 5_1.
- Diao, Ernst, *The complexity of lattice knots*, 1998, doi 10.1016/S0166-8641(97)00178-8 (**not read, important**: lower bounds for the lattice length).
- Diao, *The lower bounds of the lengths of thick knots*, 2003, doi 10.1142/S0218216503002275 (**not read**).
- Diao, *Braid Index Bounds Ropelength From Below*, arXiv 1901.10663, and *The ropelength conjecture of alternating knots*, arXiv 2208.00123 (**abstract**; cited in our ropelength paper).
- Janse van Rensburg, Promislow, *Minimal knots in the cubic lattice*, 1995, doi 10.1142/S0218216595000065 (**not read**).
- Adams et al., *Stick index of knots and links in the cubic lattice*, arXiv 1205.5256 (**not read**).

## 5. Wanted
1. Diao and Ernst 1998: https://doi.org/10.1016/S0166-8641(97)00178-8
2. Janse van Rensburg and Whittington 1991: https://doi.org/10.1088/0305-4470/24/23/021
3. Diao 1993: https://doi.org/10.1142/S0218216593000234
