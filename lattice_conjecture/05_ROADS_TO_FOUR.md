# Roads that are still open

"Slope 4" means Len >= 4 alpha - const. By the remark on connected sums the constant is then at most 8. The exact "+4" is a separate step.
Where a road says "idea", nothing has been checked.

## Road 0: repair 18/5 with a surcharge (not slope 4, but the cheapest progress)
In the cut-corner method 3 alpha <= (1/2 + T + F) L, with T + F per edge. The certified value is 1/3, apart from the half-edges next to vertical runs.
- To beat 29/9 one needs 1/2 + T + F < 27/29, so **T + F < 0.431 per edge. The repair may cost up to 0.097 per edge** and the theorem still improves.
- So do not look for perfect heights. Let conflicts at half-edges happen, repair each at cost 1, and bound their probability. Then put the charge into the word computation (`turn6.py`), because vertical runs are rare in the words that are worst for T + F.
- What does not work: treating each half-edge as a piece with its own window. It adds turning, and `enu` words then give only slope 3.
- To check: a half-edge has height h + 1/4 or h - 1/4, so it leaves its window for a quarter of the values of c; the repair needs heights that differ by less than 1; one strand above and one below may both be in conflict.

## Road 1: one good axis (Statement M)
Show that a shortest polygon has min(W_x, W_y, W_z) <= L/4 - 1.
- **For it:** true on all 249 stored polygons, equality only at the trefoil, so it would give the whole conjecture including the equality case. min W / L was at most 0.21 there, well below 1/4.
- **Why it may be easier than the sum:** our proofs always average the three axes and so assume all are equally bad.
- **Difficulty:** we have no argument that uses the best axis. Interleaved blocks may make all three axes bad in very long polygons.
- **First steps:** (a) search for polygons without a, b, -a with all three W near L/4 (`ann.cpp` in mode `min`; runs of 4 minutes at L = 60 and 100 stayed clearly below 1/4). (b) If an axis has few vertical edges, W is small on it. Try to bound W by a function of (E_x, E_y, E_z) and the corner types that is not symmetric.

## Road 2: fewer corners
6 alpha <= L + C is strong when C is small. Show that every knot has a shortest polygon with C <= rho L; the slope is 6/(1 + rho).
- **For it:** worst density in the data is 0.519 after a search; any rho below 0.862 improves the theorem.
- **Tool:** a corner flip keeps L. A staircase `enen` becomes `eenn` if the site is free, and saves two corners. A polygon where no flip saves corners is locally blocked: each staircase corner has another strand at the flip site. **Count those blocking strands** (idea).
- **Difficulty:** in a dense polygon most flips are blocked. **Update (`09_NEON_FINDINGS_AND_LEADS.md` §4):** parallel packed `enu` staircases fill $\mathbb{Z}^3$ with $C = L$, zero valid flips, zero `a,b,-a`, and zero empty-box shortcuts, proving that **no purely local corner-flip / packing argument** can give $\rho < 1$; any proof of $C \le \rho L$ must use global knottedness.
- **First step:** take the shortest polygon with least C and list the possible neighbourhoods of a run `e n e n`. Each blocked flip site is a vertex of P. Double counting may give a density below 0.862. Even 0.85 would be a new theorem.

## Road 3: pairs of strands
Cut corners, let strands choose directions, but charge each conflict to the **pair**.
- **For it:** T + F <= L/4 holds on all 249 polygons even with the simple fixed directions. The single-strand rule costs too much only because it assumes a bad neighbour everywhere.
- **Tool:** the certificate method of `allwords_v1.cpp`.
- **Difficulty:** the state must follow two strands, and a strand has a different neighbour above and below, so it may not be finite. First repair the half-edge gap.
- **First step:** one level apart, two strands sharing a path of at most 4 edges: compute the least joint cost for all pairs of words of length 6.

## Road 4: Rule 2, whole staircases
One direction for each monotone staircase: turning at most 0.2125 per edge up to period 10. In uniform layers conflicts cost at most 1/8.
- **Update (`09_NEON_FINDINGS_AND_LEADS.md` §1.A):** the previous worst word `enuwwdswuu` (`0.2125 L`) is now **forbidden** by the Empty-Box Shortcut Lemma ($k = 7$ Empty-Prism `enuwwds`). Re-test Rule 2 turning on the 856-state graph.
- **Difficulty:** 0.2125 + 0.125 > 0.25, so one must show that both cannot be large at one place.
- **First step:** extend the turning bound to all words with an automaton. That alone is a clean lemma.

## Road 5: a third bound
Halving and the axis bound are both weak at `dseendwssednwwsdennw`; body and axis views are both weak at `enuenu...`. A linear program finds the best mix of any bounds that are local.
Candidates: face diagonals; joining every third vertex; cutting only some corners; the lattice version of the ropelength argument with averaged curves.
- **First step:** compute the cost of each candidate at these two words before proving anything. If it is not below 0.3 per edge there, drop it.

## Road 6: do not use heights at all
Turn a shortest polygon directly into an arc presentation with at most L/4 - 1 pages. For example, project and use the grid diagram: vertical and horizontal segments of a diagram give pages.
- We did not work on this. The upper bound of Hong-No-Oh goes the other way: from an arc presentation with a pages to a lattice knot with about 3a sticks (see `08_LITERATURE.md`).
- alpha counts sticks in a grid diagram, while L counts edges. The number of sticks of P is C. A bound of alpha by C alone would be interesting too: 6 alpha <= L + C is not of this kind.

## The "+4"
Needed after slope 4, or together with it. Facts:
- 6 alpha + 6 <= L + C has equality at 3_1 and 9_40, so a proof must be exact at two quite different polygons. Their words are in `data/min_L_plus_C.txt`. Study what their optimal heights have in common.
- It cannot be found axis by axis for all polygons, but the example against it is an unknot. For knotted P each axis may still have a slack of 1 (then 3 alpha + 3 <= (L + C)/2). **Unchecked: compute min over the four choices of heights, not the mean, for knotted polygons.**
- Natural source of the constant: the top and bottom levels of P, where a joint has no strand above it. Each of the 6 extreme planes of P would have to save 1 in L + C (idea).

## New leads from Neon (`09_NEON_FINDINGS_AND_LEADS.md`)
- **Empty-Box Shortcut Lemma (`PROVED`):** forbids `enuws` ($k=5$, Lemma 7) and 12/14 chord-1 words at $k=7$; collapses clamped cut-corners turning to $1/4$ (slope 4) and kills historical coil, Rule 2, and halving+axis (`dseendwssednwwsdennw`) blockers.
- **Lead 1 (Pure 4-Angle Distance-1 Corner Cutting):** cuts `a,a,b,b` corners at distance 1, flattening `nnee` with only 4 angles (zero $\Delta k \ge 2$ conflicts; slopes 4.13–4.60 on 10/11 hard knots even at full conflict cost 1.0).
- **Lead 2 (2D Horizontal $m=4$ Moving Average, $z \in \mathbb{Z}$ exact):** preserves $\Delta z \in \mathbb{Z}_{\ge 1}$, hits `slope_T = 4.124` unclamped on 856 states, and `4.17–4.65` total on all 11 hard knots.
- **Lead 3 (Decoupled $H_+ \ne H_-$ & Dual Max-Flow):** beats Jensen's $|t|$ barrier; hits exact $\alpha(K)$ on all 3 axes for 10 hard knots and stays $\le 0.167 L$ on dense $4\times 4\times 4$ weaves.
- **Five out-of-the-box ideas (`IDEA`):** monotone Legendrian front projections, density-adaptive height warping $\Delta_z$, dual max-flow / cycle-girth coupling all 3 axes, $S^2$-averaged ropelength charged against $L^1$ length $L$, and direct polyhedral open-book / grid-diagram compression. See `09_NEON_FINDINGS_AND_LEADS.md` §3 for 15-minute Python stress-tests.
