> Kept for reference. The paper and `scripts/` named below are on branch `research/handoff`; paths to `../tophyp` do not exist here.

# Plan: finish the Lean proof that R(K) >= 2.7 (Cr(K) + 2) for non-split alternating links

**Finished.** `ropelength_ge_of_alternating` in `Smooth.lean` is the statement of the paper, with only published theorems as hypotheses; see `README.md`. The rest of this file is a record. Still open: a review of the definitions and hypotheses by an expert.

Written for an agent that starts without any context. Read this file, then `README.md`, then `../../ropelength/ropelength.tex` (the paper, 11 pages).

## 0. Ground rules
- **Target.** For every non-split alternating link type K, every link of type K and thickness at least 1 (rope radius 1) has total length at least 2.7 (Cr(K) + 2).
- **What may be assumed** (user's decision): standard definitions of knot theory, and results from other papers, each with a full reference. So a published theorem may be an `axiom` or a hypothesis.
- **What may not be assumed:** steps of our own paper (Lemmas 3.1 to 6.1). If one is still open, keep it as a named hypothesis of the final theorem and list it in the README. Never call it "from the literature".
- No Lean theorem about Len(3_1) (user's decision; it belongs to another paper in this repository).
- No `sorry`, `native_decide` or `unsafe`. Run `python3 scripts/check_forbidden.py` from the repository root, and end with `#print axioms`.
- Put all axioms into one file, `Axioms.lean`, with reference and page or theorem number, and a note who checked the wording against the source. State them for general links, never for "our" link. A false axiom makes everything provable, so test each on an example (unknot, Hopf link).
- Branch `claude/focused-fermi-9ecopy`. No pull request unless the user asks.

## 1. Setup
Lean 4.25.0, Mathlib v4.25.0. `lake build` in this folder. `.lake/` is not in git; `lake exe cache get` needs a host that was not reachable in the first container, so Mathlib may have to be built from source, which takes hours.
If `../tophyp/.lake/packages` exists, make `.lake/packages` a link to it. The first build after a restart is slow (cold disk), later ones take seconds.

## 2. Done (no `sorry`, only the standard axioms)
| File | Content | Paper |
|---|---|---|
| `Arc.lean` | `arc_monotone`, `two_le_chord` | Lemma 3.1 for one arc |
| `Thick.lean` | `ThickLink` (definition), `arc_up`, `two_pi_le`, `two_le_of_ne`, `near`, `width` | Lemmas 3.1, 3.2, 3.3 for links |
| `Discs.lean` | `IsShort`, `disc`, `disc_inter_link`, `disc_inter_disc` | Lemma 3.4 |
| `Window.lean` | `H`, `H_mem`, `H_lt`, `sign_joint`, `mean_joint`, `le_sum_max` | Lemmas 4.2 (order), 4.3 (signs), 4.4 |
| `Constant.lean` | `ropeConst`, `ropeConst_lt` | Lemma 6.1 |
| `Main.lean` | last deduction from the assumption `hmean` | end of Section 6 |
| `Straight.lean` | B1 `exists_choice`; B3 `free_free`, `free_chord`, `chord_chord` | Section 3 |
| `Finite.lean`, `Generic.lean` | A6 `exists_listing`; A5 `ae_generic` (need C^2 for A5) | Section 3 |
| `Turning.lean` | A2 `turning`, `abs_arg_le`; A4 `max_abs_integral_le` | Section 5 |
| `Mean.lean`, `ViewMean.lean` | A1, A3 and E2: `alternating_le_length` follows from `ViewInequality` for C^2 links | Section 6 |

**The open assumption is now exactly `ThickLink.TwistBound` in `Reduce.lean`.** All of Block A and all of the analysis of E1 are done.

**Done since this plan was written:** A1 to A6, B1, B3 (and B2 is a definition away). **Open:** B4, Block C, Block D, E1. The description of Block A below is kept for reference.

**A simplification for C5, not yet checked:** cite the textbook fact that the linking numbers of two framings differ by the winding number of one relative to the other (Geiges, *An Introduction to Contact Topology*; Rolfsen, *Knots and Links*), and take the Gauss integral as the definition of the linking number. Then compare the contact framing with the horizontal normal of the projection: the winding is the sum of the changes of h - theta, and the writhe does not enter.

**D1 is drafted in `Defs.lean`** (needs review: test it on the unknot, `arcIndex = 2`, and the Hopf link, `arcIndex = 4`). The goal is now `TopologicalStep`. To prove it, add the other published facts (Dynnikov-Prasolov, linking number facts) as hypotheses of type `Prop`, not as `axiom`.

## 3. A shorter route than the paper: no polygon
The paper replaces the curve by a polygon (Lemma 4.1) and then lets the steps go to 0 (Section 5). **For Lean do not do this.** Keep the smooth projection and change only the heights. This idea has been checked on paper and the averaging formula numerically; the referee has not seen it.

Let g be the straightened curve, z its height, theta a continuous choice of the direction of its projection in half-turns on each smooth part, kappa = mu z.
1. Choose finitely many division points s_0 < s_1 < ... on each component, including both ends of each vertical segment.
2. For c in [0,1) put h_k = `H (theta s_k) (kappa s_k) c`. On [s_k, s_{k+1}) use the height h(s) = h_k + theta(s) - theta(s_k). Then h(s) - theta(s) is an integer, so this piece is Legendrian in xi_R: its tangent lies in the span of d_z and the horizontal direction theta(s).
   For xi_L use `H (-theta s_k) (kappa s_k) c` and h(s) = h_k - (theta(s) - theta(s_k)).
3. At s_{k+1} insert a vertical segment. Its height change, minus the turn there (0 inside a smooth part), is the integer X_k = h_{k+1} - h_k - (theta(s_{k+1}) - theta(s_k)). At a straightened arc the turn t lies in (-1,1).
4. Along the smooth pieces the contact framing and the vertical framing agree. So only the X_k count, and `le_sum_max` gives, with **no error term**,
   alpha <= sum_k max(|kappa_{k+1} - kappa_k|, |theta_{k+1} - theta_k|). `mean_joint` has no condition on the size of the turn, so the steps need not be small for this.
5. For smooth parts the sum is at most the integral of max(mu |z'|, |theta'|), because max is a norm.
6. Order at crossings: if z and theta vary by at most eta on each piece, the strands at a crossing have kappa-distance at least 2 mu - O(eta) at the division points, and heights move by at most eta. So mu slightly above 1/2 works. At the end let mu -> 1/2 in an inequality between real numbers. This is the only limit.

### 3a. Why `TwistBound` holds (written by the author of the plan; not reviewed by anyone else)
Fix a generic direction, mu > 1/2, the chosen arcs and the straightened curve g'. Take a division that contains both ends of each vertical segment, has no crossing at a division point, and is so fine that theta varies by less than eps on every interval that is not an arc.
1. **The lift.** Over the projection of g', give the interval [s_k, s_{k+1}) the height h(s) = h_k + theta(s) - theta(s_k). Then h - theta is an integer, so the piece is Legendrian in xi_R. At s_{k+1} join h(s_{k+1}-) to h_{k+1} by a vertical segment of height D. On a smooth joint D = h_{k+1} - h_k - (change of theta) is an integer X_k. At an arc, D = h_{k+1} - h_k and X_k = D - t_k, where t_k is the turn of the projection.
2. **Smoothness.** The projection is smooth away from arcs, and the vertical segments are Legendrian. So the lift is piecewise smooth and Legendrian, which Dynnikov and Prasolov allow. At an arc with D = 0 the number X_k = -t_k is an integer with |t_k| < 1, so t_k = 0 and there is no corner.
3. **Same type.** At a crossing the strands of g' differ in height by at least 2 (B3), so their pressed heights at the nearby division points differ by at least 2 mu - O(eps). The lifted heights differ from the window values by at most eps, and the windows have length 1. So for eps small against 2 mu - 1 the lift keeps the order of g'. The lift and g' have the same diagram.
4. **Framings.** Along the pieces in step 1 the contact framing turns with the projected direction, so it does not turn against the horizontal normal of the projection. Across a joint it turns by X_k half-turns. Both lifts have the same diagram, so the linking numbers of the horizontal normals agree, and f_R - f_L is half the sum of the |X_k| of the two lifts. The sign is `sign_joint`, which needs |t_k| < 1: at a smooth joint t_k = 0 in this count.
5. Dynnikov-Prasolov with the reflection gives alpha <= f_R - f_L. This is `TwistBound`.

Note for step 4: in `twists` the term at a smooth joint is |h_{k+1} - h_k - turn|, where turn is the total turning on the interval, so it equals |X_k|. Its size may be large; `sign_joint` is then applied to D = X_k and t = 0.

## 4. Lemma network
Each item: statement, how to prove it, what it needs. Difficulty: E easy, M medium, H hard or with design choices.

### Block A. Analysis, independent of topology. Start here; A1 to A5 can be done in parallel.
- **A1 (M) Mean over directions.** For orthonormal T, B in E3 = `EuclideanSpace ℝ (Fin 3)` and 0 <= k <= 1, the integral over the unit ball of max(|<T,w>|/(2|w|), k |<B,w>| |w| / (pi (|w|^2 - <T,w>^2))) is at most `ropeConst` times the volume of the ball.
  Use the ball, not the sphere: the integrand depends only on w/|w|, and "for almost all w" is simpler. Rotate so that T = e3, B = e1 (`LinearIsometryEquiv` preserves volume), split E3 as R^2 x R, use polar coordinates in the plane and again in the (r,z)-half-plane. The substitution a = sin t is already built into `ropeConst`. k <= 1 by monotonicity.
- **A2 (E/M) Turning.** For a C^1 curve u : [a,b] -> C without zeros put Theta = integral of Im(conj(u) u')/|u|^2. Then u(b) = (|u(b)|/|u(a)|) exp(i Theta) u(a) (differentiate the quotient). This gives theta = Theta/pi + const, and |arg(u(b)/u(a))| <= |Theta|. (Mathlib v4.25.0 has no triangle inequality for angles, only a `proof_wanted`. This way avoids it.)
- **A3 (E) Formula for theta'.** For u = projection of T along w: Im(conj(u) u')/|u|^2 = <T x T', v>/(1 - <T,v>^2), v = w/|w|. Use an orthonormal basis (e1, e2, v) of the right orientation. T x T' = k B with k <= 1.
- **A4 (E) Norm inequality.** max(|int f|, |int g|) <= int max(|f|,|g|) on an interval. Consequence: the cost of the joint at a straightened arc is at most the integral over the arc, with A2 for the turn.
- **A5 (M) Generic directions.** For almost every w: (i) T_i(s) is not parallel to w; (ii) if g_j(s') - g_i(s) = lambda w with lambda != 0, then T_i(s), T_j(s'), w are linearly independent.
  Both say that w is not a critical value of a C^1 map R^3 -> R^3, by `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`. For (ii) use (s,s',lambda) -> lambda (g_j(s') - g_i(s)). For (i) use (s,lambda,x) -> lambda T_i(s).
- **A6 (M) Finitely many double pairs.** From A5: double pairs are isolated, and none are near the diagonal. By compactness there are finitely many modulo periods.

**Regularity.** A2, A3 and A5(i) are easy if T is C^1, that is, g is C^2. First prove the theorem for C^2 links, by adding `ContDiff ℝ 1 (T i)` as a hypothesis, and define ropelength with C^2 curves. State this openly: it is the paper's theorem for a smaller class of curves. Later remove it: T is 1-Lipschitz by (T1), so it is differentiable almost everywhere (`LipschitzWith.ae_differentiableAt_real`), but then A2 needs absolute continuity.

### Block B. Straightening (Section 3 of the paper). Needs `Discs.lean`, A5, A6.
- **B1 (M) Choice of arcs.** From the finite set of short double pairs choose arcs A_1..A_r such that two of them meet at most in end points (this is `hend` of `disc_inter_disc`), and every short pair is chosen or has an end inside a chosen arc. Strong induction on the size of the list, taking an arc of greatest length in the list: simpler than "maximal for inclusion" and enough.
- **B2 (E) The straightened link** g': replace each chosen arc by the linear path between its ends. It is continuous, piecewise C^1 and injective modulo periods, by `disc_inter_link` and `disc_inter_disc`.
- **B3 (M) Distances.** Two points of g' on one vertical line that are not on a common vertical segment have distance at least 2. Follow the set E in the proof of Lemma 3.5.
- **B4 (H) Isotopy.** g and g' are ambient isotopic. For one arc, at each height z the disc is a horizontal segment from a(z) to the vertical line. Two ways:
  (a) build the isotopy: x -> x + tau phi(x) (p(z) - a(z)) with a cut-off phi, and show that it is injective; or
  (b) cite: replacing an arc by another arc across an embedded disc that meets the link only in the first arc is an isotopy. Find a precise textbook statement for smooth or tame links before using it. (b) is recommended for a first version.

### Block C. Legendrian lifts. Needs A2, B2, B3 and Section 3 above.
- **C1 (E) Fine division.** Given eta, division points as in Section 3, no crossing at a division point.
- **C2 (E) Order.** At each crossing of the projection of g' the lifts keep the order of g'. Use `H_mem` with B3. `H_lt` is the case without variation.
- **C3 (M) Type.** Two links with the same projection and the same order at all crossings are isotopic: (1 - tau) z + tau h never makes two strands meet. For an ambient isotopy use the isotopy extension theorem (cited), or cite that a diagram determines the link type.
- **C4 (E) Legendrian.** The lifts are piecewise smooth and tangent to xi_R, xi_L. Dynnikov and Prasolov allow piecewise smooth Legendrian links (Section 2.1, after Definition 3), so no smoothing has to be constructed.
- **C5 (H) Framing count.** f_R - f_L = (1/2) sum (|X_k in xi_R| + |X_k in xi_L|), with f the linking number of the contact framing. The sign lemma is `sign_joint`. This is the hardest item; see Section 6.

### Block D. Literature (`Axioms.lean`)
- **D1 Definitions:** link in R^3, oriented ambient isotopy, mirror image, diagram, crossing number, alternating, split, arc index, contact structure, Legendrian, linking number, Thurston-Bennequin number. Prefer predicates and infima over concrete data. None of these is in Mathlib v4.25.0.
- **D2 Dynnikov-Prasolov:** TB(K) + TB(mK) = -alpha(K). arXiv:1206.0898v2, equation (2), Corollary 3; stated there for links. Their contact form is x dy + dz, ours is ker(sin(pi z) dx + cos(pi z) dy); the map between them is in Lemma 2.1 of the paper. Their contact planes contain d_x, not the vertical direction of our projection.
- **D3 Morton-Beltrami:** alpha(K) >= (a-breadth of the Kauffman polynomial) + 2 for all links. Math. Proc. Cambridge Philos. Soc. 123 (1998), 41-48.
- **D4 Cromwell; Thistlethwaite:** Cr(K) <= a-breadth for alternating links. References in the README. To avoid defining the Kauffman polynomial, D3 and D4 may be stated together: alpha(K) >= Cr(K) + 2 for non-split alternating links, citing all of them.
  D3 and D4 were seen only as quoted in arXiv:1704.01787, Propositions 2.1 and 2.2. **Somebody must check the originals.**
- **D5 (M)** Corollary 2.3 of the paper from D2: alpha(K) <= f_R - f_L. Needs Lemma 2.1 (contactomorphism and reflection).

### Block E. Assembly
- **E1** View inequality (Theorem 1.3): for almost every w, alpha(K) <= integral of max(|z'|/2, |theta'|). From B, C, D5, `le_sum_max`, A2, A4, and mu -> 1/2.
- **E2** Mean: integrate E1 over the unit ball, exchange the integrals (Tonelli, the function is not negative), use A1 and A3. Result: alpha(K) <= `ropeConst` * L. This is `hmean` of `Main.lean`.
- **E3** Final theorem: E2, D3/D4 and `ropelength_alternating`, with `S` the set of lengths of thick links of type K. Decide how to state it if no thick link of the type exists (`sInf ∅ = 0`): state the bound for every thick link, without an infimum.

```
A5 -> A6 -> B1 -> B2 -> B3 ---> C2 ---> C3 --+
Thick, Discs --^    `-> B4 ------------------+-> E1 -> E2 -> E3
A2 ------------------> C1 -> C4 -> C5 -> D5 -+    ^     ^
A4 ---------------------------------------------- '     |
Window (le_sum_max) -----------------------------'      |
A1, A3 ------------------------------------------------'
D2 -> D5       D3, D4 -> E3       Constant, Main -> E3
```

## 5. Suggested order and milestones
1. **M1: A1 + A3 + E2.** Then `hmean` is replaced by the view inequality E1 as the only assumption of our own. Best value for the effort.
2. **M2: A2, A4, A5, A6, B1, B2, B3.** All geometry of the rope is done. The rest is topology.
3. **M3: D1 and Axioms.lean, C1 to C4.** Get D1 reviewed by a person before building on it.
4. **M4: C5, D5, B4.** Then E1, and the final theorem.
Update the README and commit after each milestone. After M1 to M3 the open assumptions must still be visible in the final statement.

## 6. Main risks
- **C5.** Computing a linking number in Lean from scratch is hard. Options:
  (a) define the linking number by signed crossings of a regular projection and cite that it does not depend on the projection. Vertical segments are not regular for our projection, so tilt them slightly, as in the arc h_eps of the proof of Lemma 4.3;
  (b) define it by the Gauss integral and prove that it does not change under a homotopy of disjoint pairs;
  (c) only the difference f_R - f_L is needed, and both lifts have the same projection. Compare both framings with the vertical framing along the height homotopy of C3. Then the writhe does not appear, and what is left is a count of half-twists along vertical segments. Try (c) first, with a cited fact on how the linking number of a framing changes under a relative twist.
- **Orientation.** For links TB depends on the orientation, although alpha does not. Isotopies must keep orientations; use isotopies that carry one parametrisation to the other.
- **Signs.** xi_R is negative and xi_L positive for dx dy dz. An independent numerical test found f = w ± (1/2) sum|X| in 168 of 168 cases for the version with polygons.
- **`ThickLink` is not shown to be inhabited.** Add an example, such as a round circle of radius 1 and the Hopf link of two circles of radius 2, so that nothing is proved about an empty class.
- **The shortcut of Section 3 is new.** If a gap appears, use the polygon of the paper (Lemma 4.1 and Section 5).

## Update: step 1 is done

`Ropelength/Divide.lean` proves `ThickLink.exists_division`: for any `Choice v C` and `ε > 0` there is a `Division` whose intervals are the chosen arcs and free intervals of length at most `ε` (`Division.Good`). It is not yet used in `link_lemma`; `TopologicalStep` is unchanged and unproved.
