# DELTA->R: a Delta-move between generic polygons changes the signed Gauss code by R-moves

Design for the Lean proof (1 Dec 2026). Read with `PHASE3_PLAN.md`, `TOPHYP_PLAN.md`,
`Lean42/Gauss.lean`, `Lean42/PolyGauss.lean`, `Lean42/Delta.lean`.

Notation used throughout. The projection direction is `(α, β)` (called `a b` in `PolyGauss.lean`;
renamed here because `a, b` are the end points of the moving edge). `π p = prj α β p ∈ Q²`. For points
or vectors `u, v ∈ Q²`, `det(u, v) = u.1 v.2 - u.2 v.1`. For an edge `e = (e.1, e.2)`,
`d_e = π e.2 - π e.1` (the drawn direction) and `e(τ) = e.1 + τ (e.2 - e.1)`.
The Delta-move is the one of `Delta.lean`: `P = a :: b :: Rest`, `P' = a :: c :: b :: Rest`,
`Simple P`, `Simple P'`, `tri a b c ∩ pset P = seg a b`. The last vertex of `Rest` is called `p` and the
first is called `q`; so the edges of `P` are `(a,b), (b,q), ..., (p,a)`, the moving edge comes first, and
the edges adjacent to it are `(b,q)` (second) and `(p,a)` (last). `E` denotes the edges of `P` other than
`(a,b)`: they are the same in `P`, `P'` and every intermediate polygon below.

---------------------------------------------------------------------------------------------------

## 1. Summary of the recommended route

**The route: a fan from a generic point `b*` of the old edge, close to `b`.**

1. *Bisect.* Insert a vertex `b*` on the old edge, `b* = a + s*(b - a)`, with `s*` a rational close to 1
   chosen outside finitely many explicit roots of degree-1 polynomials (section 2.8). The code only
   changes by a renaming (lemma S/V).
2. *Fan.* Choose rational points `a = z_0, z_1, ..., z_M = c, ..., z_N = b` on the path `a -> c -> b`
   (the two new sides of the triangle). The fan triangles `t_k = (z_k, b*, z_{k+1})` cover the triangle
   `abc`. The intermediate polygons are
   `P_k = a :: z_1 :: ... :: z_k :: b* :: b :: Rest`  (k = 0..N-1).
   Step `k` (`P_k -> P_{k+1}`, k = 0..N-2) replaces the edge `(z_k, b*)` by `(z_k, z_{k+1}), (z_{k+1}, b*)`:
   the ray from `b*` turns across one fan triangle. The last step (k = N-1) removes `b*`:
   `(z_{N-1}, b*), (b*, b)` becomes `(z_{N-1}, b)`.
3. *Merge.* Remove the collinear vertices `z_j` (`j ≠ 0, M, N`) one at a time: renamings (lemma S/V).

Why this fan. The pivot of the fan is `b*`, a point we choose, not the given apex `c`. So obstruction (1)
(features collinear with the apex for every direction) disappears: `b*` is chosen off the finitely many
lines through two features. The points `z_k` are chosen so that every open boundary interval
`(z_k, z_{k+1})` contains **at most one critical point**: a crossing of a strand with the new sides, or the
point where the ray from `b*` through a feature leaves the triangle. Then each fan triangle contains at
most one *active* object; every other strand crosses it from the old ray to the new ray and only gets
renamed. Obstruction (2) (the edges `(p,a)` and `(b,q)` adjacent to the moving edge) is confined to the
first and the last fan triangle, where it gives exactly one R1 move each, or nothing.

**The case list (section 3) has 10 entries**: S/V (renaming), A0 (renaming), A1s (renaming), A1r (R2),
FBR (renaming), FBB (R2), FRR (R2), FX (R3), C-first (R1), C-last (R1). Over/under, orientation of the
strands and the orientation of the triangle are parameters inside one case, never new cases: over/under is
a single Boolean per strand (Lemma H), signs come from one identity (the Sign Lemma), and R3 has one
geometric configuration with three height patterns.

**Extra genericity of the Delta-triangle needed: none**, beyond `P` and `P'` generic for `(α, β)`. If the
drawn triangle is degenerate (`det(π b - π a, π c - π a) = 0`), the move is a bisection or a "vertical"
move and lemma S/V applies. Every other genericity is produced by the choice of `s*` and the `z_k`. This
means that with the chain-wide direction of `TOPHYP_PLAN.md` section 3, each Delta-move of an `Equiv` chain
satisfies the hypotheses of DELTA->R directly, and no perturbation of intermediate polygons is needed.

**Key facts the proof rests on.**
* Lemma H (section 2.4): an edge of `E` that does not meet the closed 3D triangle `T = abc` lies entirely
  above or entirely below the plane of `T` over the drawn triangle `π(T)`. So all crossings of one strand
  with the moving path inside `π(T)` have the same over/under bit.
* Sign Lemma (section 2.3): for a side `S` of a triangle `t = (a', b', c')` and any edge `e`,
  `det(d_S, d_e) = κ_S · O · (λ_S(π e.2) - λ_S(π e.1))`, a ring identity. Here `O` is the orientation
  determinant of `t`, `λ_S` the barycentric coordinate that vanishes on `S`, `κ_B = +1`, `κ_L = κ_R = -1`.
  Every sign check of every case (R2: opposite signs; renaming: equal signs) is this identity plus "the
  strand enters through one side and leaves through the other".
* The R3 sign hypothesis `sx = sy ↔ (B first ↔ C first)` is planar: it is the identity
  `μ · det(d_T, d_M) = ν · det(d_T, d_Bm)` for three lines (section 3, case FX). Lemma H is used for R3
  only to show that the over/under pattern of the three strands is one of the three legal ones.

**Gauss.lean is sufficient.** No R-move with a reversed strand or a new sign condition is needed: R1 has no
orientation hypothesis, R2 accepts the under pair in either order, R3a/R3b accept each pair in either order
and their sign hypothesis is the geometric one. One small addition is needed: renaming that is injective
only on the names that occur (`colG_renameOn`, section 2.1), because merging two edges into one sends two
different names to one name (only one of them occurs).

**Evidence.** An exact-rational simulation of exactly this construction (random free Delta-moves on
perturbed trefoil polygons, 160 moves, about 1900 elementary steps) found every intermediate polygon
generic and every step equal to the predicted move: renaming steps equal up to an injective renaming, R1 and
R2 steps equal after deleting the predicted adjacent pairs, R3 steps equal after swapping three adjacent
pairs, with the sign hypothesis of `R3a`/`R3b` true in all 10 R3 steps. Case FRR did not occur in the sample
(it needs a drawn vertex whose two edges both leave through the new ray); its proof is the mirror of FBB.
This is a check of the design, not part of the proof.

---------------------------------------------------------------------------------------------------

## 2. Definitions and lemmas, in the order to formalise them

### 2.0 The statement

```
def Gen (α β : ℚ) (L : List Pt) : Prop      -- genericity for the projection, see below
theorem delta_to_R (α β : ℚ) {P P' : List Pt} (h : DeltaMove P P')
    (hP : Gen α β P) (hP' : Gen α β P') :
    Rm (gevs α β (edges P)) (gevs α β (edges P'))
```

`Gen α β L` is the conjunction of (one name per condition):
* **G-vert** no edge is drawn as a point: `π e.1 ≠ π e.2`.
* **G-vx** for non-adjacent edges `e, e'` (`nonAdj e e'`): no end point of `e'` is drawn on the closed
  drawn segment of `e`. (This covers "vertex on edge" and "vertex on vertex".)
* **G-par** for non-adjacent edges with `den = 0` (parallel drawings): the drawings are disjoint.
  With G-vx this gives: two non-adjacent drawn edges are disjoint or meet in one point interior to both,
  and then `xing ≠ none`.
* **G-adj** consecutive edges `(u,v), (v,w)` are drawn meeting only at `π v` (`den ≠ 0` or the two
  directions have positive dot product: no folding back). This is `okAdj` of `Diagram.lean`.
* **G-par3** `ParDistinct α β (edges L)` (no two events on one edge at the same parameter: no triple point).

This is `genericB` of `Diagram.lean` with the direction as a parameter; reuse its definitions.
*Not needed*: "heights differ at a crossing". `xing` decides over/under with `<`; at every crossing that the
proof creates or moves, Lemma H gives different heights; crossings between two edges of `E` never change.

### 2.1 The relation `Rm` and its invariance (about 250 lines)

```
inductive RmStep : List (GEv CName) → List (GEv CName) → Prop
  | rot (G) (k : ℕ)                       : RmStep G (G.rotate k)
  | ren (G) (σ : CName → CName) (hσ : Set.InjOn σ {n | n ∈ names G})
                                          : RmStep G (G.map (GEv.rename σ))
  | r1  (hypotheses of Gauss.R1)          : RmStep (X ++ e1 :: e2 :: Y) (X ++ Y)
  | r2  (hypotheses of Gauss.R2)          : RmStep (X ++ a1 :: a2 :: (Y ++ b1 :: b2 :: Z)) (X ++ (Y ++ Z))
  | r3a (hypotheses of Gauss.R3a)         : RmStep (lhs) (rhs)
  | r3b (hypotheses of Gauss.R3b)         : RmStep (lhs) (rhs)
def Rm := Relation.EqvGen RmStep
theorem colG_of_Rm (Q) ... : Rm G G' → colG Q G = colG Q G'
```

* **`colG_renameOn`** (new, about 80 lines): `colG Q (G.map (GEv.rename σ)) = colG Q G` when `σ` is
  injective on `names G`. Proof: copy `colG_rename`; the only use of injectivity is
  `names (G.map rename σ) = (names G).map σ` (a `dedup`/`map` commutation), which needs injectivity on the
  list only (`List.dedup_map_of_injOn` or by induction). Why it is needed: the merge of two collinear edges
  `(u,m), (m,w)` into `(u,w)` sends both `((u,m), e)` and `((m,w), e)` to `((u,w), e)`; only one of them
  occurs, because a straight edge `e` crosses the line `uw` at most once.
* **Cyclic wrappers** (about 100 lines): versions of R1, R2, R3a, R3b in which the pairs sit anywhere in a
  cyclic list (prove by `rot` to bring a chosen pair to the front). In particular "R2 with the under pair
  first" and "R1 with the pair split between the end and the start of the list". The case lemmas use only
  these wrappers.

### 2.2 Sorting (about 200 lines)

All statements about `sortPar` follow from one tool:

* **S1** (`sortPar_eq_of_sorted_perm`): if `l'` is strictly sorted by the parameter and `l'.Perm l`, then
  `sortPar l = l'`. (From `List.Perm.eq_of_sorted`, as in `sortPar_eq_of_perm`.)

Every case lemma *writes down* the new sorted list in terms of the old one (for example
`A ++ [(ρ, ev')] ++ C` where the old one is `A ++ [(β, ev)] ++ C`) and proves sortedness from the window
lemma W (2.5) and the permutation from the `filterMap` structure of `evOn`. Also needed:
* **S2** `evOn` of an edge list `pre ++ [B] ++ post` versus `pre ++ [L, R] ++ post` is, up to `Perm`,
  `(entry from B) ++ rest` versus `(entry from L) ++ (entry from R) ++ rest`, with the same `rest` for every
  edge of `E` (the entries from edges of `E` and from path edges other than `B, L, R` do not change).

### 2.3 Planar toolkit (about 450 lines)

All of it is linear algebra in `Q²` with explicit polynomial identities (`ring`, `linear_combination`,
`nlinarith` on products of signs).

* **Frame of a triangle.** For a drawn triangle `t = (a', b', c')` let
  `O = det(π b' - π a', π c' - π a') ≠ 0`, and the barycentric coordinates (affine in `X`, sum 1)
  `λ_c'(X) = det(π b' - π a', X - π a') / O`, `λ_b'(X) = det(X - π a', π c' - π a') / O`,
  `λ_a' = 1 - λ_b' - λ_c'`. The sides are `B = (a', b')` (line `λ_c' = 0`), `L = (a', c')` (line
  `λ_b' = 0`), `R = (c', b')` (line `λ_a' = 0`), oriented as path edges. `π(t)` is `{all λ ≥ 0}`, its
  interior `{all λ > 0}`. Write `λ_S` for the coordinate vanishing on `S` (`λ_B = λ_c'`, `λ_L = λ_b'`,
  `λ_R = λ_a'`) and `Δ_e λ_S = λ_S(π e.2) - λ_S(π e.1)`.
* **Sign Lemma (SL).** For every edge `e`: `det(d_B, d_e) = O · Δ_e λ_B`,
  `det(d_L, d_e) = - O · Δ_e λ_L`, `det(d_R, d_e) = - O · Δ_e λ_R`. Proof: the first two are the definitions of
  `λ_c'`, `λ_b'` (multiply out); the third from `d_R = (π b' - π a') - (π c' - π a')` and `λ_a' = 1 - λ_b' - λ_c'`.
  Meaning: if `e` crosses `S` and goes *into* the triangle there ("enters through S", `Δ_e λ_S > 0`), the
  crossing determinant has sign `κ_S · sgn O` with `κ_B = +1`, `κ_L = κ_R = -1`; if it leaves, the opposite.
* **Crossing existence (XL).** For edges `e, e'`: `xing e e' ≠ none` iff `ℓ_{e'}(π e.1)`, `ℓ_{e'}(π e.2)`
  have strictly opposite signs and `ℓ_e(π e'.1)`, `ℓ_e(π e'.2)` have strictly opposite signs, where
  `ℓ_e(X) = det(d_e, X - π e.1)` is the line function of `e`. Then the parameter of the crossing on `e` is
  `s = ℓ_{e'}(π e.1) / (ℓ_{e'}(π e.1) - ℓ_{e'}(π e.2))`. Proof: from `prms` (Cramer's rule), a few lines of
  `field_simp; ring` per identity and a sign case split.
* **Polyline lemma (PL).** If `ℓ` is affine on `Q²`, `u, v, w` are points with `ℓ(u) < 0 < ℓ(w)` and
  `ℓ(v) ≠ 0`, then `ℓ` changes sign strictly on `[u, v]` or on `[v, w]` (the one with `ℓ(v)` of the other
  sign). Used with `v = u` (a single segment) as well.
* **Line in a triangle (LT).** If a line meets `π(t)` and passes through no corner, its intersection with
  `π(t)` is a segment whose two end points are on two different sides (the two `λ` that vanish there), and a
  point of the line with all `λ ≥ 0` lies on that segment. Proof: the three `λ` restricted to the line are
  affine in one parameter.

### 2.4 Lemma H (heights over a free triangle) (about 200 lines)

Setting: `T = abc` with `O_T = det(π b - π a, π c - π a) ≠ 0`. For `X ∈ π(T)` let `λ_a, λ_b, λ_c` be its
barycentric coordinates (2.3) and `zT(X) = λ_a a.z + λ_b b.z + λ_c c.z` (the height of the plane of `T`
over `X`). For `x ∈ Q³` put `h(x) = x.z - zT(π x)`; `h` is affine on `Q³`.

* **H0.** If `π x ∈ π(T)` (all `λ ≥ 0`) and `h(x) = 0`, then `x = λ_a a + λ_b b + λ_c c ∈ T`.
  Proof: let `y = λ_a a + λ_b b + λ_c c`. `π` is affine and the `λ` sum to 1, so `π y = π x`; and
  `y.z = zT(π x) = x.z`. Two points with the same drawing `(x.x + α x.z, x.y + β x.z)` and the same `z`
  have the same `x` and `y` coordinates. So `x = y`, and `y ∈ T = convexHull {a,b,c}`.
* **H1 (constant side).** Let `e` be a segment with no point in `T`, and `J = {τ ∈ [0,1] : π e(τ) ∈ π(T)}`.
  Then `h(e(τ))` has the same strict sign for all `τ ∈ J`. Proof: `g(τ) = h(e(τ))` is affine in `τ`.
  `g ≠ 0` on `J` by H0. If `g(τ1) > 0 > g(τ2)` with `τ1, τ2 ∈ J`, the root
  `τ0 = τ1 + g(τ1)(τ2 - τ1)/(g(τ1) - g(τ2))` lies strictly between them, so each `λ(π e(τ0))` is a convex
  combination of the nonnegative values at `τ1, τ2` (the `λ` are affine in `τ`), so `τ0 ∈ J` and `g(τ0) = 0`:
  contradiction.
* **H2 (edge ending at a corner).** If `e.2 = a` and `e ∩ T = {a}`, then `h(e(τ))` has one strict sign for
  `τ ∈ J`, `τ < 1`. Proof: `g(1) = h(a) = 0`, so `g(τ) = k (1 - τ)` with `k = g(0)`; `k ≠ 0` because
  otherwise every point of `e` over `π(T)` is in `T` (H0), and `J` contains `τ < 1` close to 1 (the edge
  enters `π(T)` at `a`). The same for `e.1 = b`.
* **H3 (the two edges at a vertex).** If `v` is a vertex of `P`, `π v ∈ π(T)`, `v ∉ T`, and `e⁻ = (u,v)`,
  `e⁺ = (v,w)` do not meet `T`, then `h` has the sign of `h(v)` on both (H1 with the parameter of `v` in `J`).
* **Where the hypotheses come from.** For `e ∈ E` not adjacent to `(a,b)`: a point of `e ∩ T` is in
  `tri a b c ∩ pset P = seg a b` (freeness), hence in `seg a b ∩ e`, which is empty by `Simple P`
  (`PairOK`). For `e = (p,a)`: `e ∩ T ⊆ seg a b ∩ e = {a}`. For `(b,q)` the same with `b`.
* **Consequence (over/under is one bit per strand).** Define `η(e) = ↑` if `h > 0` on `e` over `π(T)`, `↓`
  if `h < 0`. Every path edge of every intermediate polygon lies in `T`. At a crossing of a path edge `S`
  with `e` at the drawn point `X ∈ π(T)`, the point of `S` has height `zT(X)` and the point of `e` has height
  `zT(X) + h`, so `xing` makes `e` over iff `η(e) = ↑`. So all crossings of `e` with path edges inside `π(T)`
  have the same over/under bit, and the heights there are different (needed by `xing`).

### 2.5 Local configuration in one triangle (about 600 lines)

Fix one step: an edge list `es = pre ++ [B] ++ post` and `es' = pre ++ [L, R] ++ post`, with
`B = (a', b')`, `L = (a', c')`, `R = (c', b')` (or the inverse step, `es` and `es'` exchanged). The
*strands* are the edges of `O := pre ++ post` that meet the interior of `π(t)`. Hypotheses, each named:

* **L-free** every strand `e ∈ O` satisfies the conclusion of Lemma H for `t` (with `T` replaced by the 3D
  triangle `t ⊂ T`), so `η(e)` is defined.
* **L-gen** `Gen` holds for `es` and `es'`.
* **L-corner** no edge of `O` is drawn through a corner of `t`, except the edges that have that corner as an
  end point.
* **L-path** no edge of `O` that is a path edge meets the interior of `π(t)` (fan lemma, 2.8).
* **L-content** the case-specific hypothesis (section 3).

Definitions.
* *Window* of `e`: `J_e = {τ ∈ [0,1] : π e(τ) ∈ π(t)}`, a closed interval.
* *Feature* in `t`: a vertex of `O` drawn in the interior of `π(t)`, or the crossing point of two
  non-adjacent edges of `O` drawn in the interior of `π(t)`. Intuition: the places where the drawing inside
  `t` is not a set of disjoint straight chords.
* *Enter/leave*: `e` enters `π(t)` through side `S` at its crossing with `S` if `Δ_e λ_S > 0`, else leaves.
* *Passive chord*: a strand crossing `B` and `R` and nothing else of `∂π(t)`, with no feature on it in
  `π(t)`. Intuition: a strand that the turning ray sweeps across; it is renamed and nothing else.
* *Crosser*: a strand crossing `L` (the piece of the new side `ac` or `cb`).
* *Corner strand*: `(p,a)` when `a' = a`, or `(b,q)` when `b' = b`, entering `π(t)` at that corner.

Lemmas.
* **W (window).** If `t` contains at most the feature `f`, then for every strand `e`, the events of `e`
  with parameter in `J_e` are exactly its crossings with the sides of `t` and, if `f` is a crossing on `e`,
  the event at `f`; every other event of `e` has its parameter outside `J_e`. Proof: an event of `e` at a
  drawn point of `π(t)` is a crossing with an edge drawn through `π(t)`: a side of `t`, a strand (a feature),
  or a path edge (excluded by L-path).
* **CL (classification).** Under L-corner, a strand with both end points drawn outside `π(t)` crosses exactly
  two sides of `t`, each once, entering through one and leaving through the other; a strand with one end point
  drawn in the interior crosses exactly one side; a corner strand crosses exactly the side opposite its
  corner, once, and no other side. Proof: LT applied to the line of `e`, and XL for each crossing.
* **O1 (passive order).** Let `γ, γ'` be strands from `B` to `R` (straight, or bent at one vertex `v`
  drawn inside `π(t)`), meeting `B` at parameters `β, β'` (along `B` from `a'`) and `R` at `ρ, ρ'` (along `R`
  from `c'`). If `β < β'` and `ρ > ρ'`, then `γ` and `γ'` cross in `π(t)`. Proof for straight `γ`: in the
  coordinates `(λ_b', λ_c')` the end points of `γ` are `(β, 0)` and `(ρ, 1 - ρ)`; with
  `ℓ(X) = det(γ_R - γ_B, X - γ_B)` one gets the identities
  `ℓ(γ'_B) = -(1 - ρ)(β' - β)` and `ℓ(γ'_R) = (ρ - ρ')(1 - β)`, which have opposite strict signs; so `γ'`
  (or one of its two pieces, PL) meets the line of `γ` at a point of `π(t)`, which is on `γ` by LT.
  Consequence: passive chords, bent passive chords and the strands of FX have the same order along `B`
  and along `R`, except that two strands that cross in `π(t)` have opposite orders (contrapositive of the
  identity: same orders give the same sign of `ℓ` at both end points of `γ'`).
* **O2 (separation).** Let `κ` be a segment or a two-segment polyline drawn in `π(t)` and `γ` a strand. If
  the line function of `γ` has strictly opposite signs at the two end points of `κ`, then `κ` meets `γ` in
  `π(t)` (PL and LT). Instances used: (a) no foot of another strand lies between the two feet of a hairpin
  (FBB, FRR); (b) no foot lies between the two feet of the FX strands on `B`, nor on `R`; (c) every passive
  foot on `R` lies beyond the exit point of the corner strand (C-first); (d) the crosser of A1s/A1r cuts off
  a corner that contains no passive foot. In each instance the meeting point would be a feature other than
  the one allowed, or a crossing of two adjacent edges away from their common vertex (excluded by G-adj).
* **SL'** (signs in the code). For a strand `e` and a side `S`, the event on `S` is
  `⟨n(e,S), over := (η(e) = ↓), pos := ς(e,S)⟩` and the event on `e` is
  `⟨n(e,S), over := (η(e) = ↑), pos := ς(e,S)⟩`, where `n(e,S) = (e,S)` if `η(e) = ↑` and `(S,e)` if
  `η(e) = ↓`, and `ς(e,S) = decide (0 < det(d_S, d_e))` if `η(e) = ↓`, `decide (det(d_S, d_e) < 0)` if
  `η(e) = ↑`. (This is `xing`/`evFrom` unfolded; both events of one crossing carry the same `pos`.)
  With SL: **a strand that enters through `S1` and leaves through `S2` has `ς(e,S1) = ς(e,S2)` iff
  `κ_{S1} = -κ_{S2}`**, i.e. iff exactly one of `S1, S2` is `B`. A strand that enters and leaves through the
  same side, or through `L` and `R`, has opposite signs.

### 2.6 The elementary step (about 1500 lines, the cases of section 3)

**Backbone lemma (about 300 lines).** Let `σ` rename names involving `B` to the same names with `L` or `R`.
If (i) for every edge `e` of `O`, the sorted event list of `e` in `es'` is that of `es` with each event
renamed by `σ`, except in the window of the special strands of the case, and (ii) the sorted lists of
`L` and `R` concatenated equal the sorted list of `B` renamed, except for the special events, then `gevs es'`
is obtained from `gevs es` by `ren σ` and the local edit of the case (insert a pair, delete a pair, swap three
pairs, or nothing). All cases share this lemma; each case only supplies the special strand(s): window
contents before and after (W), positions among the passive events (O1, O2) and signs and over bits (SL', H).

### 2.7 Lemma S/V (bisection and vertical moves) (about 300 lines)

Statement. Let `es = pre ++ [(a,b)] ++ post`, `es' = pre ++ [(a,c), (c,b)] ++ post`, both `Gen`, with
`π c = π a + μ (π b - π a)`, `0 < μ < 1`, and every point of an edge of `O` that lies in `tri a b c` is `a`
or `b` (and only for the edges ending there). Then `gevs es' = (gevs es).map (GEv.rename σ)` with `σ`
injective on the names of `gevs es`: `σ((a,b), e) = ((a,c), e)` if the crossing parameter `s` on `(a,b)` is
`< μ`, `((c,b), e)` if `s > μ` (and the same for names `(e, (a,b))`).

Proof. (1) `s ≠ μ` because no edge is drawn through the vertex `π c` (G-vx for `es'`). (2) The crossing of
`e` with `(a,b)` at the drawn point `X` is the crossing of `e` with `(a,c)` (parameter `s/μ`) or `(c,b)`
(parameter `(s - μ)/(1 - μ)`) at the same `X`; on `e` it has the same parameter. (3) Signs: `d_(a,c) = μ d_(a,b)`
and `d_(c,b) = (1 - μ) d_(a,b)` are positive multiples. (4) Over/under: let `y1 ∈ (a,b)`, `y2 ∈ (a,c) ∪ (c,b)`
and `x ∈ e` be the points drawn at `X`. The segment `[y1, y2]` lies in `tri a b c` (convex) and in the line
of points drawn at `X`; `x` is on that line and not in `tri a b c`, so `x` is not between `y1` and `y2`, so `x`
is above both or below both. (5) Order on the moving edge: the maps `s ↦ s/μ` and `s ↦ (s-μ)/(1-μ)` are
increasing, so the sorted list of `(a,b)` is the sorted list of `(a,c)` followed by that of `(c,b)`.
(6) No new crossings: `(p,a)` and `(c,b)` (now non-adjacent) do not cross because `π(p,a)` meets
`π(a,b)` only at `π a` (G-adj for `es`) and `π(c,b) ⊂ π(a,b) \ {π a}`; the same for `(a,c)` and `(b,q)`.

Uses: the bisection at `b*` (`c := b*`, `μ = s*`, `tri` degenerate), every merge of step 3 (inverse), the
degenerate Delta-moves of `Delta.lean` (`c` on `seg a b`), and the vertical Delta-moves
(`det(π b - π a, π c - π a) = 0` with `c ∉ line ab`; G-adj for `P'` forces `0 < μ < 1`).

### 2.8 The construction and its verification (about 1200 lines; the riskiest part)

Assume `O_T = det(π b - π a, π c - π a) ≠ 0` (otherwise 2.7). All lists below are computable from the data.

1. **Features** `Feat`: drawn vertices `π v` of `Rest` with all barycentric coordinates `> 0`, and drawn
   crossing points of non-adjacent pairs of `E` with all coordinates `> 0`.
2. **Boundary crossings** `Wb`: crossings of edges of `E` with `(a,c)` and `(c,b)` in `P'`, recorded by the
   parameter `σ ∈ (0,1)` on `(a,c)` or `1 + t` with `t ∈ (0,1)` on `(c,b)`, and by the drawn point.
3. **`s_max`**: the largest parameter on `(a,b)` of a crossing with `E` in `P` (0 if none).
4. **Choice of `s*`.** Put `X(s) = π a + s (π b - π a)`, `Δ = π b - π a`. Forbidden: for features
   `F ≠ G`, `D_FG(s) = det(F - X(s), G - X(s)) = det(F - π a, G - π a) + s · det(Δ, F - G) = 0`; for a
   feature `F` and `Y ∈ Wb ∪ {π c}`, `D_FY(s) = 0` (same formula). Each `D` is affine in `s` and not
   identically 0: if both coefficients vanish, `F, G` (or `F, Y`) lie on the line through `π a` parallel to
   `Δ`, i.e. on the line `π(ab)`, but `F` is in the open triangle. So each condition forbids at most one
   value. With `K = |Feat|² + |Feat| (|Wb| + 1)` conditions, among the `K + 1` candidates
   `s_j = 1 - (1 - s_max)/(j + 2)`, `j = 0..K` (distinct, all in `(s_max, 1)`), one is allowed (pigeonhole:
   map each forbidden candidate to a condition it violates; this map is injective). Take `s*` the first
   allowed candidate, `b* = a + s* (b - a)`.
5. **Hit points.** For `F ∈ Feat`, the ray from `X* = π b*` through `F` leaves `π(T)` through `π(a,c)` or
   `π(c,b)`, at the parameter `σ_F` (Cramer's rule, rational). By the choice of `s*`, the values
   `σ_F` (`F ∈ Feat`), the `σ` of `Wb`, and `1` (the corner `c`) are pairwise different. Call them the
   *critical values*, sorted: `0 < κ_1 < ... < κ_r < 2`.
6. **The fan points.** `ζ = sort({0, 1, 2} ∪ {midpoints of consecutive elements of 0, κ_1, ..., κ_r, 2})`,
   `z_j = γ(ζ_j)` with `γ(σ) = a + σ(c - a)` for `σ ≤ 1`, `c + (σ - 1)(b - c)` for `σ ≥ 1`. Then
   `z_0 = a`, `z_M = c`, `z_N = b`, and each open interval `(ζ_k, ζ_{k+1})` contains at most one critical
   value, and none for `k = 0` and `k = N - 1`.
7. **Fan lemma (FanL).** For `j < k < l`, `π z_j` and `π z_l` are strictly on opposite sides of the line
   `(X*, π z_k)`, and the segment `(X*, π z_k)` meets `∂π(T)` only at its end points. Proof: the function
   `σ ↦ det(π γ(σ) - X*, π z_k - X*)` is affine on `[0,1]` and on `[1,2]`, vanishes at `ζ_k` only, and is
   nonzero at `0` and `2`. Consequences: the fan triangles have disjoint interiors; a path edge of `P_k`
   other than the sides of `t_k` does not meet the interior of `π(t_k)` (L-path); a feature `F` is in the
   interior of `π(t_k)` iff `σ_F ∈ (ζ_k, ζ_{k+1})`, and lies on no ray.
8. **Contents of `t_k`.** From 6 and 7: `t_k` contains no feature and no boundary crossing (case A0, or
   C-first/C-last for `k = 0, N-1`), or exactly one boundary crossing and no feature (A1s or A1r), or exactly
   one feature and no boundary crossing (FBB, FRR, FBR or FX). For `k = 0` the side `(a, b*)` carries the
   crossings of `E` with `(a,b)` (all at parameter `< s*`); for `k = N - 1` the sides `(b*, b)` and
   `(z_{N-1}, b)` carry none.
9. **Genericity of `P_k` (`Gen`)**, condition by condition:
   G-vert: path edges lie in the plane of `T`, on which `π` is injective (`O_T ≠ 0`).
   G-vx: path vertices `z_j` (not critical) and `b*` (`s* > s_max`) are not drawn on edges of `E`; vertices of
   `E` are drawn outside the closed `π(T)` except `a, b` (G-vx of `P`, `P'`), and `π a`, `π b` are on no
   ray by FanL; two different path edges meet only at common vertices by FanL.
   G-par: parallel non-adjacent pairs are disjoint (path edges are inside `π(T)`, the boundary pieces lie on
   the sides of `π(T)`).
   G-adj: `(p,a), (a,z_1)`: `(a,z_1) ⊂ (a,c)`, G-adj of `P'`; `(b*,b), (b,q)`: `(b*,b) ⊂ (a,b)`, G-adj of
   `P`; consecutive path edges are collinear in the same direction or turn (`z_k ∉ line ab`).
   G-par3: two path edges cross an edge of `E` at the same point only at a path vertex (excluded); an `E`-`E`
   crossing on a path edge is a feature on a ray (excluded by FanL) or a triple point of `P`/`P'`.
10. **Lemma H data for `t_k`**: `t_k ⊂ T`, so the edges of `E` meet `t_k` at most in `a` or `b` (2.4).

### 2.9 Assembly (about 200 lines)

`P ~ P_0` (S/V with `c := b*`), `P_k ~ P_{k+1}` (case of `t_k`, k = 0..N-2), `P_{N-1} ~ P_N` (C-last),
`P_N ~ P'` (`N - 2` merges, S/V). Each `~` is `Rm` on `gevs`; `Rm` is transitive.

---------------------------------------------------------------------------------------------------

## 3. The case table

Notation for one fan step `k` (`0 ≤ k ≤ N-2`): `a' = z_k`, `b' = b*`, `c' = z_{k+1}`; old side
`B = (z_k, b*)`; new sides `L = (z_k, z_{k+1})` (a piece of `ac` or `cb`) and `R = (z_{k+1}, b*)`. `O` is the
orientation determinant of `t_k`. `γ_1, ..., γ_m` are the passive chords in the order of their feet on `B`
from `z_k`; by O1 this is also their order on `R` from `z_{k+1}`. For a strand `e` and side `S`, `ev_S(e)` is
the event on `S`, `ev^e(S)` the event on `e`, `n(e,S)` its name (SL'). The old code is `gevs es`, the new one
`gevs es'`. "Renaming `σ`" always includes `n(γ_i, B) ↦ n(γ_i, R)` for all passive chords.

Signs of passive chords (all cases): `γ` enters through one of `B, R` and leaves through the other, so by SL'
`ς(γ, B) = ς(γ, R)`; and `η(γ)` is one bit (H). So `ev^γ(B)` renamed is `ev^γ(R)` and `ev_B(γ)` renamed is
`ev_R(γ)`. On `γ` the event moves from the foot on `B` to the foot on `R` with no other event between (W),
so its position in the sorted list of `γ` is unchanged.

| case | contents of `t_k` (L-content) | old arc events (`B`) | new arc events (`L`; `R`) | special strand events | move | sign / height check |
|---|---|---|---|---|---|---|
| **A0** | passive chords only; `L` not crossed | `ev_B(γ_1..γ_m)` | `[]`; `ev_R(γ_1..γ_m)` | none | renaming `σ` | passive rule above |
| **A1s** | one crosser `e` from `L` to `B` (cuts corner `z_k`), no feature | `ev_B(e), ev_B(γ_1..m)` (O2d: `e` first) | `ev_L(e)`; `ev_R(γ_1..m)` | on `e`: `ev^e(B)` replaced in place by `ev^e(L)` | renaming `σ` + `n(e,B) ↦ n(e,L)` | `ς(e,L) = ς(e,B)` (SL': enters `L`, leaves `B` or reverse) |
| **A1r** | one crosser `e` from `L` to `R` (cuts corner `z_{k+1}`), no feature | `ev_B(γ_1..m)` | `ev_L(e)`; `ev_R(e), ev_R(γ_1..m)` (O2d: `e` first on `R`) | on `e`: new adjacent pair `ev^e(L), ev^e(R)` (in the direction of `e`) | R2 insertion (`n(e,L) ≠ n(e,R)`) after renaming | `ς(e,L) ≠ ς(e,R)` (SL'); the pair on `e` is over iff `η(e) = ↑`, the arc pair is the other one |
| **FBR** | one vertex `v`, arms `e⁻ = (u,v)`, `e⁺ = (v,w)`; one arm crosses `B`, the other `R` | `ev_B(e⁻)` among the passives in O1 order (bent chord) | `[]`; `ev_R(e⁺)` at the same place | the last event of `e⁻` (`ev^{e⁻}(B)`) becomes the first event of `e⁺` (`ev^{e⁺}(R)`): the same position in the flat code | renaming `σ` + `n(e⁻,B) ↦ n(e⁺,R)` (or `n(e⁺,B) ↦ n(e⁻,R)` when `e⁻` crosses `R`) | enters `B`, leaves `R`: equal signs (SL'); `η(e⁻) = η(e⁺) = η(v)` (H3) |
| **FBB** | one vertex `v`, both arms cross `B` (hairpin over the old side) | passives with the adjacent pair `ev_B(e⁻), ev_B(e⁺)` (in `B` order; O2a) | `[]`; `ev_R(γ_1..m)` | old: last event of `e⁻` and first of `e⁺` (adjacent in the flat code); new: none | R2 removal | `e⁻` enters `B`, `e⁺` leaves `B`: opposite signs (SL'); same over bit (H3) |
| **FRR** | one vertex `v`, both arms cross `R` | `ev_B(γ_1..m)` | `[]`; passives with the adjacent pair `ev_R(e⁻), ev_R(e⁺)` (O2a) | new: last of `e⁻`, first of `e⁺` | R2 insertion | enters `R`, leaves `R`: opposite (SL'); H3 |
| **FX** | one crossing `x` of `e1` (over at `x`) and `e2`; both are chords from `B` to `R` | passives with the adjacent pair `ev_B(e1), ev_B(e2)` in some order (O2b) | `[]`; passives with the adjacent pair in the **opposite** order (O1, crossing strands) | on `e_i`: old `ev^{e_i}(B), x` adjacent; new `x, ev^{e_i}(R)` (the arc event moves to the other side of `x`, W) | R3a or R3b (by the cyclic order of the three blocks), then renaming `n(e_i,B) ↦ n(e_i,R)` | heights: 3 patterns below; sign: 3-line identity below; `ς(e_i,B) = ς(e_i,R)` (SL') so the RHS of R3 renamed is the new code |
| **C-first** (`k = 0`, `a' = a`) | as A0, plus the corner strand `g = (p,a)` when its direction at `a` points into `π(T)` (`λ_{b*}(π p) > 0` and `λ_{z_1}(π p) > 0` in the frame of `t_0`); `g` leaves through `R` at `u` | `ev_B(γ_1..m)` | `[]`; `ev_R(g), ev_R(γ_1..m)` (O2c: `g` first on `R`) | new last event of `g` = `ev^g(R)` (W: `g`'s window is its end) | R1 insertion: `g` is the last edge of the list and `L` is empty, so `ev^g(R)` (end of the list) and `ev_R(g)` (start, after the empty `L` block) are cyclically adjacent: `rot` then R1 | none needed for R1; over bit by H2 |
| **C-last** (`k = N-1`: `(z_{N-1}, b*), (b*, b)` become `(z_{N-1}, b)`) | only the corner strand `g = (b,q)`, if it enters `π(T)`; it crosses `(z_{N-1}, b*)` | `(z_{N-1}, b*)`: `[ev(g)]`; `(b*,b)`: `[]` | `(z_{N-1}, b)`: `[]` | old first event of `g`; new none | R1 removal (the two events are adjacent: `(b*,b)` is empty and `g` follows) | none; H2 |
| **S/V** | bisection, merge, degenerate or vertical Delta-move | see 2.7 | see 2.7 | none | renaming (InjOn) | 2.7 (3), (4) |

Why there are no other cases. In a fan step `L` is crossed by at most one strand (one critical value per
interval), and by none if `t_k` contains a feature. A straight segment crosses a line at most once, so a
strand meets `B, L, R` in one of the pairs `{B,R}`, `{L,B}`, `{L,R}` (CL), or ends inside at a feature. A
vertex feature has two arms, each crossing exactly one of `B, R` (not `L`): pairs `BR`, `BB`, `RR`. A
crossing feature has two straight strands through it, each crossing two different sides among `B, R`: both
are `B`-`R` chords. The corner strands only occur in `t_0` and `t_{N-1}` (their corners `a`, `b` are corners of
no other fan triangle), and those two triangles contain no feature and no crosser (section 2.8, item 6).
In C-first, passive chords cannot sit between `a` and `g` (O2c), and in C-last a strand crossing
`(z_{N-1}, b*)` must leave through `(z_{N-1}, b)` or `(b*, b)`, which nothing crosses, so only `g` is there.

**FX in detail: names, heights, and the R3 sign hypothesis.** The three strands are the arc `A` (the side
`B` before, `R` after), `e1`, `e2`; `x = e1 ∩ e2` with `e1` over `e2`. By Lemma H, `η(e1)`, `η(e2)` decide
everything:

| pattern | top | middle | bottom | R3 name `x` (top/mid) | `y` (top/bottom) | `z` (mid/bottom) |
|---|---|---|---|---|---|---|
| `η(e1) = η(e2) = ↑` | `e1` | `e2` | `A` | `(e1,e2)` | `(e1,B)` | `(e2,B)` |
| `η(e1) = η(e2) = ↓` | `A` | `e1` | `e2` | `(B,e1)` | `(B,e2)` | `(e1,e2)` |
| `η(e1) = ↑, η(e2) = ↓` | `e1` | `A` | `e2` | `(e1,B)` | `(e1,e2)` | `(B,e2)` |

The fourth pattern `η(e1) = ↓, η(e2) = ↑` is impossible: then at `x` the point of `e2` is above the plane of
`T` and the point of `e1` below it, so `e2` is over `e1`, against the labelling. This is the only use of
Lemma H in R3: it excludes the cyclic pattern (each strand over the next), which is not an R3 move.

Sign hypothesis. Let the three drawn lines be `T, M, Bm` (top, middle, bottom) with directions `d_T, d_M,
d_Bm` (the directions of the edges), and let `x = T ∩ M`, `y = T ∩ Bm`, `z = M ∩ Bm` be the three drawn
crossing points in the old code (pairwise different). On `M`, `z - x = μ d_M` with `μ` the difference of the
parameters of `z` and `x` along that edge; on `Bm`, `z - y = ν d_Bm`; on `T`, `y - x = τ d_T`. Then
`μ d_M - ν d_Bm = (z - x) - (z - y) = y - x = τ d_T`, and taking `det(d_T, ·)`:

    μ · det(d_T, d_M) = ν · det(d_T, d_Bm).

In `R3a`/`R3b`: `εx = pos` of the crossing `x` `= decide (0 < det(d_T, d_M))` (top is over), `εy =
decide (0 < det(d_T, d_Bm))`, `Bf` ("the middle strand meets `x` before `z`") `= decide (0 < μ)`, and `Cf`
("the bottom strand meets `y` before `z`") `= decide (0 < ν)`. Since `μ, ν ≠ 0` and both determinants are
`≠ 0`, the identity gives `εx = εy ↔ Bf = Cf`, which is `hsign`. The identity uses only that the three
pairs of events lie on three straight edges, which holds in FX (the arc events are on the single edge `B`;
`e1`, `e2` are single edges). The hypothesis is needed only for the left-hand side (old code); the right-hand
side, renamed, is the new code because the new arc events have the same `pos` (SL': enter `B`, leave `R`) and
the same over bits (H), and appear in the opposite order on `R` (O1).

---------------------------------------------------------------------------------------------------

## 4. Risks, open points, and estimates

**Estimate (lines of Lean).**

| part | lines |
|---|---|
| 2.1 `Rm`, `colG_renameOn`, cyclic wrappers | 250 |
| 2.2 sorting (S1, S2) | 200 |
| 2.3 planar toolkit (frame, SL, XL, PL, LT) | 450 |
| 2.4 Lemma H | 200 |
| 2.5 local configuration (W, CL, O1, O2, SL') | 600 |
| 2.6 backbone + 9 fan/corner cases (about 130 each) | 1500 |
| 2.7 S/V | 300 |
| 2.8 construction, FanL, contents, genericity of `P_k` | 1200 |
| 2.9 assembly | 200 |
| **total** | **about 4900** (range 4000-6500) |

This replaces M4 + M5 + M6 (degenerate moves) of `TOPHYP_PLAN.md` (estimated there at 3400-4400) and makes
the perturbation part of M3 unnecessary if the chain-wide direction is used (section 1).

**The single riskiest step: 2.8 (global to local).** Showing, for every fan triangle, from the global data
(lists of features and boundary crossings, sorted critical values), that the triangle satisfies exactly the
hypotheses of one case, and that every intermediate polygon satisfies `Gen`. It quantifies over all edges and
needs FanL (angular order of the rays) with care. Mitigation: state the case lemmas with hypotheses that are
literally the items of 2.8 (for example "no element of `Feat` has `σ_F` in `(ζ_k, ζ_{k+1})`"), and prove
the translation once, in a lemma `contents_tk`.

**Other risks.**
1. *Sorting bookkeeping.* Every case needs S1 on several edges. If done ad hoc it doubles the cost of 2.6.
   Do the backbone lemma first and make each case supply only window data.
2. *`colG_renameOn`* is not in `Gauss.lean`. I expect a short adaptation of `colG_rename`, but it is unchecked.
   Alternative: build a global bijection of `CName` as a product of disjoint transpositions; more awkward.
3. *Match with the genericity predicate.* The proof uses exactly G-vert, G-vx, G-par, G-adj, G-par3 for
   `P`, `P'`. If the predicate of M3 is weaker (for example it lacks G-adj), the S/V lemma and C-first/C-last
   lose their hypotheses. `genericB` of `Diagram.lean` contains all five (`okNonAdj`, `okAdj`, distinct
   `(edge, par)`), so a parametrised copy of it is the right predicate.
4. *Vertical moves.* When the drawn triangle is degenerate but `c ∉ line ab`, Lemma H is not available; S/V
   covers it with the vertical-segment argument 2.7 (4). Do not forget this case: G-adj of `P'` is what forces
   `π c` strictly between `π a` and `π b`.
5. *Edges as ordered pairs.* Names are pairs of ordered edges. All new edges (`(z_k, b*)`, ...) have at least
   one end point that is not a vertex of `P`, so no new name collides with an old one; record this as a lemma.
6. *Orientation of the moving edge.* `DeltaMove` fixes the edge as `(a, b)` at the front of the list, so the
   construction is not symmetric in `a, b` (the pivot `b*` is near `b`). This is why C-first and C-last are
   two cases; both are short.

**Points I checked only on paper.** The identities of SL and O1 (expand and compare), the 3-line identity,
the classification. The simulation (section 1) checked the whole construction numerically in exact rational
arithmetic, but it does not exercise FRR and only 10 instances of FX.

---------------------------------------------------------------------------------------------------

## 5. Alternatives considered and rejected

1. **Sweep (i): apex `v_t` moving from the midpoint of `ab` to `c`.** Events happen when a side `(a, v_t)` or
   `(v_t, b)` passes a feature. Two features on one line through `a` (or `b`) give simultaneous events for
   every choice of the sweep (obstruction 1), so a second subdivision is needed anyway. Over `Q` one must also
   prove that the code is constant between event times, a statement about the signs of rational functions of
   `t` on intervals. The fan of section 1 is the same sweep, discretised, with a pivot we may choose.
2. **Subdivision (ii): a rational grid in the drawn triangle.** Grid cells cut by the sides of `π(T)` are not
   triangles; the moving path must snake through the cells in a shelling order; strands cross the cell sides in
   all combinations, so cells have nested chords cutting off the apex (several R2 at once, in nested order); and
   the corner strands at `a`, `b` pass through several cells. The case list is several times longer.
3. **Fan from the given apex `c` (Burde-Zieschang, Figure 1.10).** Collinearity of features with `c` cannot be
   avoided by choosing the subdivision, because `c` is given.
4. **Fan from a generic interior point `d`.** The polygon must pass through `d` at some stage, and removing `d`
   at the end collapses two rays: every strand crossing the last ray gives an R2 move at the same time (a stack
   of nested R2 moves). Putting the pivot on the old edge, next to `b`, makes the final collapse triangle empty
   except for the corner strand `(b,q)`.
5. **Induction on the number of features inside `π(T)`.** Splitting `T` into two triangles each with fewer
   features needs a cut through `T` that separates features, which is the same choice problem as the fan,
   without the uniform shape of the steps.
6. **Path transport / monodromy of the colouring count.** The count `colG = Σ_oc trace(Π evMat)` could be
   compared directly for `P` and `P'` by transporting colours along `ab` and along `a c b`. But the proof still
   needs the same geometric data (which strands cross the triangle, in which order, over or under, with which
   sign), and then it must reprove inside a large sum the algebra that R1/R2/R3 already package. A region-based
   version (homotopy in the planar region) needs planar topology that is not available over `Q`. It saves
   nothing and loses the reuse of `Gauss.lean`.
7. **Symbolic direction `d(ε)`** (`PHASE3_PLAN.md`): unnecessary for this statement, since DELTA->R needs no
   genericity of the Delta-triangle beyond that of `P` and `P'`.
