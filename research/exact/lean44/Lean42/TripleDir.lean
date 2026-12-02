/-
  Lean42.TripleDir -- no triple points off a finite set, along the line `(α, β) = (D1 + ε, D2 + k ε)`.

  A triple point of the edge `e` with `f, g` is a parameter `r` on `e` and parameters `t, t'` on `f, g` whose
  drawings coincide.  Writing `A, B, C, D` for the drawn determinants `ev3` of the edge vectors, the drawn
  coincidences give `r A = B` and `r C = D` (`tri_rel`).  Eliminating `r` gives the conic `B C - D A = 0`, a
  polynomial of degree at most 2 in `(α, β)` (`tripQ`).  When this conic is not identically zero, it has finitely
  many bad values of `ε` for all but finitely many `k` (`bad_fin`).
-/
import Lean42.BadDir

set_option autoImplicit false

namespace Lean42

/-! ### 1. Quadratics in `(α, β)` -/

/-- the polynomial `c0 + c1 α + c2 β + c3 α² + c4 α β + c5 β²` -/
def quadP (c0 c1 c2 c3 c4 c5 α β : ℚ) : ℚ :=
  c0 + c1 * α + c2 * β + c3 * α ^ 2 + c4 * (α * β) + c5 * β ^ 2

/-- a polynomial `q0 + q1 x + q2 x²` whose coefficients are not all zero has finitely many roots -/
theorem quad_zero_fin (q0 q1 q2 : ℚ) (h : ¬ (q0 = 0 ∧ q1 = 0 ∧ q2 = 0)) :
    {x : ℚ | q0 + q1 * x + q2 * x ^ 2 = 0}.Finite := by
  by_contra hinf
  obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 htc
  have hx : x ∈ {x : ℚ | q0 + q1 * x + q2 * x ^ 2 = 0} := hts (by simp)
  have hy : y ∈ {x : ℚ | q0 + q1 * x + q2 * x ^ 2 = 0} := hts (by simp)
  have hz : z ∈ {x : ℚ | q0 + q1 * x + q2 * x ^ 2 = 0} := hts (by simp)
  exact h (quad_roots q0 q1 q2 x y z hxy hyz hxz hx hy hz)

/-- **Bad values for a nonzero quadratic.**  If `quadP c (D1 + ε) (D2 + k ε)` is not identically zero in `ε`
    for generic `k`, then for all `k` outside a finite set there are finitely many bad `ε`.  The `ε²`-coefficient
    `c3 + c4 k + c5 k²` and the `ε`-coefficient are polynomials in `k`; their finitely many roots form the
    exceptional set. -/
theorem bad_fin (D1 D2 c0 c1 c2 c3 c4 c5 : ℚ)
    (hc : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0)) :
    ∃ K : Set ℚ, K.Finite ∧ ∀ k ∉ K, ∃ B : Set ℚ, B.Finite ∧ ∀ ε ∉ B,
      quadP c0 c1 c2 c3 c4 c5 (D1 + ε) (D2 + k * ε) ≠ 0 := by
  by_cases hA : c3 = 0 ∧ c4 = 0 ∧ c5 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hA
    by_cases hB : c1 = 0 ∧ c2 = 0
    · obtain ⟨rfl, rfl⟩ := hB
      have h0 : c0 ≠ 0 := fun h => hc ⟨h, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨∅, Set.finite_empty, fun k _ => ⟨∅, Set.finite_empty, fun ε _ => ?_⟩⟩
      simp [quadP, h0]
    · have hk0 : ¬ (c1 = 0 ∧ c2 = 0 ∧ (0:ℚ) = 0) := fun h => hB ⟨h.1, h.2.1⟩
      refine ⟨{x : ℚ | c1 + c2 * x + 0 * x ^ 2 = 0}, quad_zero_fin c1 c2 0 hk0, fun k hk => ?_⟩
      have hk' : c1 + c2 * k ≠ 0 := fun h => hk (by show c1 + c2 * k + 0 * k ^ 2 = 0; linear_combination h)
      have hB' : ¬ (c0 + c1 * D1 + c2 * D2 = 0 ∧ c1 + c2 * k = 0 ∧ (0:ℚ) = 0) :=
        fun h => hk' h.2.1
      refine ⟨{x : ℚ | c0 + c1 * D1 + c2 * D2 + (c1 + c2 * k) * x + 0 * x ^ 2 = 0},
        quad_zero_fin _ _ 0 hB', fun ε hε h0 => hε ?_⟩
      unfold quadP at h0
      show c0 + c1 * D1 + c2 * D2 + (c1 + c2 * k) * ε + 0 * ε ^ 2 = 0
      linear_combination h0
  · refine ⟨{x : ℚ | c3 + c4 * x + c5 * x ^ 2 = 0}, quad_zero_fin c3 c4 c5 hA, fun k hk => ?_⟩
    have hk' : c3 + c4 * k + c5 * k ^ 2 ≠ 0 := fun h => hk h
    refine ⟨{x : ℚ | (c0 + c1 * D1 + c2 * D2 + c3 * D1 ^ 2 + c4 * (D1 * D2) + c5 * D2 ^ 2)
        + (c1 + c2 * k + 2 * c3 * D1 + c4 * (D2 + k * D1) + 2 * c5 * k * D2) * x
        + (c3 + c4 * k + c5 * k ^ 2) * x ^ 2 = 0},
      quad_zero_fin _ _ _ (fun h => hk' h.2.2), fun ε hε h0 => hε ?_⟩
    unfold quadP at h0
    show (c0 + c1 * D1 + c2 * D2 + c3 * D1 ^ 2 + c4 * (D1 * D2) + c5 * D2 ^ 2)
        + (c1 + c2 * k + 2 * c3 * D1 + c4 * (D2 + k * D1) + 2 * c5 * k * D2) * ε
        + (c3 + c4 * k + c5 * k ^ 2) * ε ^ 2 = 0
    linear_combination h0

/-! ### 2. Triple points give a conic -/

/-- **Drawn coincidence.**  If the drawings of `e` at `r` and `f` at `t` coincide, then `r A = B`, where
    `A = ev3 (e.2 - e.1) (f.2 - f.1)` and `B = ev3 (f.1 - e.1) (f.2 - f.1)`.  Reason: the difference `w` of the
    two 3D points is parallel to the drawing direction `d`, so `w · (δ_f × d) = 0`. -/
theorem tri_rel (α β : ℚ) (e f : Edge) (r t : ℚ) (h : dpt α β e r = dpt α β f t) :
    r * ev3 (e.2 - e.1) (f.2 - f.1) α β = ev3 (f.1 - e.1) (f.2 - f.1) α β := by
  rw [dpt_coords, dpt_coords, Prod.mk.injEq] at h
  obtain ⟨h0, h1⟩ := h
  simp only [ev3, cr0, cr1, cr2, Pi.sub_apply]
  linear_combination ((f.2 1 - f.1 1) + β * (f.2 2 - f.1 2)) * h0
    + (-(α * (f.2 2 - f.1 2)) - (f.2 0 - f.1 0)) * h1

/-- **The conic of a triple point.**  If `e` meets `f` and `g` at the same drawn point, then
    `B C - D A = 0`, with `A, B, C, D` the drawn determinants of `tri_rel` (`A, C` for `e` against `f, g`,
    `B, D` the offsets of `f, g`).  Reason: `r A = B` and `r C = D`, so `B C = r A C = D A`. -/
theorem tri_conic (α β : ℚ) (e f g : Edge) (r t t' : ℚ) (hf : dpt α β e r = dpt α β f t)
    (hg : dpt α β e r = dpt α β g t') :
    ev3 (f.1 - e.1) (f.2 - f.1) α β * ev3 (e.2 - e.1) (g.2 - g.1) α β
      - ev3 (g.1 - e.1) (g.2 - g.1) α β * ev3 (e.2 - e.1) (f.2 - f.1) α β = 0 := by
  have h1 := tri_rel α β e f r t hf
  have h2 := tri_rel α β e g r t' hg
  linear_combination (-(ev3 (e.2 - e.1) (g.2 - g.1) α β)) * h1
    + (ev3 (e.2 - e.1) (f.2 - f.1) α β) * h2

/-- the linear form `ev3 x y α β = c0 + c1 α + c2 β` -/
def lin3 (x y : Pt) : ℚ × ℚ × ℚ := (cr2 x y, -cr0 x y, -cr1 x y)

theorem ev3_lin (x y : Pt) (α β : ℚ) :
    ev3 x y α β = (lin3 x y).1 + (lin3 x y).2.1 * α + (lin3 x y).2.2 * β := by
  unfold ev3 lin3; ring

/-- the six coefficients of the conic `B C - D A` of the triple `(e, f, g)` -/
def tripQ (e f g : Edge) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  let B := lin3 (f.1 - e.1) (f.2 - f.1)
  let C := lin3 (e.2 - e.1) (g.2 - g.1)
  let D := lin3 (g.1 - e.1) (g.2 - g.1)
  let A := lin3 (e.2 - e.1) (f.2 - f.1)
  (B.1 * C.1 - D.1 * A.1,
   B.1 * C.2.1 + B.2.1 * C.1 - D.1 * A.2.1 - D.2.1 * A.1,
   B.1 * C.2.2 + B.2.2 * C.1 - D.1 * A.2.2 - D.2.2 * A.1,
   B.2.1 * C.2.1 - D.2.1 * A.2.1,
   B.2.1 * C.2.2 + B.2.2 * C.2.1 - D.2.1 * A.2.2 - D.2.2 * A.2.1,
   B.2.2 * C.2.2 - D.2.2 * A.2.2)

theorem tripQ_quad (e f g : Edge) (α β : ℚ) :
    quadP (tripQ e f g).1 (tripQ e f g).2.1 (tripQ e f g).2.2.1 (tripQ e f g).2.2.2.1
      (tripQ e f g).2.2.2.2.1 (tripQ e f g).2.2.2.2.2 α β
      = ev3 (f.1 - e.1) (f.2 - f.1) α β * ev3 (e.2 - e.1) (g.2 - g.1) α β
        - ev3 (g.1 - e.1) (g.2 - g.1) α β * ev3 (e.2 - e.1) (f.2 - f.1) α β := by
  simp only [tripQ, quadP, ev3_lin]
  ring

/-- **No triple point off a finite set, for one triple.**  If the conic of the triple `(e, f, g)` is not
    identically zero, then for all `k` outside a finite set, and all `ε` outside a finite set, there is no point
    where the drawings of `e`, `f`, `g` meet at once (with any parameters). -/
theorem triple_fin (e f g : Edge) (D1 D2 : ℚ)
    (hK : ¬ ((tripQ e f g).1 = 0 ∧ (tripQ e f g).2.1 = 0 ∧ (tripQ e f g).2.2.1 = 0 ∧
      (tripQ e f g).2.2.2.1 = 0 ∧ (tripQ e f g).2.2.2.2.1 = 0 ∧ (tripQ e f g).2.2.2.2.2 = 0)) :
    ∃ K : Set ℚ, K.Finite ∧ ∀ k ∉ K, ∃ B : Set ℚ, B.Finite ∧ ∀ ε ∉ B, ∀ r t t' : ℚ,
      dpt (D1 + ε) (D2 + k * ε) e r = dpt (D1 + ε) (D2 + k * ε) f t →
      dpt (D1 + ε) (D2 + k * ε) e r = dpt (D1 + ε) (D2 + k * ε) g t' → False := by
  obtain ⟨K, hKf, hK'⟩ := bad_fin D1 D2 _ _ _ _ _ _ hK
  refine ⟨K, hKf, fun k hk => ?_⟩
  obtain ⟨B, hB, hB'⟩ := hK' k hk
  refine ⟨B, hB, fun ε hε r t t' hf hg => ?_⟩
  have h0 := tri_conic (D1 + ε) (D2 + k * ε) e f g r t t' hf hg
  exact hB' ε hε (by rw [tripQ_quad]; exact h0)

/-! ### 3. Triples with a linear obstruction -/

/-- the drawn form `ev3 x y` is identically zero -/
def zl (x y : Pt) : Prop := (lin3 x y).1 = 0 ∧ (lin3 x y).2.1 = 0 ∧ (lin3 x y).2.2 = 0

theorem zl_ev {x y : Pt} (h : zl x y) (α β : ℚ) : ev3 x y α β = 0 := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [ev3_lin, h0, h1, h2]; ring

/-- the statement `NoTriple` for one triple `x = (e, f, g)` along `(D1 + ε, D2 + k ε)` -/
def NTk (x : Edge × Edge × Edge) (D1 D2 k ε : ℚ) : Prop :=
  ∀ r t t' : ℚ, 0 < r → r < 1 → 0 < t → t < 1 → 0 < t' → t' < 1 →
    dpt (D1 + ε) (D2 + k * ε) x.1 r = dpt (D1 + ε) (D2 + k * ε) x.2.1 t →
    dpt (D1 + ε) (D2 + k * ε) x.1 r = dpt (D1 + ε) (D2 + k * ε) x.2.2 t' → False

/-- the triple `(e, f, g)` is good: for generic `k`, a finite set of `ε` is bad -/
def TripGood (e f g : Edge) (D1 D2 : ℚ) : Prop :=
  ∃ K : Set ℚ, K.Finite ∧ ∀ k ∉ K, ∃ B : Set ℚ, B.Finite ∧ ∀ ε ∉ B, NTk (e, f, g) D1 D2 k ε

/-- a nonzero quadratic that vanishes at every triple point gives a good triple -/
theorem trip_of_P (e f g : Edge) (D1 D2 c0 c1 c2 c3 c4 c5 : ℚ)
    (hc : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0))
    (hP : ∀ α β r t t' : ℚ, 0 < r → r < 1 → 0 < t → t < 1 → 0 < t' → t' < 1 →
      dpt α β e r = dpt α β f t → dpt α β e r = dpt α β g t' → quadP c0 c1 c2 c3 c4 c5 α β = 0) :
    TripGood e f g D1 D2 := by
  obtain ⟨K, hKf, hK'⟩ := bad_fin D1 D2 c0 c1 c2 c3 c4 c5 hc
  refine ⟨K, hKf, fun k hk => ?_⟩
  obtain ⟨B, hB, hB'⟩ := hK' k hk
  refine ⟨B, hB, fun ε hε r t t' hr0 hr1 ht0 ht1 ht0' ht1' hf hg => hB' ε hε ?_⟩
  exact hP _ _ r t t' hr0 hr1 ht0 ht1 ht0' ht1' hf hg

/-- `B ≡ 0` is not needed; here `A ≡ 0` and `B ≢ 0`: the triple gives the linear condition `B = 0` -/
theorem trip_lin_B (e f g : Edge) (D1 D2 : ℚ) (hA : zl (e.2 - e.1) (f.2 - f.1))
    (hB : ¬ zl (f.1 - e.1) (f.2 - f.1)) : TripGood e f g D1 D2 := by
  refine trip_of_P e f g D1 D2 (lin3 (f.1 - e.1) (f.2 - f.1)).1 (lin3 (f.1 - e.1) (f.2 - f.1)).2.1
    (lin3 (f.1 - e.1) (f.2 - f.1)).2.2 0 0 0 (fun h => hB ⟨h.1, h.2.1, h.2.2.1⟩) ?_
  intro α β r t t' hr0 hr1 ht0 ht1 ht0' ht1' hf _
  have h := tri_rel α β e f r t hf
  have hq : quadP (lin3 (f.1 - e.1) (f.2 - f.1)).1 (lin3 (f.1 - e.1) (f.2 - f.1)).2.1
      (lin3 (f.1 - e.1) (f.2 - f.1)).2.2 0 0 0 α β = ev3 (f.1 - e.1) (f.2 - f.1) α β := by
    rw [ev3_lin]; unfold quadP; ring
  rw [hq, ← h, zl_ev hA, mul_zero]

/-- `A ≢ 0` and `B ≡ 0`: the triple gives `r A = 0`, so `A = 0` since `r ≠ 0` -/
theorem trip_lin_A (e f g : Edge) (D1 D2 : ℚ) (hB : zl (f.1 - e.1) (f.2 - f.1))
    (hA : ¬ zl (e.2 - e.1) (f.2 - f.1)) : TripGood e f g D1 D2 := by
  refine trip_of_P e f g D1 D2 (lin3 (e.2 - e.1) (f.2 - f.1)).1 (lin3 (e.2 - e.1) (f.2 - f.1)).2.1
    (lin3 (e.2 - e.1) (f.2 - f.1)).2.2 0 0 0 (fun h => hA ⟨h.1, h.2.1, h.2.2.1⟩) ?_
  intro α β r t t' hr0 hr1 ht0 ht1 ht0' ht1' hf _
  have h := tri_rel α β e f r t hf
  rw [zl_ev hB, mul_eq_zero] at h
  have hq : quadP (lin3 (e.2 - e.1) (f.2 - f.1)).1 (lin3 (e.2 - e.1) (f.2 - f.1)).2.1
      (lin3 (e.2 - e.1) (f.2 - f.1)).2.2 0 0 0 α β = ev3 (e.2 - e.1) (f.2 - f.1) α β := by
    rw [ev3_lin]; unfold quadP; ring
  rw [hq]
  exact h.resolve_left hr0.ne'

/-- `C ≡ 0` and `D ≢ 0`: the triple gives `D = r C = 0` -/
theorem trip_lin_D (e f g : Edge) (D1 D2 : ℚ) (hC : zl (e.2 - e.1) (g.2 - g.1))
    (hD : ¬ zl (g.1 - e.1) (g.2 - g.1)) : TripGood e f g D1 D2 := by
  refine trip_of_P e f g D1 D2 (lin3 (g.1 - e.1) (g.2 - g.1)).1 (lin3 (g.1 - e.1) (g.2 - g.1)).2.1
    (lin3 (g.1 - e.1) (g.2 - g.1)).2.2 0 0 0 (fun h => hD ⟨h.1, h.2.1, h.2.2.1⟩) ?_
  intro α β r t t' hr0 hr1 ht0 ht1 ht0' ht1' _ hg
  have h := tri_rel α β e g r t' hg
  rw [zl_ev hC, mul_zero] at h
  have hq : quadP (lin3 (g.1 - e.1) (g.2 - g.1)).1 (lin3 (g.1 - e.1) (g.2 - g.1)).2.1
      (lin3 (g.1 - e.1) (g.2 - g.1)).2.2 0 0 0 α β = ev3 (g.1 - e.1) (g.2 - g.1) α β := by
    rw [ev3_lin]; unfold quadP; ring
  rw [hq]
  exact h.symm

/-- `D ≡ 0` and `C ≢ 0`: the triple gives `C = 0`, since `r C = D = 0` and `r ≠ 0` -/
theorem trip_lin_C (e f g : Edge) (D1 D2 : ℚ) (hD : zl (g.1 - e.1) (g.2 - g.1))
    (hC : ¬ zl (e.2 - e.1) (g.2 - g.1)) : TripGood e f g D1 D2 := by
  refine trip_of_P e f g D1 D2 (lin3 (e.2 - e.1) (g.2 - g.1)).1 (lin3 (e.2 - e.1) (g.2 - g.1)).2.1
    (lin3 (e.2 - e.1) (g.2 - g.1)).2.2 0 0 0 (fun h => hC ⟨h.1, h.2.1, h.2.2.1⟩) ?_
  intro α β r t t' hr0 hr1 ht0 ht1 ht0' ht1' _ hg
  have h := tri_rel α β e g r t' hg
  rw [zl_ev hD, mul_eq_zero] at h
  have hq : quadP (lin3 (e.2 - e.1) (g.2 - g.1)).1 (lin3 (e.2 - e.1) (g.2 - g.1)).2.1
      (lin3 (e.2 - e.1) (g.2 - g.1)).2.2 0 0 0 α β = ev3 (e.2 - e.1) (g.2 - g.1) α β := by
    rw [ev3_lin]; unfold quadP; ring
  rw [hq]
  exact h.resolve_left hr0.ne'

/-- **Residual triples.**  The triples not covered by the linear obstructions above and by the conic:
    (i) `e ∥ f` with `e, f` collinear, (ii) `e ∥ g` with `e, g` collinear, or (iii) all four linear forms
    `A, B, C, D` are nonzero and the conic `B C - D A` vanishes identically.  Only (iii) and the collinear
    cases need further geometry (the disjointness of `PairOK`). -/
def Resid (e f g : Edge) : Prop :=
  (zl (e.2 - e.1) (f.2 - f.1) ∧ zl (f.1 - e.1) (f.2 - f.1)) ∨
  (zl (e.2 - e.1) (g.2 - g.1) ∧ zl (g.1 - e.1) (g.2 - g.1)) ∨
  ((tripQ e f g).1 = 0 ∧ (tripQ e f g).2.1 = 0 ∧ (tripQ e f g).2.2.1 = 0 ∧
    (tripQ e f g).2.2.2.1 = 0 ∧ (tripQ e f g).2.2.2.2.1 = 0 ∧ (tripQ e f g).2.2.2.2.2 = 0 ∧
    ¬ zl (e.2 - e.1) (f.2 - f.1) ∧ ¬ zl (f.1 - e.1) (f.2 - f.1) ∧
    ¬ zl (e.2 - e.1) (g.2 - g.1) ∧ ¬ zl (g.1 - e.1) (g.2 - g.1))

/-- **Dichotomy.**  Every triple is good, or it is residual. -/
theorem triple_dich (e f g : Edge) (D1 D2 : ℚ) : TripGood e f g D1 D2 ∨ Resid e f g := by
  by_cases hAf : zl (e.2 - e.1) (f.2 - f.1)
  · by_cases hBf : zl (f.1 - e.1) (f.2 - f.1)
    · exact Or.inr (Or.inl ⟨hAf, hBf⟩)
    · exact Or.inl (trip_lin_B e f g D1 D2 hAf hBf)
  · by_cases hBf : zl (f.1 - e.1) (f.2 - f.1)
    · exact Or.inl (trip_lin_A e f g D1 D2 hBf hAf)
    · by_cases hCg : zl (e.2 - e.1) (g.2 - g.1)
      · by_cases hDg : zl (g.1 - e.1) (g.2 - g.1)
        · exact Or.inr (Or.inr (Or.inl ⟨hCg, hDg⟩))
        · exact Or.inl (trip_lin_D e f g D1 D2 hCg hDg)
      · by_cases hDg : zl (g.1 - e.1) (g.2 - g.1)
        · exact Or.inl (trip_lin_C e f g D1 D2 hDg hCg)
        · by_cases hQ : (tripQ e f g).1 = 0 ∧ (tripQ e f g).2.1 = 0 ∧ (tripQ e f g).2.2.1 = 0 ∧
              (tripQ e f g).2.2.2.1 = 0 ∧ (tripQ e f g).2.2.2.2.1 = 0 ∧ (tripQ e f g).2.2.2.2.2 = 0
          · exact Or.inr (Or.inr (Or.inr ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1,
              hQ.2.2.2.2.2, hAf, hBf, hCg, hDg⟩))
          · refine Or.inl (trip_of_P e f g D1 D2 _ _ _ _ _ _ hQ (fun α β r t t' _ _ _ _ _ _ hf hg => ?_))
            rw [tripQ_quad]
            exact tri_conic α β e f g r t t' hf hg

/-! ### 4. Finitely many triples -/

/-- the ordered triples of edges of the polygons in `Ls` -/
def triplesOf (Ls : List (List Pt)) : List (Edge × Edge × Edge) :=
  Ls.flatMap fun L => (edges L).flatMap fun e => (edges L).flatMap fun f => (edges L).map fun g => (e, f, g)

theorem mem_triplesOf {Ls : List (List Pt)} {L : List Pt} (hL : L ∈ Ls) {e f g : Edge}
    (he : e ∈ edges L) (hf : f ∈ edges L) (hg : g ∈ edges L) : (e, f, g) ∈ triplesOf Ls :=
  List.mem_flatMap.2 ⟨L, hL, List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨g, hg, rfl⟩⟩⟩⟩

/-- finitely many triples: the bad sets of the triples are finite, uniformly in `k` -/
theorem tg_list (D1 D2 : ℚ) (Q : Edge × Edge × Edge → Prop) (xs : List (Edge × Edge × Edge))
    (h : ∀ x ∈ xs, ∃ K : Set ℚ, K.Finite ∧ ∀ k ∉ K, ∃ B : Set ℚ, B.Finite ∧
      ∀ ε ∉ B, Q x → NTk x D1 D2 k ε) :
    ∃ K : Set ℚ, K.Finite ∧ ∀ k ∉ K, ∃ B : Set ℚ, B.Finite ∧
      ∀ ε ∉ B, ∀ x ∈ xs, Q x → NTk x D1 D2 k ε := by
  induction xs with
  | nil => exact ⟨∅, Set.finite_empty, fun k _ => ⟨∅, Set.finite_empty, fun ε _ x hx => by simp at hx⟩⟩
  | cons x xs ih =>
    obtain ⟨Kx, hKx, hx⟩ := h x (by simp)
    obtain ⟨K', hK', h'⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨Kx ∪ K', hKx.union hK', fun k hk => ?_⟩
    obtain ⟨Bx, hBx, hBx'⟩ := hx k (fun h => hk (Or.inl h))
    obtain ⟨B', hB', hB''⟩ := h' k (fun h => hk (Or.inr h))
    refine ⟨Bx ∪ B', hBx.union hB', fun ε hε y hy hQy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact hBx' ε (fun h => hε (Or.inl h)) hQy
    · exact hB'' ε (fun h => hε (Or.inr h)) y hy' hQy

/-- **No triple points, conditional on the residual triples.**  For all polygons of the list and all `k` outside a
    finite set, `NoTriple` holds for all but finitely many `ε`.  The hypothesis `hRes` says that the residual
    triples (see `Resid`) are good; it is the only input not proved here. -/
theorem noTriple_line_cond (Ls : List (List Pt)) (D1 D2 : ℚ)
    (hRes : ∀ x : Edge × Edge × Edge,
      ((∃ L ∈ Ls, x.1 ∈ edges L ∧ x.2.1 ∈ edges L ∧ x.2.2 ∈ edges L) ∧ x.2.1 ≠ x.2.2 ∧
        nonAdj x.1 x.2.1 = true ∧ nonAdj x.1 x.2.2 = true) →
      Resid x.1 x.2.1 x.2.2 → TripGood x.1 x.2.1 x.2.2 D1 D2) :
    ∃ K : Set ℚ, K.Finite ∧ ∀ L ∈ Ls, ∀ k ∉ K, ∃ B : Finset ℚ, ∀ ε : ℚ, ε ∉ B →
      NoTriple (D1 + ε) (D2 + k * ε) (edges L) := by
  classical
  let Q : Edge × Edge × Edge → Prop := fun x =>
    (∃ L ∈ Ls, x.1 ∈ edges L ∧ x.2.1 ∈ edges L ∧ x.2.2 ∈ edges L) ∧ x.2.1 ≠ x.2.2 ∧
      nonAdj x.1 x.2.1 = true ∧ nonAdj x.1 x.2.2 = true
  have key : ∀ e f g : Edge, Q (e, f, g) → TripGood e f g D1 D2 := by
    intro e f g hQ
    rcases triple_dich e f g D1 D2 with hT | hR
    · exact hT
    · exact hRes (e, f, g) hQ hR
  obtain ⟨K, hK, hK'⟩ := tg_list D1 D2 Q (triplesOf Ls) (by
    rintro ⟨e, f, g⟩ _
    by_cases hQ : Q (e, f, g)
    · obtain ⟨K, hK, hK'⟩ := key e f g hQ
      exact ⟨K, hK, fun k hk => by
        obtain ⟨B, hB, hB'⟩ := hK' k hk
        exact ⟨B, hB, fun ε hε _ => hB' ε hε⟩⟩
    · exact ⟨∅, Set.finite_empty, fun k _ => ⟨∅, Set.finite_empty, fun ε _ h => absurd h hQ⟩⟩)
  refine ⟨K, hK, fun L hL k hk => ?_⟩
  obtain ⟨B, hB, hB'⟩ := hK' k hk
  refine ⟨hB.toFinset, fun ε hε => ?_⟩
  rw [Set.Finite.mem_toFinset] at hε
  unfold NoTriple
  intro e he f hf g hg hfg hef heg r t t' hr0 hr1 ht0 ht1 ht0' ht1' h1 h2
  exact hB' ε hε (e, f, g) (mem_triplesOf hL he hf hg) ⟨⟨L, hL, he, hf, hg⟩, hfg, hef, heg⟩
    r t t' hr0 hr1 ht0 ht1 ht0' ht1' h1 h2

/-- **The line of directions, conditional on the residual triples.** -/
theorem exists_good_line_cond (Ls : List (List Pt)) (hS : ∀ L ∈ Ls, Simple L) (D1 D2 : ℚ)
    (hRes : ∀ x : Edge × Edge × Edge,
      ((∃ L ∈ Ls, x.1 ∈ edges L ∧ x.2.1 ∈ edges L ∧ x.2.2 ∈ edges L) ∧ x.2.1 ≠ x.2.2 ∧
        nonAdj x.1 x.2.1 = true ∧ nonAdj x.1 x.2.2 = true) →
      Resid x.1 x.2.1 x.2.2 → TripGood x.1 x.2.1 x.2.2 D1 D2) :
    ∃ u v : ℚ, ∀ L ∈ Ls, ∃ B : Finset ℚ, ∀ ε : ℚ, ε ∉ B →
      Reg (D1 + ε * u) (D2 + ε * v) (edges L) :=
  exists_good_line Ls hS D1 D2 (noTriple_line_cond Ls D1 D2 hRes)

end Lean42
