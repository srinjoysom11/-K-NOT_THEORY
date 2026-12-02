/-
  Lean42.TripleIII -- the conic case (iii) of the triple points, and `NoTriple` off a finite set.

  Case (iii) of `Resid`: the conic `B C - D A` of a triple `(e, f, g)` vanishes identically, and none of the linear
  forms `A, B, C, D` (the drawn determinants of `tri_rel`) does.  Write each form as `c0 + c1 α + c2 β`.  The identity
  `B C = D A` of quadratic forms (homogenised in a third variable) has only two kinds of solutions with `A ≠ 0`
  (`cls_forms`):
  (1) `B = l A` and `D = l C`: the point `e(l)` lies on the line of `f` (and of `g`).  At a triple point with `A ≠ 0`
      the parameter on `e` is `r = B / A = l`, and the drawn meeting of `e` and `f` is then a meeting in space, at a
      point interior to `e` and `f`.  A simple polygon has none.
  (2) `C = m A` and `D = m B` (`m ≠ 0`): `g` lies in the plane through `f` parallel to `e`.  At a triple point with
      `A ≠ 0`, the points of `f` and `g` drawn at the same place differ by a vector that lies in this plane and is
      parallel to the drawing direction; the direction is not parallel to the plane (that is `A ≠ 0`), so the
      points coincide in space, at a point interior to `f` and `g`.  Again a simple polygon has none.
  So at every triple point `A = 0`, a nonzero affine condition, and `trip_of_P` gives the finiteness.
-/
import Lean42.TripleRes

set_option autoImplicit false

namespace Lean42

/-! ### 1. Quadratic forms that factor -/

/-- the linear form with coefficients `a` at `(x, y, z)` -/
def lf3 (a : ℚ × ℚ × ℚ) (x y z : ℚ) : ℚ := a.1 * x + a.2.1 * y + a.2.2 * z

def NZ (a : ℚ × ℚ × ℚ) : Prop := ¬ (a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2 = 0)

/-- `b` is a multiple of `a` when every zero of `a` is a zero of `b` -/
theorem par_forms {a b : ℚ × ℚ × ℚ} (ha : NZ a) (h : ∀ x y z, lf3 a x y z = 0 → lf3 b x y z = 0) :
    ∃ l : ℚ, b.1 = l * a.1 ∧ b.2.1 = l * a.2.1 ∧ b.2.2 = l * a.2.2 := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  simp only [lf3] at h ⊢
  simp only [NZ] at ha
  by_cases h0 : a0 = 0
  · by_cases h1 : a1 = 0
    · have h2 : a2 ≠ 0 := fun h2 => ha ⟨h0, h1, h2⟩
      refine ⟨b2 / a2, ?_, ?_, by field_simp⟩
      · have := h 1 0 0 (by rw [h0]; ring); field_simp; linear_combination a2 * this - b2 * h0
      · have := h 0 1 0 (by rw [h1]; ring); field_simp; linear_combination a2 * this - b2 * h1
    · refine ⟨b1 / a1, ?_, by field_simp, ?_⟩
      · have := h 1 0 0 (by rw [h0]; ring); field_simp; linear_combination a1 * this - b1 * h0
      · have := h 0 (-a2) a1 (by ring); field_simp; linarith
  · refine ⟨b0 / a0, by field_simp, ?_, ?_⟩
    · have := h (-a1) a0 0 (by ring); field_simp; linarith
    · have := h (-a2) 0 a0 (by ring); field_simp; linarith

/-- a point where `a` is not zero -/
theorem exists_nz {a : ℚ × ℚ × ℚ} (ha : NZ a) : ∃ x y z, lf3 a x y z ≠ 0 := by
  obtain ⟨a0, a1, a2⟩ := a
  simp only [NZ] at ha
  simp only [lf3]
  by_cases h0 : a0 = 0
  · by_cases h1 : a1 = 0
    · exact ⟨0, 0, 1, by simpa using fun h2 => ha ⟨h0, h1, h2⟩⟩
    · exact ⟨0, 1, 0, by simpa using h1⟩
  · exact ⟨1, 0, 0, by simpa using h0⟩

/-- if `a q = 0` as forms and `a ≠ 0`, then `q = 0` -/
theorem zero_forms {a q : ℚ × ℚ × ℚ} (ha : NZ a) (h : ∀ x y z, lf3 a x y z * lf3 q x y z = 0) :
    q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 = 0 := by
  obtain ⟨x0, y0, z0, h0⟩ := exists_nz ha
  have hq0 : lf3 q x0 y0 z0 = 0 := (mul_eq_zero.1 (h x0 y0 z0)).resolve_left h0
  have hz : ∀ x y z, lf3 a x y z = 0 → lf3 q x y z = 0 := by
    intro x y z hx
    have h1 := h (x + x0) (y + y0) (z + z0)
    have e1 : lf3 a (x + x0) (y + y0) (z + z0) = lf3 a x0 y0 z0 := by
      have : lf3 a (x + x0) (y + y0) (z + z0) = lf3 a x y z + lf3 a x0 y0 z0 := by simp only [lf3]; ring
      rw [this, hx, zero_add]
    have e2 : lf3 q (x + x0) (y + y0) (z + z0) = lf3 q x y z + lf3 q x0 y0 z0 := by simp only [lf3]; ring
    rw [e1, e2, hq0, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left h0
  obtain ⟨l, h1, h2, h3⟩ := par_forms ha hz
  have : l * lf3 a x0 y0 z0 = 0 := by
    rw [← hq0]; simp only [lf3]; rw [h1, h2, h3]; ring
  have hl : l = 0 := (mul_eq_zero.1 this).resolve_right h0
  rw [hl] at h1 h2 h3
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

/-- **Classification.** If `b c = p a` as quadratic forms and `a ≠ 0`, then `b = l a, p = l c` or
`c = m a, p = m b`. -/
theorem cls_forms {a b c p : ℚ × ℚ × ℚ} (ha : NZ a)
    (hF : ∀ x y z, lf3 b x y z * lf3 c x y z = lf3 p x y z * lf3 a x y z) :
    (∃ l : ℚ, (b.1 = l * a.1 ∧ b.2.1 = l * a.2.1 ∧ b.2.2 = l * a.2.2) ∧
      (p.1 = l * c.1 ∧ p.2.1 = l * c.2.1 ∧ p.2.2 = l * c.2.2)) ∨
    (∃ m : ℚ, (c.1 = m * a.1 ∧ c.2.1 = m * a.2.1 ∧ c.2.2 = m * a.2.2) ∧
      (p.1 = m * b.1 ∧ p.2.1 = m * b.2.1 ∧ p.2.2 = m * b.2.2)) := by
  -- the rest after dividing by `a`: `p - k c` (or `p - k b`) times `a` vanishes
  have rest : ∀ (k : ℚ) (u : ℚ × ℚ × ℚ), (∀ x y z, lf3 p x y z * lf3 a x y z = k * lf3 a x y z * lf3 u x y z) →
      p.1 = k * u.1 ∧ p.2.1 = k * u.2.1 ∧ p.2.2 = k * u.2.2 := by
    intro k u hk
    have := zero_forms (q := (p.1 - k * u.1, p.2.1 - k * u.2.1, p.2.2 - k * u.2.2)) ha (fun x y z => by
      have := hk x y z; simp only [lf3] at this ⊢; linear_combination this)
    obtain ⟨h1, h2, h3⟩ := this
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases hK : ∀ x y z, lf3 a x y z = 0 → lf3 b x y z = 0
  · obtain ⟨l, hl⟩ := par_forms ha hK
    refine Or.inl ⟨l, hl, rest l c fun x y z => ?_⟩
    rw [← hF x y z]; simp only [lf3]; rw [hl.1, hl.2.1, hl.2.2]; ring
  · push_neg at hK
    obtain ⟨x0, y0, z0, hx0, hx1⟩ := hK
    have hc0 : lf3 c x0 y0 z0 = 0 := by
      have h := hF x0 y0 z0; rw [hx0, mul_zero] at h; exact (mul_eq_zero.1 h).resolve_left hx1
    have hc : ∀ x y z, lf3 a x y z = 0 → lf3 c x y z = 0 := by
      intro x y z hy
      by_contra hcy
      have hby : lf3 b x y z = 0 := by
        have h := hF x y z; rw [hy, mul_zero] at h; exact (mul_eq_zero.1 h).resolve_right hcy
      have key := hF (x0 + x) (y0 + y) (z0 + z)
      have ea : lf3 a (x0 + x) (y0 + y) (z0 + z) = 0 := by
        have : lf3 a (x0 + x) (y0 + y) (z0 + z) = lf3 a x0 y0 z0 + lf3 a x y z := by simp only [lf3]; ring
        rw [this, hx0, hy, add_zero]
      have eb : lf3 b (x0 + x) (y0 + y) (z0 + z) = lf3 b x0 y0 z0 := by
        have : lf3 b (x0 + x) (y0 + y) (z0 + z) = lf3 b x0 y0 z0 + lf3 b x y z := by simp only [lf3]; ring
        rw [this, hby, add_zero]
      have ec : lf3 c (x0 + x) (y0 + y) (z0 + z) = lf3 c x y z := by
        have : lf3 c (x0 + x) (y0 + y) (z0 + z) = lf3 c x0 y0 z0 + lf3 c x y z := by simp only [lf3]; ring
        rw [this, hc0, zero_add]
      rw [ea, eb, ec, mul_zero] at key
      exact mul_ne_zero hx1 hcy key
    obtain ⟨m, hm⟩ := par_forms ha hc
    refine Or.inr ⟨m, hm, rest m b fun x y z => ?_⟩
    rw [← hF x y z]; simp only [lf3]; rw [hm.1, hm.2.1, hm.2.2]; ring

/-! ### 2. Two drawn points that coincide -/

/-- two points drawn at the same place with the same height are equal -/
theorem pt_eq_of_dv {α β : ℚ} {P Q : Pt} (h0 : P 0 + α * P 2 = Q 0 + α * Q 2) (h1 : P 1 + β * P 2 = Q 1 + β * Q 2)
    (h2 : P 2 = Q 2) : P = Q := by
  funext i
  fin_cases i
  · show P 0 = Q 0; rw [h2] at h0; linarith
  · show P 1 = Q 1; rw [h2] at h1; linarith
  · exact h2

/-- **Case (1).** Two points drawn at the same place whose difference is parallel to an edge `y` coincide, if the
drawing of `y` is not a point (`ev3 x y ≠ 0` for some `x`). -/
theorem pt_eq_of_cross {α β : ℚ} {P Q x y : Pt} (h0 : P 0 + α * P 2 = Q 0 + α * Q 2)
    (h1 : P 1 + β * P 2 = Q 1 + β * Q 2) (hc0 : cr0 (P - Q) y = 0) (hc1 : cr1 (P - Q) y = 0)
    (hA : ev3 x y α β ≠ 0) : P = Q := by
  refine pt_eq_of_dv h0 h1 ?_
  by_contra hu
  have hu' : P 2 - Q 2 ≠ 0 := sub_ne_zero.2 hu
  simp only [cr0, cr1, Pi.sub_apply] at hc0 hc1
  have k1 : y 1 + β * y 2 = 0 := by
    have : (P 2 - Q 2) * (y 1 + β * y 2) = 0 := by linear_combination -hc0 + y 2 * h1
    exact (mul_eq_zero.1 this).resolve_left hu'
  have k0 : y 0 + α * y 2 = 0 := by
    have : (P 2 - Q 2) * (y 0 + α * y 2) = 0 := by linear_combination hc1 + y 2 * h0
    exact (mul_eq_zero.1 this).resolve_left hu'
  apply hA
  simp only [ev3, cr0, cr1, cr2]
  linear_combination (x 0 + α * x 2) * k1 - (x 1 + β * x 2) * k0

theorem dpt_eq_lerp (α β : ℚ) (e : Edge) (r : ℚ) :
    dpt α β e r = ((lerp3 e.1 e.2 r) 0 + α * (lerp3 e.1 e.2 r) 2, (lerp3 e.1 e.2 r) 1 + β * (lerp3 e.1 e.2 r) 2) := by
  rw [dpt_coords]; simp only [lerp3_apply]

/-! ### 3. The conic case -/

theorem ev3_lf (x y : Pt) (α β : ℚ) : ev3 x y α β = lf3 (lin3 x y) 1 α β := by
  rw [ev3_lin]; simp only [lf3]; ring

/-- **The conic case (iii) is good.** -/
theorem tripGood_iii (e f g : Edge) (D1 D2 : ℚ) (hpef : PairOK e f) (hpfg : PairOK f g)
    (hne : e.1 ≠ e.2) (hnf : f.1 ≠ f.2) (h : ResidIII e f g) : TripGood e f g D1 D2 := by
  obtain ⟨q0, q1, q2, q3, q4, q5, hA, -, hC, -⟩ := h
  set A := lin3 (e.2 - e.1) (f.2 - f.1) with hAd
  set B := lin3 (f.1 - e.1) (f.2 - f.1) with hBd
  set C := lin3 (e.2 - e.1) (g.2 - g.1) with hCd
  set D := lin3 (g.1 - e.1) (g.2 - g.1) with hDd
  have hF : ∀ x y z, lf3 B x y z * lf3 C x y z = lf3 D x y z * lf3 A x y z := by
    intro x y z
    dsimp only [tripQ] at q0 q1 q2 q3 q4 q5
    simp only [lf3]
    linear_combination x ^ 2 * q0 + x * y * q1 + x * z * q2 + y ^ 2 * q3 + y * z * q4 + z ^ 2 * q5
  have hAnz : NZ A := hA
  refine trip_of_P e f g D1 D2 A.1 A.2.1 A.2.2 0 0 0 (fun hc => hAnz ⟨hc.1, hc.2.1, hc.2.2.1⟩) ?_
  intro α β r t t' hr0 hr1 ht0 ht1 ht0' ht1' hf hg
  have hq : quadP A.1 A.2.1 A.2.2 0 0 0 α β = ev3 (e.2 - e.1) (f.2 - f.1) α β := by
    rw [ev3_lin]; simp only [quadP]; ring
  rw [hq]
  by_contra hA0
  have hrel := tri_rel α β e f r t hf
  rw [dpt_eq_lerp, dpt_eq_lerp, Prod.mk.injEq] at hf hg
  rcases cls_forms hAnz hF with ⟨l, hBl, -⟩ | ⟨m, hCm, hDm⟩
  · -- case (1): `e(r)` is a point of `f` in space
    have hr : r = l := by
      have e1 : ev3 (f.1 - e.1) (f.2 - f.1) α β = l * ev3 (e.2 - e.1) (f.2 - f.1) α β := by
        rw [ev3_lf, ev3_lf]; simp only [lf3]; rw [← hBd, ← hAd, hBl.1, hBl.2.1, hBl.2.2]; ring
      rw [e1] at hrel
      have : (r - l) * ev3 (e.2 - e.1) (f.2 - f.1) α β = 0 := by linear_combination hrel
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hA0)
    subst hr
    have b0 := hBl.1
    have b1 := hBl.2.1
    have b2 := hBl.2.2
    simp only [hBd, hAd, lin3, cr0, cr1, cr2, Pi.sub_apply] at b0 b1 b2
    have hPQ : lerp3 e.1 e.2 r = lerp3 f.1 f.2 t := by
      refine pt_eq_of_cross (x := e.2 - e.1) (y := f.2 - f.1) hf.1 hf.2 ?_ ?_ hA0
      · simp only [cr0, Pi.sub_apply, lerp3_apply]; linear_combination b1
      · simp only [cr1, Pi.sub_apply, lerp3_apply]; linear_combination b2
    have hok := hpef _ (lerp_mem _ _ _ hr0.le hr1.le) (by rw [hPQ]; exact lerp_mem _ _ _ ht0.le ht1.le)
    have hn := lerp_ne_ends hne hr0 hr1
    rcases hok.1 with h | h
    · exact hn.1 h
    · exact hn.2 h
  · -- case (2): the points of `f` and `g` drawn at the triple point coincide in space
    have hm : m ≠ 0 := by
      rintro rfl
      apply hC
      exact ⟨by simpa using hCm.1, by simpa using hCm.2.1, by simpa using hCm.2.2⟩
    have z0 := hCm.1
    have z1 := hCm.2.1
    have z2 := hCm.2.2
    have y0 := hDm.1
    have y1 := hDm.2.1
    have y2 := hDm.2.2
    simp only [hCd, hAd, hDd, hBd, lin3, cr0, cr1, cr2, Pi.sub_apply] at z0 z1 z2 y0 y1 y2
    have hfg0 : lerp3 f.1 f.2 t 0 + α * lerp3 f.1 f.2 t 2 = lerp3 g.1 g.2 t' 0 + α * lerp3 g.1 g.2 t' 2 :=
      hf.1.symm.trans hg.1
    have hfg1 : lerp3 f.1 f.2 t 1 + β * lerp3 f.1 f.2 t 2 = lerp3 g.1 g.2 t' 1 + β * lerp3 g.1 g.2 t' 2 :=
      hf.2.symm.trans hg.2
    have hu : m * (lerp3 f.1 f.2 t 2 - lerp3 g.1 g.2 t' 2) * ev3 (f.2 - f.1) (e.2 - e.1) α β = 0 := by
      simp only [lerp3_apply] at hfg0 hfg1 ⊢
      simp only [ev3, cr0, cr1, cr2, Pi.sub_apply]
      linear_combination
        (-m * ((f.2 1 - f.1 1) * (e.2 2 - e.1 2) - (f.2 2 - f.1 2) * (e.2 1 - e.1 1))) * hfg0
        + (-m * ((f.2 2 - f.1 2) * (e.2 0 - e.1 0) - (f.2 0 - f.1 0) * (e.2 2 - e.1 2))) * hfg1
        - ((e.2 0 - e.1 0) * (-y1) + (e.2 1 - e.1 1) * (-y2) + (e.2 2 - e.1 2) * y0)
        - ((g.1 0 - e.1 0) * (-z1) + (g.1 1 - e.1 1) * (-z2) + (g.1 2 - e.1 2) * z0)
        - m * t' * ((f.2 0 - f.1 0) * (-z1) + (f.2 1 - f.1 1) * (-z2) + (f.2 2 - f.1 2) * z0)
    have hA' : ev3 (f.2 - f.1) (e.2 - e.1) α β ≠ 0 := by
      rw [ev3_swap]; exact neg_ne_zero.2 hA0
    have h2 : lerp3 f.1 f.2 t 2 = lerp3 g.1 g.2 t' 2 := by
      have := (mul_eq_zero.1 hu).resolve_right hA'
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hm)
    have hPQ := pt_eq_of_dv hfg0 hfg1 h2
    have hok := hpfg _ (lerp_mem _ _ _ ht0.le ht1.le) (by rw [hPQ]; exact lerp_mem _ _ _ ht0'.le ht1'.le)
    have hn := lerp_ne_ends hnf ht0 ht1
    rcases hok.1 with h | h
    · exact hn.1 h
    · exact hn.2 h

/-! ### 4. No triple points, and regularity along a line of directions -/

/-- **No triple points off a finite set.** For simple polygons, along the line of directions `(D1 + ε, D2 + k ε)`:
for all `k` outside a finite set, all `ε` outside a finite set (depending on the polygon) give no triple point. -/
theorem noTriple_line (Ls : List (List Pt)) (hS : ∀ L ∈ Ls, Simple L) (D1 D2 : ℚ) :
    ∃ K : Set ℚ, K.Finite ∧ ∀ L ∈ Ls, ∀ k ∉ K, ∃ B : Finset ℚ, ∀ ε : ℚ, ε ∉ B →
      NoTriple (D1 + ε) (D2 + k * ε) (edges L) := by
  refine noTriple_line_iii Ls hS D1 D2 ?_
  rintro ⟨e, f, g⟩ ⟨⟨L, hL, he, hf, hg⟩, hfg, hn1, -⟩ hIII
  exact tripGood_iii e f g D1 D2 ((hS L hL).2.2 e he f hf (nonAdj_ne hn1)) ((hS L hL).2.2 f hf g hg hfg)
    (edge_ne (hS L hL) he) (edge_ne (hS L hL) hf) hIII

/-- **A good line of directions.** For finitely many simple polygons and a base direction `(D1, D2)` there is a
line `(D1 + ε u, D2 + ε v)` along which every polygon is regular for all but finitely many `ε`. -/
theorem exists_reg_line (Ls : List (List Pt)) (hS : ∀ L ∈ Ls, Simple L) (D1 D2 : ℚ) :
    ∃ u v : ℚ, ∀ L ∈ Ls, ∃ B : Finset ℚ, ∀ ε : ℚ, ε ∉ B → Reg (D1 + ε * u) (D2 + ε * v) (edges L) :=
  exists_good_line Ls hS D1 D2 (noTriple_line Ls hS D1 D2)

end Lean42
