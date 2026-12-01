/-
  Lean42.Bisect -- bisecting an edge: `B = (a, b)` is replaced by `L = (a, c)`, `R = (c, b)` with `c = a + μ (b - a)`,
  `0 < μ < 1` (DELTA_TO_R.md, 2.7, lemma S/V; the inverse step merges two collinear edges).  The code only changes by a
  renaming: a crossing with `B` at parameter `t` becomes a crossing with `L` (`t < μ`, parameter `t / μ`) or with `R`
  (`t > μ`, parameter `(t - μ) / (1 - μ)`), at the same parameter on the strand and with the same over/under bit and sign.
-/
import Lean42.StepCLast

namespace Lean42

section bisect

/-- the point of the segment `ab` at parameter `μ` is a point of `L` and `R` -/
theorem lerp3_comp_left (a b : Pt) (μ τ : ℚ) (hμ : μ ≠ 0) :
    lerp3 a (lerp3 a b μ) (τ / μ) = lerp3 a b τ := by
  ext i
  simp only [lerp3_apply]
  field_simp
  ring

theorem lerp3_comp_right (a b : Pt) (μ τ : ℚ) (hμ : μ ≠ 1) :
    lerp3 (lerp3 a b μ) b ((τ - μ) / (1 - μ)) = lerp3 a b τ := by
  have h1 : (1 - μ) ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
  ext i
  simp only [lerp3_apply]
  field_simp
  ring

/-- the line functions of the two halves are multiples of that of `ab` -/
theorem lf_half_left (α β : ℚ) (a b : Pt) (μ : ℚ) (x : ℚ × ℚ) :
    lf (prj α β a) (prj α β (lerp3 a b μ)) x = μ * lf (prj α β a) (prj α β b) x := by
  rw [prj_lerp3]; simp only [lf, dl]; ring

theorem lf_half_right (α β : ℚ) (a b : Pt) (μ : ℚ) (x : ℚ × ℚ) :
    lf (prj α β (lerp3 a b μ)) (prj α β b) x = (1 - μ) * lf (prj α β a) (prj α β b) x := by
  rw [prj_lerp3]; simp only [lf, dl]; ring

/-- the arithmetic of the two halves -/
theorem half_cond (A0 B0 t μ : ℚ) (hAB : A0 * B0 < 0) (ht : t = A0 / (A0 - B0)) :
    (A0 * ((1 - μ) * A0 + μ * B0) = A0 * (A0 - B0) * (t - μ)) ∧
    (B0 * ((1 - μ) * A0 + μ * B0) = B0 * (A0 - B0) * (t - μ)) ∧ A0 * (A0 - B0) > 0 ∧ B0 * (A0 - B0) < 0 ∧
    (1 - μ) * A0 + μ * B0 = (A0 - B0) * (t - μ) := by
  have hD : A0 - B0 ≠ 0 := by
    intro h
    have : A0 = B0 := by linarith
    rw [this] at hAB; nlinarith [sq_nonneg B0]
  have hA : A0 = t * (A0 - B0) := by rw [ht]; field_simp
  have hm : (1 - μ) * A0 + μ * B0 = (A0 - B0) * (t - μ) := by
    have : (1 - μ) * A0 + μ * B0 = A0 - μ * (A0 - B0) := by ring
    rw [this]; linear_combination hA
  have hp1 : A0 * (A0 - B0) > 0 := by
    by_contra hc; push_neg at hc
    -- A0 and A0 - B0 have the same sign because B0 has the opposite sign of A0
    rcases lt_trichotomy A0 0 with h | h | h
    · have : B0 > 0 := by
        by_contra hb; push_neg at hb; nlinarith
      nlinarith
    · rw [h] at hAB; simp at hAB
    · have : B0 < 0 := by
        by_contra hb; push_neg at hb; nlinarith
      nlinarith
  have hp2 : B0 * (A0 - B0) < 0 := by
    nlinarith [sq_nonneg B0]
  refine ⟨?_, ?_, hp1, hp2, hm⟩ <;> rw [hm] <;> ring

variable {α β : ℚ}

/-- the left half of a bisected edge -/
theorem xing_sub_L (e : Edge) (a b : Pt) (μ : ℚ) (h0 : 0 < μ) (h1 : μ < 1) (x : Xing)
    (hx : xing α β e (a, b) = some x) :
    (x.t < μ → ∃ y : Xing, xing α β e (a, lerp3 a b μ) = some y ∧ y.s = x.s ∧ y.t = x.t / μ ∧
      y.eOver = x.eOver ∧ y.pos = x.pos) ∧
    (μ ≤ x.t → xing α β e (a, lerp3 a b μ) = none) := by
  have hl := (xing_isSome_iff α β e (a, b)).1 (by rw [hx]; rfl)
  obtain ⟨hxs, hxt, hr⟩ := xing_params α β e (a, b) x hx
  simp only [dP, dQ] at hl hxs hxt ⊢
  obtain ⟨hl1, hl2⟩ := hl
  set u := prj α β e.1 with hu
  set v := prj α β e.2 with hv
  set A0 := lf u v (prj α β a) with hA0
  set B0 := lf u v (prj α β b) with hB0
  set fu := lf (prj α β a) (prj α β b) u with hfu
  set fv := lf (prj α β a) (prj α β b) v with hfv
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := half_cond A0 B0 x.t μ hl2 hxt
  have hcL : lf u v (prj α β (lerp3 a b μ)) = (1 - μ) * A0 + μ * B0 := by
    rw [prj_lerp3, lf_dl]
  have hhu : lf (prj α β a) (prj α β (lerp3 a b μ)) u = μ * fu := lf_half_left α β a b μ u
  have hhv : lf (prj α β a) (prj α β (lerp3 a b μ)) v = μ * fv := lf_half_left α β a b μ v
  have hD : A0 - B0 ≠ 0 := by
    intro h; rw [h] at hxt; simp at hxt; rw [hxt] at hr; exact lt_irrefl _ hr.2.2.1
  have hfne : fu - fv ≠ 0 := by
    intro h
    have : fu = fv := by linarith
    rw [this] at hl1; nlinarith [sq_nonneg fv]
  constructor
  · intro ht
    have hsome : (xing α β e (a, lerp3 a b μ)).isSome := by
      rw [xing_isSome_iff]
      simp only [dP, dQ]
      refine ⟨?_, ?_⟩
      · rw [hhu, hhv]
        have : μ * fu * (μ * fv) = μ ^ 2 * (fu * fv) := by ring
        rw [this]; exact mul_neg_of_pos_of_neg (by positivity) hl1
      · rw [hcL, hc1]
        have : A0 * (A0 - B0) * (x.t - μ) < 0 := mul_neg_of_pos_of_neg hc3 (by linarith)
        exact this
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨hys, hyt, hyr⟩ := xing_params α β e (a, lerp3 a b μ) y hy
    simp only [dP, dQ] at hys hyt
    rw [hhu, hhv] at hys
    rw [hcL] at hyt
    have hys' : y.s = x.s := by
      rw [hys, hxs]; field_simp
    have hyt' : y.t = x.t / μ := by
      rw [hyt, hxt]
      have : A0 - ((1 - μ) * A0 + μ * B0) = μ * (A0 - B0) := by ring
      rw [this]; field_simp
      try rfl
    have hover : y.eOver = x.eOver := by
      have d1 := (xing_data α β e (a, b) x hx).1
      have d2 := (xing_data α β e (a, lerp3 a b μ) y hy).1
      rw [Bool.eq_iff_iff, d2, d1, hys', hyt']
      simp only [lerp3_apply]
      have : (a 2 + x.t / μ * (a 2 + μ * (b 2 - a 2) - a 2)) = a 2 + x.t * (b 2 - a 2) := by
        field_simp; ring
      rw [this]
    refine ⟨y, hy, hys', hyt', hover, ?_⟩
    have d1 := (xing_data α β e (a, b) x hx).2
    have d2 := (xing_data α β e (a, lerp3 a b μ) y hy).2
    have hdB : (pd α β e (a, b)).2.2.1 = fu - fv := by
      rw [den_eq]; simp only [dP, dQ]; rfl
    have hdL : (pd α β e (a, lerp3 a b μ)).2.2.1 = μ * (fu - fv) := by
      rw [den_eq]; simp only [dP, dQ]; rw [hhu, hhv]; ring
    rw [d2, d1, hover, hdB, hdL]
    have : (0 < μ * (fu - fv)) ↔ (0 < fu - fv) := mul_pos_iff_of_pos_left h0
    cases x.eOver <;> simp [this]
  · intro ht
    by_contra hne
    have hsome : (xing α β e (a, lerp3 a b μ)).isSome := by
      cases hh : xing α β e (a, lerp3 a b μ) with
      | none => exact absurd hh hne
      | some y => rfl
    have := (xing_isSome_iff α β e (a, lerp3 a b μ)).1 hsome
    simp only [dP, dQ] at this
    obtain ⟨-, hh⟩ := this
    rw [hcL, hc1] at hh
    have : A0 * (A0 - B0) * (x.t - μ) ≥ 0 := mul_nonneg hc3.le (by linarith)
    linarith

/-- the right half of a bisected edge -/
theorem xing_sub_R (e : Edge) (a b : Pt) (μ : ℚ) (h0 : 0 < μ) (h1 : μ < 1) (x : Xing)
    (hx : xing α β e (a, b) = some x) :
    (μ < x.t → ∃ y : Xing, xing α β e (lerp3 a b μ, b) = some y ∧ y.s = x.s ∧ y.t = (x.t - μ) / (1 - μ) ∧
      y.eOver = x.eOver ∧ y.pos = x.pos) ∧
    (x.t ≤ μ → xing α β e (lerp3 a b μ, b) = none) := by
  have hl := (xing_isSome_iff α β e (a, b)).1 (by rw [hx]; rfl)
  obtain ⟨hxs, hxt, hr⟩ := xing_params α β e (a, b) x hx
  simp only [dP, dQ] at hl hxs hxt ⊢
  obtain ⟨hl1, hl2⟩ := hl
  set u := prj α β e.1 with hu
  set v := prj α β e.2 with hv
  set A0 := lf u v (prj α β a) with hA0
  set B0 := lf u v (prj α β b) with hB0
  set fu := lf (prj α β a) (prj α β b) u with hfu
  set fv := lf (prj α β a) (prj α β b) v with hfv
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := half_cond A0 B0 x.t μ hl2 hxt
  have hcL : lf u v (prj α β (lerp3 a b μ)) = (1 - μ) * A0 + μ * B0 := by
    rw [prj_lerp3, lf_dl]
  have hhu : lf (prj α β (lerp3 a b μ)) (prj α β b) u = (1 - μ) * fu := lf_half_right α β a b μ u
  have hhv : lf (prj α β (lerp3 a b μ)) (prj α β b) v = (1 - μ) * fv := lf_half_right α β a b μ v
  have h1μ : 0 < 1 - μ := by linarith
  have hD : A0 - B0 ≠ 0 := by
    intro h; rw [h] at hxt; simp at hxt; rw [hxt] at hr; exact lt_irrefl _ hr.2.2.1
  have hfne : fu - fv ≠ 0 := by
    intro h
    have : fu = fv := by linarith
    rw [this] at hl1; nlinarith [sq_nonneg fv]
  constructor
  · intro ht
    have hsome : (xing α β e (lerp3 a b μ, b)).isSome := by
      rw [xing_isSome_iff]
      simp only [dP, dQ]
      refine ⟨?_, ?_⟩
      · rw [hhu, hhv]
        have : (1 - μ) * fu * ((1 - μ) * fv) = (1 - μ) ^ 2 * (fu * fv) := by ring
        rw [this]; exact mul_neg_of_pos_of_neg (by positivity) hl1
      · rw [hcL]
        have : ((1 - μ) * A0 + μ * B0) * B0 = B0 * (A0 - B0) * (x.t - μ) := by rw [hc5]; ring
        rw [this]
        exact mul_neg_of_neg_of_pos hc4 (by linarith)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨hys, hyt, hyr⟩ := xing_params α β e (lerp3 a b μ, b) y hy
    simp only [dP, dQ] at hys hyt
    rw [hhu, hhv] at hys
    rw [hcL] at hyt
    have hys' : y.s = x.s := by
      rw [hys, hxs]; field_simp
    have hyt' : y.t = (x.t - μ) / (1 - μ) := by
      rw [hyt]
      have hB : B0 = (x.t - 1) * (A0 - B0) := by
        have hA : A0 = x.t * (A0 - B0) := by rw [hxt]; field_simp
        linear_combination hA - (A0 - B0) + 0 * B0
      have h2 : ((1 - μ) * A0 + μ * B0) - B0 = (A0 - B0) * (1 - μ) := by ring
      rw [hc5, ← hc5, h2, hc5]
      field_simp
    have hover : y.eOver = x.eOver := by
      have d1 := (xing_data α β e (a, b) x hx).1
      have d2 := (xing_data α β e (lerp3 a b μ, b) y hy).1
      rw [Bool.eq_iff_iff, d2, d1, hys', hyt']
      simp only [lerp3_apply]
      have : ((a 2 + μ * (b 2 - a 2)) + (x.t - μ) / (1 - μ) * (b 2 - (a 2 + μ * (b 2 - a 2)))) =
          a 2 + x.t * (b 2 - a 2) := by
        have h1' : (1 - μ) ≠ 0 := h1μ.ne'
        field_simp; ring
      rw [this]
    refine ⟨y, hy, hys', hyt', hover, ?_⟩
    have d1 := (xing_data α β e (a, b) x hx).2
    have d2 := (xing_data α β e (lerp3 a b μ, b) y hy).2
    have hdB : (pd α β e (a, b)).2.2.1 = fu - fv := by
      rw [den_eq]; simp only [dP, dQ]; rfl
    have hdL : (pd α β e (lerp3 a b μ, b)).2.2.1 = (1 - μ) * (fu - fv) := by
      rw [den_eq]; simp only [dP, dQ]; rw [hhu, hhv]; ring
    rw [d2, d1, hover, hdB, hdL]
    have : (0 < (1 - μ) * (fu - fv)) ↔ (0 < fu - fv) := mul_pos_iff_of_pos_left h1μ
    cases x.eOver <;> simp [this]
  · intro ht
    by_contra hne
    have hsome : (xing α β e (lerp3 a b μ, b)).isSome := by
      cases hh : xing α β e (lerp3 a b μ, b) with
      | none => exact absurd hh hne
      | some y => rfl
    have := (xing_isSome_iff α β e (lerp3 a b μ, b)).1 hsome
    simp only [dP, dQ] at this
    obtain ⟨-, hh⟩ := this
    rw [hcL] at hh
    have : ((1 - μ) * A0 + μ * B0) * B0 = B0 * (A0 - B0) * (x.t - μ) := by rw [hc5]; ring
    rw [this] at hh
    have : B0 * (A0 - B0) * (x.t - μ) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos hc4.le (by linarith)
    linarith


/-- a crossing with a half is a crossing with the whole edge -/
theorem xing_half_some (e : Edge) (a b : Pt) (μ : ℚ) (h0 : 0 < μ) (h1 : μ < 1) :
    ((xing α β e (a, lerp3 a b μ)).isSome → (xing α β e (a, b)).isSome) ∧
    ((xing α β e (lerp3 a b μ, b)).isSome → (xing α β e (a, b)).isSome) := by
  have key : ∀ (A0 B0 fu fv : ℚ), (A0 * ((1 - μ) * A0 + μ * B0) < 0 ∨ ((1 - μ) * A0 + μ * B0) * B0 < 0) →
      A0 * B0 < 0 := by
    intro A0 B0 _ _ h
    by_contra hc; push_neg at hc
    rcases h with h | h
    · nlinarith [mul_nonneg (sub_pos.2 h1).le (sq_nonneg A0), mul_nonneg h0.le hc]
    · nlinarith [mul_nonneg h0.le (sq_nonneg B0), mul_nonneg (sub_pos.2 h1).le hc]
  constructor
  · intro h
    have h' := (xing_isSome_iff α β e (a, lerp3 a b μ)).1 h
    simp only [dP, dQ] at h'
    obtain ⟨h1', h2'⟩ := h'
    rw [xing_isSome_iff]
    simp only [dP, dQ]
    rw [lf_half_left, lf_half_left] at h1'
    have hc1 : lf (prj α β a) (prj α β b) (prj α β e.1) * lf (prj α β a) (prj α β b) (prj α β e.2) < 0 := by
      have : μ * lf (prj α β a) (prj α β b) (prj α β e.1) * (μ * lf (prj α β a) (prj α β b) (prj α β e.2)) =
          μ ^ 2 * (lf (prj α β a) (prj α β b) (prj α β e.1) * lf (prj α β a) (prj α β b) (prj α β e.2)) := by ring
      rw [this] at h1'
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg (sq_nonneg μ) hc]
    refine ⟨hc1, ?_⟩
    rw [prj_lerp3, lf_dl] at h2'
    exact key _ _ 0 0 (Or.inl (by simpa using h2'))
  · intro h
    have h' := (xing_isSome_iff α β e (lerp3 a b μ, b)).1 h
    simp only [dP, dQ] at h'
    obtain ⟨h1', h2'⟩ := h'
    rw [xing_isSome_iff]
    simp only [dP, dQ]
    rw [lf_half_right, lf_half_right] at h1'
    have hc1 : lf (prj α β a) (prj α β b) (prj α β e.1) * lf (prj α β a) (prj α β b) (prj α β e.2) < 0 := by
      have : (1 - μ) * lf (prj α β a) (prj α β b) (prj α β e.1) * ((1 - μ) * lf (prj α β a) (prj α β b) (prj α β e.2)) =
          (1 - μ) ^ 2 * (lf (prj α β a) (prj α β b) (prj α β e.1) * lf (prj α β a) (prj α β b) (prj α β e.2)) := by ring
      rw [this] at h1'
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg (sq_nonneg (1 - μ)) hc]
    refine ⟨hc1, ?_⟩
    rw [prj_lerp3, lf_dl] at h2'
    exact key _ _ 0 0 (Or.inr (by simpa using h2'))

end bisect
