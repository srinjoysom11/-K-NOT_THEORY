/-
  Lean42.Meet -- a meeting point of two drawn segments that are not parallel, interior to both, is the crossing found
  by `xing`, with the same parameters.
-/
import Lean42.GenDef

set_option autoImplicit false

namespace Lean42

theorem aff_opp (p q r : ℚ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : (1 - r) * p + r * q = 0) (hne : p - q ≠ 0) :
    p * q < 0 := by
  rcases lt_trichotomy p 0 with hp | hp | hp
  · have : 0 < q := by nlinarith
    exact mul_neg_of_neg_of_pos hp this
  · subst hp; simp at h0; rcases h0 with h | h <;> [linarith; (subst h; simp at hne)]
  · have : q < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg hp this

/-- **Meeting points are crossings.** -/
theorem xing_of_meet (α β : ℚ) (e e' : Edge) (hden : (pd α β e e').2.2.1 ≠ 0) (r t : ℚ)
    (hr : 0 < r ∧ r < 1) (ht : 0 < t ∧ t < 1) (hm : dpt α β e r = dpt α β e' t) :
    ∃ x : Xing, xing α β e e' = some x ∧ x.s = r ∧ x.t = t := by
  have hm' : dl (dP α β e) (dQ α β e) r = dl (dP α β e') (dQ α β e') t := hm
  have hl1 : lf (dP α β e') (dQ α β e') (dP α β e) * lf (dP α β e') (dQ α β e') (dQ α β e) < 0 := by
    apply aff_opp _ _ r hr.1 hr.2
    · rw [← lf_dl, hm', lf_dl]; simp only [lf]; ring
    · rw [← den_eq]; exact hden
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (xing_of_point α β e e' hl1 r t hr ht hm')
  have hpt := xing_point α β e e' x hx
  refine ⟨x, hx, ?_⟩
  have hd : (pd α β e e').2.2.1 = (dQ α β e).1 * 0 + ((dQ α β e).1 - (dP α β e).1) * ((dQ α β e').2 - (dP α β e').2) -
      ((dQ α β e).2 - (dP α β e).2) * ((dQ α β e').1 - (dP α β e').1) := by
    simp only [pd, dP, dQ]; ring
  simp only [dl, Prod.ext_iff] at hm' hpt
  obtain ⟨h1, h2⟩ := hm'
  obtain ⟨g1, g2⟩ := hpt
  set p := dP α β e; set q := dQ α β e; set p' := dP α β e'; set q' := dQ α β e'
  have k1 : (x.s - r) * (q.1 - p.1) = (x.t - t) * (q'.1 - p'.1) := by linarith
  have k2 : (x.s - r) * (q.2 - p.2) = (x.t - t) * (q'.2 - p'.2) := by linarith
  have hD : (q.1 - p.1) * (q'.2 - p'.2) - (q.2 - p.2) * (q'.1 - p'.1) ≠ 0 := by
    intro h0; apply hden; rw [hd]; linarith
  have es : (x.s - r) * ((q.1 - p.1) * (q'.2 - p'.2) - (q.2 - p.2) * (q'.1 - p'.1)) = 0 := by
    linear_combination (q'.2 - p'.2) * k1 - (q'.1 - p'.1) * k2
  have et : (x.t - t) * ((q.1 - p.1) * (q'.2 - p'.2) - (q.2 - p.2) * (q'.1 - p'.1)) = 0 := by
    linear_combination (q.2 - p.2) * k1 - (q.1 - p.1) * k2
  exact ⟨by linarith [(mul_eq_zero.1 es).resolve_right hD], by linarith [(mul_eq_zero.1 et).resolve_right hD]⟩

end Lean42
