/-
  Lean42.Xing -- the crossing of two drawn edges, in terms of line functions (DELTA_TO_R.md, 2.3, lemma XL).

  For a drawn edge with end points `p, q ∈ Q²` and a point `x`, `lf p q x = det(q - p, x - p)` is the line function:
  positive on one side of the line `pq`, negative on the other.  The edges `e = (P, Q)` and `e' = (P', Q')` have a
  proper crossing iff the line function of `e'` has strictly opposite signs at `P` and `Q`, and the line function of
  `e` has strictly opposite signs at `P'` and `Q'` (`xing_isSome_iff`).  The parameter of the crossing on `e` is
  `lf P' Q' P / (lf P' Q' P - lf P' Q' Q)`, and the determinant of the two directions is the difference of these two
  line function values (`den_eq`).
-/
import Lean42.PolyGauss

namespace Lean42

/-- the line function of the drawn segment `pq` at `x` -/
def lf (p q x : ℚ × ℚ) : ℚ := (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1)

section xing
variable (a b : ℚ) (e e' : Edge)

/-- drawn end points -/
def dP : ℚ × ℚ := prj a b e.1
def dQ : ℚ × ℚ := prj a b e.2

theorem den_eq : (pd a b e e').2.2.1 = lf (dP a b e') (dQ a b e') (dP a b e) - lf (dP a b e') (dQ a b e') (dQ a b e) := by
  simp only [pd, lf, dP, dQ]; ring

theorem prms_fst_eq : (prms a b e e').1 = lf (dP a b e') (dQ a b e') (dP a b e) / (pd a b e e').2.2.1 := by
  simp only [prms, pd, lf, dP, dQ]
  congr 1; ring

theorem prms_snd_eq : (prms a b e e').2 = -lf (dP a b e) (dQ a b e) (dP a b e') / (pd a b e e').2.2.1 := by
  simp only [prms, pd, lf, dP, dQ]
  congr 1; ring

theorem lf_q_eq : lf (dP a b e) (dQ a b e) (dQ a b e') = lf (dP a b e) (dQ a b e) (dP a b e') + (pd a b e e').2.2.1 := by
  simp only [pd, lf, dP, dQ]; ring

end xing

/-- for `den ≠ 0`: the parameter `A / den` is strictly between 0 and 1 iff `A` and `A - den` have opposite signs -/
theorem unit_iff {A den : ℚ} (hd : den ≠ 0) : (0 < A / den ∧ A / den < 1) ↔ A * (A - den) < 0 := by
  have key : A * (A - den) = den ^ 2 * ((A / den) * (A / den - 1)) := by field_simp
  have hpos : 0 < den ^ 2 := by positivity
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    exact mul_neg_of_pos_of_neg hpos (by nlinarith)
  · intro h
    have hq : (A / den) * (A / den - 1) < 0 := by
      by_contra hc
      push_neg at hc
      have := mul_nonneg hpos.le hc
      linarith
    constructor <;> nlinarith

theorem xing_unfold' (a b : ℚ) (e e' : Edge) :
    xing a b e e' =
      if (pd a b e e').2.2.1 = 0 then none else
      if 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1 ∧ 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 then
        (if e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2) < e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2)
          then some ⟨(prms a b e e').1, (prms a b e e').2, true, decide (0 < (pd a b e e').2.2.1)⟩
          else some ⟨(prms a b e e').1, (prms a b e e').2, false, !decide (0 < (pd a b e e').2.2.1)⟩)
      else none := rfl

/-- **XL.**  The drawings of `e` and `e'` cross properly iff each edge separates the end points of the other. -/
theorem xing_isSome_iff (a b : ℚ) (e e' : Edge) :
    (xing a b e e').isSome ↔
      lf (dP a b e') (dQ a b e') (dP a b e) * lf (dP a b e') (dQ a b e') (dQ a b e) < 0 ∧
      lf (dP a b e) (dQ a b e) (dP a b e') * lf (dP a b e) (dQ a b e) (dQ a b e') < 0 := by
  have hs := prms_fst_eq a b e e'
  have ht := prms_snd_eq a b e e'
  have hden := den_eq a b e e'
  have hq := lf_q_eq a b e e'
  generalize lf (dP a b e') (dQ a b e') (dP a b e) = u at *
  generalize lf (dP a b e') (dQ a b e') (dQ a b e) = v at *
  generalize lf (dP a b e) (dQ a b e) (dP a b e') = u' at *
  generalize lf (dP a b e) (dQ a b e) (dQ a b e') = v' at *
  rw [xing_unfold']
  generalize (prms a b e e').1 = s at *
  generalize (prms a b e e').2 = t at *
  generalize (pd a b e e').2.2.1 = den at *
  by_cases hd : den = 0
  · subst hd
    simp only [if_true, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro h
    have : u = v := by linarith
    subst this
    nlinarith [sq_nonneg u]
  · have hvu : v = u - den := by linarith
    have hv'u : v' = u' + den := by linarith
    have c1 : (0 < s ∧ s < 1) ↔ u * v < 0 := by
      rw [hs, hvu]; exact unit_iff hd
    have c2 : (0 < t ∧ t < 1) ↔ u' * v' < 0 := by
      rw [ht]
      have := unit_iff (A := -u') hd
      rw [this, hv'u]
      constructor <;> intro h <;> nlinarith
    rw [if_neg hd]
    by_cases hc : 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1
    · rw [if_pos hc]
      have : u * v < 0 ∧ u' * v' < 0 := ⟨c1.1 ⟨hc.1, hc.2.1⟩, c2.1 ⟨hc.2.2.1, hc.2.2.2⟩⟩
      split_ifs <;> simp [this]
    · rw [if_neg hc]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro h1 h2
      exact hc ⟨(c1.2 h1).1, (c1.2 h1).2, (c2.2 h2).1, (c2.2 h2).2⟩

/-- the parameters of a proper crossing in terms of line functions -/
theorem xing_params (a b : ℚ) (e e' : Edge) (x : Xing) (h : xing a b e e' = some x) :
    x.s = lf (dP a b e') (dQ a b e') (dP a b e) / (lf (dP a b e') (dQ a b e') (dP a b e) - lf (dP a b e') (dQ a b e') (dQ a b e)) ∧
    x.t = lf (dP a b e) (dQ a b e) (dP a b e') / (lf (dP a b e) (dQ a b e) (dP a b e') - lf (dP a b e) (dQ a b e) (dQ a b e')) ∧
    (0 < x.s ∧ x.s < 1 ∧ 0 < x.t ∧ x.t < 1) := by
  have hs := prms_fst_eq a b e e'
  have ht := prms_snd_eq a b e e'
  have hden := den_eq a b e e'
  have hq := lf_q_eq a b e e'
  rw [xing_unfold'] at h
  have hd : (pd a b e e').2.2.1 ≠ 0 := by
    intro h0; rw [if_pos h0] at h; simp at h
  rw [if_neg hd] at h
  have hc : 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1 ∧ 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 := by
    by_contra hn; rw [if_neg hn] at h; simp at h
  rw [if_pos hc] at h
  have hx : x.s = (prms a b e e').1 ∧ x.t = (prms a b e e').2 := by
    split_ifs at h <;> (have := Option.some.inj h; subst this; exact ⟨rfl, rfl⟩)
  rw [hx.1, hx.2]
  refine ⟨?_, ?_, hc⟩
  · rw [hs, hden]
  · rw [ht]
    have : lf (dP a b e) (dQ a b e) (dP a b e') - lf (dP a b e) (dQ a b e) (dQ a b e') = -(pd a b e e').2.2.1 := by
      linarith
    rw [this, div_neg, neg_div]

/-- the heights and the sign of a proper crossing -/
theorem xing_data (a b : ℚ) (e e' : Edge) (x : Xing) (h : xing a b e e' = some x) :
    (x.eOver = true ↔ e'.1 2 + x.t * (e'.2 2 - e'.1 2) < e.1 2 + x.s * (e.2 2 - e.1 2)) ∧
    x.pos = (if x.eOver then decide (0 < (pd a b e e').2.2.1) else !decide (0 < (pd a b e e').2.2.1)) := by
  rw [xing_unfold'] at h
  have hd : (pd a b e e').2.2.1 ≠ 0 := by
    intro h0; rw [if_pos h0] at h; simp at h
  rw [if_neg hd] at h
  have hc : 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1 ∧ 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 := by
    by_contra hn; rw [if_neg hn] at h; simp at h
  rw [if_pos hc] at h
  by_cases hlt : e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2) < e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2)
  · rw [if_pos hlt] at h
    have := Option.some.inj h
    subst this
    simp [hlt]
  · rw [if_neg hlt] at h
    have := Option.some.inj h
    subst this
    simp [hlt]

end Lean42
