/-
  Lean42.PairBridge -- one pair of edges: `Len52.examine` (integers) against `PolyGauss.xing` (rationals).
  Step M2c-iii of TOPHYP_PLAN.md.

  For a direction D = (Dx, Dy, Dz) with Dz > 0 put a = -Dx/Dz and b = -Dy/Dz.  Then `prj a b v` is the drawing
  `proj D v` of `Len52`, divided by Dz.  The parameters of the crossing (`prms`) are the fractions
  `cross2 qp s / cross2 r s` and `cross2 qp r / cross2 r s` that `examine` computes, and over and under are decided
  by the heights `D . v` in `examine` and by the `z` coordinates in `xing`; the two agree because two points with
  the same drawing differ by a multiple of D.
-/
import Lean42.DiagramSpec
import Lean42.PolyGauss

namespace Lean42
open Len52

/-- an integer point as a point of Q^3 -/
def ptOf (v : V3) : Pt := ![(v.x : ℚ), (v.y : ℚ), (v.z : ℚ)]

/-- the shear coefficient of the direction `D` -/
def dA (Dx Dz : ℤ) : ℚ := -(Dx : ℚ) / Dz

theorem prj_ptOf (D v : V3) (hz : 0 < D.z) :
    prj (dA D.x D.z) (dA D.y D.z) (ptOf v) =
      (((Len52.proj D v).a : ℚ) / D.z, ((Len52.proj D v).b : ℚ) / D.z) := by
  have hd : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  unfold prj dA Len52.proj ptOf
  ext <;> simp <;> field_simp <;> ring

theorem pd_den (D u1 u2 w1 w2 : V3) (hz : 0 < D.z) :
    (pd (dA D.x D.z) (dA D.y D.z) (ptOf u1, ptOf u2) (ptOf w1, ptOf w2)).2.2.1 =
      (cross2 (sub2 (Len52.proj D u2) (Len52.proj D u1)) (sub2 (Len52.proj D w2) (Len52.proj D w1)) : ℚ) / (D.z : ℚ) ^ 2 := by
  have hd : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [pd, prj_ptOf D _ hz, cross2, sub2]
  push_cast
  field_simp

theorem prms_eq (D u1 u2 w1 w2 : V3) (hz : 0 < D.z)
    (hC : cross2 (sub2 (Len52.proj D u2) (Len52.proj D u1)) (sub2 (Len52.proj D w2) (Len52.proj D w1)) ≠ 0) :
    prms (dA D.x D.z) (dA D.y D.z) (ptOf u1, ptOf u2) (ptOf w1, ptOf w2) =
      ((cross2 (sub2 (Len52.proj D w1) (Len52.proj D u1)) (sub2 (Len52.proj D w2) (Len52.proj D w1)) : ℚ) /
          (cross2 (sub2 (Len52.proj D u2) (Len52.proj D u1)) (sub2 (Len52.proj D w2) (Len52.proj D w1))),
        (cross2 (sub2 (Len52.proj D w1) (Len52.proj D u1)) (sub2 (Len52.proj D u2) (Len52.proj D u1)) : ℚ) /
          (cross2 (sub2 (Len52.proj D u2) (Len52.proj D u1)) (sub2 (Len52.proj D w2) (Len52.proj D w1)))) := by
  have hd : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have hC' : (cross2 (sub2 (Len52.proj D u2) (Len52.proj D u1)) (sub2 (Len52.proj D w2) (Len52.proj D w1)) : ℚ) ≠ 0 := by
    exact_mod_cast hC
  have hden := pd_den D u1 u2 w1 w2 hz
  have hden0 : (pd (dA D.x D.z) (dA D.y D.z) (ptOf u1, ptOf u2) (ptOf w1, ptOf w2)).2.2.1 ≠ 0 := by
    rw [hden]; exact div_ne_zero hC' (pow_ne_zero 2 hd)
  unfold prms
  simp only [pd, prj_ptOf D _ hz] at hden0 ⊢
  simp only [cross2, sub2] at hC' ⊢
  push_cast at hC' hden0 ⊢
  ext
  · simp only
    field_simp
  · simp only
    field_simp

/-- two points with the same drawing differ by a multiple of `D`: the difference of the heights has the
    sign of the difference of the `z` coordinates -/
theorem height_diff (D u1 u2 w1 w2 : V3) (hz : 0 < D.z) (s t : ℚ)
    (hl : lerp (Len52.proj D u1) (Len52.proj D u2) s = lerp (Len52.proj D w1) (Len52.proj D w2) t) :
    ((height D u1 : ℚ) + s * ((height D u2 : ℚ) - height D u1)) -
        ((height D w1 : ℚ) + t * ((height D w2 : ℚ) - height D w1)) =
      (((D.x : ℚ) ^ 2 + (D.y : ℚ) ^ 2 + (D.z : ℚ) ^ 2) / D.z) *
        (((u1.z : ℚ) + s * ((u2.z : ℚ) - u1.z)) - ((w1.z : ℚ) + t * ((w2.z : ℚ) - w1.z))) := by
  have hd : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [lerp, Prod.mk.injEq, Len52.proj] at hl
  obtain ⟨h1, h2⟩ := hl
  push_cast at h1 h2
  simp only [height]
  push_cast
  field_simp
  linear_combination (D.x : ℚ) * h1 + (D.y : ℚ) * h2

theorem xing_unfold (a b : ℚ) (e e' : Edge) :
    xing a b e e' =
      if (pd a b e e').2.2.1 = 0 then none else
      if 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1 ∧ 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 then
        (if e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2) < e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2)
          then some ⟨(prms a b e e').1, (prms a b e e').2, true, decide (0 < (pd a b e e').2.2.1)⟩
          else some ⟨(prms a b e e').1, (prms a b e e').2, false, !decide (0 < (pd a b e e').2.2.1)⟩)
      else none := rfl

/-- the ratios `tn/den`, `un/den` of `examine` are the parameters `A/C`, `B/C` -/
theorem ratio_eq (A C : ℤ) (hC : C ≠ 0) (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    ((A * sg : ℤ) : ℚ) / ((C * sg : ℤ) : ℚ) = (A : ℚ) / C := by
  have hC' : (C : ℚ) ≠ 0 := by exact_mod_cast hC
  rcases hsg with rfl | rfl <;> push_cast <;> field_simp

theorem outside_of_sg (A B C sg : ℤ) (hC : C ≠ 0) (hsg : sg = 1 ∨ sg = -1) (hpos : 0 < C * sg)
    (hout : A * sg < 0 ∨ A * sg > C * sg ∨ B * sg < 0 ∨ B * sg > C * sg) :
    ¬ (0 < (A : ℚ) / C ∧ (A : ℚ) / C < 1 ∧ 0 < (B : ℚ) / C ∧ (B : ℚ) / C < 1) := by
  rintro ⟨h1, h2, h3, h4⟩
  rw [← ratio_eq A C hC sg hsg] at h1 h2
  rw [← ratio_eq B C hC sg hsg] at h3 h4
  have hp : (0 : ℚ) < ((C * sg : ℤ) : ℚ) := by exact_mod_cast hpos
  rw [div_pos_iff_of_pos_right hp] at h1 h3
  rw [div_lt_one hp] at h2 h4
  have e1 : 0 < A * sg := by exact_mod_cast h1
  have e2 : A * sg < C * sg := by exact_mod_cast h2
  have e3 : 0 < B * sg := by exact_mod_cast h3
  have e4 : B * sg < C * sg := by exact_mod_cast h4
  omega

theorem xing_none_of_examine (D u1 u2 w1 w2 : V3) (hz : 0 < D.z) (i j : ℕ)
    (h : examine i j (Len52.proj D u1) (Len52.proj D u2) (Len52.proj D w1) (Len52.proj D w2)
      (height D u1) (height D u2) (height D w1) (height D w2) = PairRes.none) :
    xing (dA D.x D.z) (dA D.y D.z) (ptOf u1, ptOf u2) (ptOf w1, ptOf w2) = none := by
  have hden := pd_den D u1 u2 w1 w2 hz
  have hd : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [xing_unfold]
  unfold examine at h
  simp only at h
  split_ifs at h with h0 hs
  · -- parallel drawings
    rw [if_pos]
    rw [hden, h0]; simp
  · rw [if_pos]
    rw [hden, h0]; simp
  · -- not parallel, the parameters are outside the closed unit interval
    have hC0 : cross2 (sub2 (Len52.proj D u2) (Len52.proj D u1)) (sub2 (Len52.proj D w2) (Len52.proj D w1)) ≠ 0 := h0
    have hpr := prms_eq D u1 u2 w1 w2 hz hC0
    rw [if_neg (by rw [hden]; exact div_ne_zero (by exact_mod_cast hC0) (pow_ne_zero 2 hd)), hpr]
    simp only
    rw [if_neg]
    exact outside_of_sg _ _ _ 1 hC0 (Or.inl rfl) (by omega) (by assumption)
  · have hC0 : cross2 (sub2 (Len52.proj D u2) (Len52.proj D u1)) (sub2 (Len52.proj D w2) (Len52.proj D w1)) ≠ 0 := h0
    have hpr := prms_eq D u1 u2 w1 w2 hz hC0
    rw [if_neg (by rw [hden]; exact div_ne_zero (by exact_mod_cast hC0) (pow_ne_zero 2 hd)), hpr]
    simp only
    rw [if_neg]
    exact outside_of_sg _ _ _ (-1) hC0 (Or.inr rfl) (by omega) (by assumption)

/-- the heights at the parameters `tn/den`, `un/den`, scaled by `den` -/
theorem height_terms (D u1 u2 : V3) (tn den : ℤ) (hden : 0 < den) :
    (((height D u1 * den + tn * (height D u2 - height D u1) : ℤ) : ℚ)) / den =
      (height D u1 : ℚ) + ((tn : ℚ) / den) * ((height D u2 : ℚ) - height D u1) := by
  have hd : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  push_cast
  field_simp

theorem xing_some_of_examine (D u1 u2 w1 w2 : V3) (hz : 0 < D.z) (i j : ℕ) {c : Crossing}
    (h : examine i j (Len52.proj D u1) (Len52.proj D u2) (Len52.proj D w1) (Len52.proj D w2)
      (height D u1) (height D u2) (height D w1) (height D w2) = PairRes.crossing c) :
    ∃ (x : Xing) (tn un den : ℤ), xing (dA D.x D.z) (dA D.y D.z) (ptOf u1, ptOf u2) (ptOf w1, ptOf w2) = some x ∧
      0 < den ∧ x.s = (tn : ℚ) / den ∧ x.t = (un : ℚ) / den ∧
      ((c.under = ⟨i, tn, den⟩ ∧ c.over = ⟨j, un, den⟩ ∧ x.eOver = false) ∨
        (c.under = ⟨j, un, den⟩ ∧ c.over = ⟨i, tn, den⟩ ∧ x.eOver = true)) ∧
      (ptOf u1) 2 + x.s * ((ptOf u2) 2 - (ptOf u1) 2) ≠ (ptOf w1) 2 + x.t * ((ptOf w2) 2 - (ptOf w1) 2) := by
  obtain ⟨tn, un, den, hden, h0tn, htn, h0un, hun, hA, hB, _, _, _, hcases, hC⟩ := examine_crossing h
  have hd : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have hpr := prms_eq D u1 u2 w1 w2 hz hC
  have hdenq : (0 : ℚ) < den := by exact_mod_cast hden
  have hs0 : (0 : ℚ) < (tn : ℚ) / den := div_pos (by exact_mod_cast h0tn) hdenq
  have hs1 : (tn : ℚ) / den < 1 := by rw [div_lt_one hdenq]; exact_mod_cast htn
  have ht0 : (0 : ℚ) < (un : ℚ) / den := div_pos (by exact_mod_cast h0un) hdenq
  have ht1 : (un : ℚ) / den < 1 := by rw [div_lt_one hdenq]; exact_mod_cast hun
  have hl := lerp_identity (Len52.proj D u1) (Len52.proj D u2) (Len52.proj D w1) (Len52.proj D w2) hC
  rw [← hA, ← hB] at hl
  have hh := height_diff D u1 u2 w1 w2 hz _ _ hl
  have hκ : (0 : ℚ) < (((D.x : ℚ) ^ 2 + (D.y : ℚ) ^ 2 + (D.z : ℚ) ^ 2) / D.z) := by
    have : (0 : ℚ) < D.z := by exact_mod_cast hz
    positivity
  have hnz : (pd (dA D.x D.z) (dA D.y D.z) (ptOf u1, ptOf u2) (ptOf w1, ptOf w2)).2.2.1 ≠ 0 := by
    rw [pd_den D u1 u2 w1 w2 hz]; exact div_ne_zero (by exact_mod_cast hC) (pow_ne_zero 2 hd)
  have hpr' : prms (dA D.x D.z) (dA D.y D.z) (ptOf u1, ptOf u2) (ptOf w1, ptOf w2) =
      ((tn : ℚ) / den, (un : ℚ) / den) := by rw [hpr, ← hA, ← hB]
  rw [xing_unfold, if_neg hnz, hpr']
  simp only
  rw [if_pos ⟨hs0, hs1, ht0, ht1⟩]
  have hz1 : ((ptOf u1) 2 : ℚ) = u1.z := by simp [ptOf]
  have hz2 : ((ptOf u2) 2 : ℚ) = u2.z := by simp [ptOf]
  have hz3 : ((ptOf w1) 2 : ℚ) = w1.z := by simp [ptOf]
  have hz4 : ((ptOf w2) 2 : ℚ) = w2.z := by simp [ptOf]
  simp only [hz1, hz2, hz3, hz4]
  rcases hcases with ⟨hu, ho, hlt⟩ | ⟨hu, ho, hlt⟩
  · -- the drawing of edge i is under: the height on i is smaller
    have h1 : (((height D u1 * den + tn * (height D u2 - height D u1) : ℤ) : ℚ)) / den <
        (((height D w1 * den + un * (height D w2 - height D w1) : ℤ) : ℚ)) / den :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) hdenq
    rw [height_terms D u1 u2 tn den hden, height_terms D w1 w2 un den hden] at h1
    have h2 : ¬ ((w1.z : ℚ) + (un : ℚ) / den * ((w2.z : ℚ) - w1.z) <
        (u1.z : ℚ) + (tn : ℚ) / den * ((u2.z : ℚ) - u1.z)) := by
      intro hc
      nlinarith
    rw [if_neg h2]
    refine ⟨_, tn, un, den, rfl, hden, rfl, rfl, Or.inl ⟨hu, ho, rfl⟩, ?_⟩
    simp only [hz1, hz2, hz3, hz4]
    intro heq
    nlinarith
  · have h1 : (((height D w1 * den + un * (height D w2 - height D w1) : ℤ) : ℚ)) / den <
        (((height D u1 * den + tn * (height D u2 - height D u1) : ℤ) : ℚ)) / den :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) hdenq
    rw [height_terms D u1 u2 tn den hden, height_terms D w1 w2 un den hden] at h1
    have h2 : ((w1.z : ℚ) + (un : ℚ) / den * ((w2.z : ℚ) - w1.z) <
        (u1.z : ℚ) + (tn : ℚ) / den * ((u2.z : ℚ) - u1.z)) := by
      by_contra hc
      nlinarith
    rw [if_pos h2]
    refine ⟨_, tn, un, den, rfl, hden, rfl, rfl, Or.inr ⟨hu, ho, rfl⟩, ?_⟩
    simp only [hz1, hz2, hz3, hz4]
    intro heq
    nlinarith

theorem pd_den_swap (a b : ℚ) (e e' : Edge) :
    (pd a b e' e).2.2.1 = -(pd a b e e').2.2.1 := by
  simp only [pd]; ring

theorem prms_swap (a b : ℚ) (e e' : Edge) (h : (pd a b e e').2.2.1 ≠ 0) :
    prms a b e' e = ((prms a b e e').2, (prms a b e e').1) := by
  have h'' : (pd a b e' e).2.2.1 ≠ 0 := by rw [pd_den_swap]; exact neg_ne_zero.2 h
  have hA := h
  have hB := h''
  simp only [pd] at hA hB
  unfold prms
  simp only [pd]
  ext
  · simp only
    rw [div_eq_div_iff hB hA]
    ring
  · simp only
    rw [div_eq_div_iff hB hA]
    ring

/-- **The crossing seen from the other edge.** -/
theorem xing_swap (a b : ℚ) (e e' : Edge) (x : Xing) (h : xing a b e e' = some x)
    (hz : e.1 2 + x.s * (e.2 2 - e.1 2) ≠ e'.1 2 + x.t * (e'.2 2 - e'.1 2)) :
    ∃ y : Xing, xing a b e' e = some y ∧ y.s = x.t ∧ y.t = x.s ∧ y.eOver = !x.eOver := by
  rw [xing_unfold] at h
  have hden : (pd a b e e').2.2.1 ≠ 0 := by
    intro h0; rw [if_pos h0] at h; simp at h
  rw [if_neg hden] at h
  have hc : 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1 ∧ 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 := by
    by_contra hn; rw [if_neg hn] at h; simp at h
  rw [if_pos hc] at h
  rw [xing_unfold, if_neg (by rw [pd_den_swap]; exact neg_ne_zero.2 hden), prms_swap a b e e' hden]
  simp only
  rw [if_pos ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩]
  by_cases hlt : e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2) < e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2)
  · rw [if_pos hlt] at h
    have hx := Option.some.inj h
    subst hx
    have hn : ¬ (e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2) <
        e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2)) := not_lt.2 hlt.le
    rw [if_neg hn]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rw [if_neg hlt] at h
    have hx := Option.some.inj h
    subst hx
    have hn : e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2) <
        e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2) := by
      rcases lt_trichotomy (e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2))
          (e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2)) with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hz
      · exact absurd h1 hlt
    rw [if_pos hn]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

end Lean42
