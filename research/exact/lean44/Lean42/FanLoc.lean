/-
  Lean42.FanLoc -- where a chart point lies relative to a fan triangle `(z, b*, z')` with two finite slopes.

  In the chart, the fan triangle with rays of slopes `θ > θ'` is cut out of `T` by `fL ≥ 0`, `fB ≥ 0`, `fR ≥ 0`
  (Lean42.FanGeo).  `fan_loc`: a chart point is strictly outside, strictly inside, inside `T` on one of the two
  rays, on the boundary of `T` (sides `ac`, `cb`) with slope between the rays, or the pivot `(s, 0)`.
  `onBd_slope_inj`: a boundary point is determined by its slope.  Together they say that a point of `E` that is
  neither strictly inside nor strictly outside must be critical on one of the rays, at the end `z` or `z'` of a ray,
  on the side `L` between them, or at `b*`.
-/
import Lean42.FanRay

set_option autoImplicit false

namespace Lean42

/-- the location of a chart point relative to the fan triangle with slopes `θ > θ'` -/
theorem fan_loc {s : ℚ} {onAC : Bool} {θ θ' : ℚ} (hsh : FanShape s onAC (some θ) (some θ')) (Y : ℚ × ℚ) :
    (fL onAC Y < 0 ∨ fB s (some θ) Y < 0 ∨ fR s (some θ') Y < 0) ∨
    (0 < fL onAC Y ∧ 0 < fB s (some θ) Y ∧ 0 < fR s (some θ') Y) ∨
    (OpenT Y ∧ (tau s Y = θ ∨ tau s Y = θ')) ∨
    (OnBd Y ∧ θ' ≤ tau s Y ∧ tau s Y ≤ θ) ∨
    Y = (s, 0) := by
  by_cases hout : fL onAC Y < 0 ∨ fB s (some θ) Y < 0 ∨ fR s (some θ') Y < 0
  · exact Or.inl hout
  right
  have hcl : ClosedT Y := by
    by_contra h; exact hout (outside_of_not_closed s onAC (some θ) (some θ') hsh Y h)
  push_neg at hout
  obtain ⟨cL, cB, cR⟩ := hout
  have hss : 0 < s ∧ s < 1 := by
    cases onAC <;> simp only [FanShape] at hsh <;> exact ⟨hsh.1, hsh.2.1⟩
  obtain ⟨y1, y2⟩ := Y
  obtain ⟨c1, c2, c3⟩ := hcl
  simp only at c1 c2 c3
  simp only [fB, fR, gs] at cB cR
  rcases eq_or_lt_of_le c2 with h2 | h2
  · -- on `ab`: only the pivot
    subst h2
    right; right; right
    ext <;> simp <;> linarith
  by_cases hin : 0 < fL onAC (y1, y2) ∧ 0 < fB s (some θ) (y1, y2) ∧ 0 < fR s (some θ') (y1, y2)
  · exact Or.inl hin
  right
  have hB : tau s (y1, y2) ≤ θ := by
    rw [tau, div_le_iff₀ h2]; simp only; linarith
  have hR : θ' ≤ tau s (y1, y2) := by
    rw [tau, le_div_iff₀ h2]; simp only; linarith
  by_cases hop : OpenT (y1, y2)
  · left
    refine ⟨hop, ?_⟩
    by_contra hne
    push_neg at hne
    apply hin
    have hb := lt_of_le_of_ne hB hne.1
    have hr := lt_of_le_of_ne hR (Ne.symm hne.2)
    exact (inside_iff_btw s onAC (some θ) (some θ') (y1, y2) hop).2
      ⟨fun t ht => by simp at ht; subst ht; exact hb, fun t ht => by simp at ht; subst ht; exact hr⟩
  · right; left
    refine ⟨⟨h2, ⟨c1, c2, c3⟩, ?_⟩, hR, hB⟩
    simp only [OpenT, not_and_or, not_lt] at hop
    rcases hop with h | h | h
    · left; linarith
    · linarith
    · right; linarith

theorem corner_aux {s y2 z2 : ℚ} (hs0 : 0 < s) (hs1 : s < 1) (hy : 0 < y2) (hz : 0 < z2) (hy1 : 0 + y2 ≤ 1)
    (hz1 : z2 ≤ 1) (h : s * z2 = (s - 1 + z2) * y2) : y2 = 1 ∧ z2 = 1 := by
  have hys : s < y2 := by nlinarith
  have key : z2 * (y2 - s) = y2 * (1 - s) := by linarith
  have h2 : y2 * (1 - s) ≤ y2 - s := by nlinarith
  have hy2 : y2 = 1 := by nlinarith
  subst hy2
  refine ⟨rfl, ?_⟩
  have : (z2 - 1) * (1 - s) = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · linarith

/-- a boundary point is determined by its slope -/
theorem onBd_slope_inj {s : ℚ} (hs0 : 0 < s) (hs1 : s < 1) {Y Z : ℚ × ℚ} (hY : OnBd Y) (hZ : OnBd Z)
    (h : tau s Y = tau s Z) : Y = Z := by
  obtain ⟨y1, y2⟩ := Y
  obtain ⟨z1, z2⟩ := Z
  obtain ⟨hy, ⟨a1, a2, a3⟩, hy'⟩ := hY
  obtain ⟨hz, ⟨b1, b2, b3⟩, hz'⟩ := hZ
  simp only [tau] at h a1 a2 a3 b1 b2 b3 hy hz hy' hz' ⊢
  rw [div_eq_div_iff hy.ne' hz.ne'] at h
  rcases hy' with hy' | hy' <;> rcases hz' with hz' | hz'
  · subst hy' hz'
    have : s * (z2 - y2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · ext <;> simp <;> linarith
  · subst hy'
    have hz1 : z1 = 1 - z2 := by linarith
    subst hz1
    have : y2 = 1 ∧ z2 = 1 := corner_aux hs0 hs1 hy hz a3 (by linarith) (by linarith)
    obtain ⟨e1, e2⟩ := this
    ext <;> simp <;> linarith
  · subst hz'
    have hy1 : y1 = 1 - y2 := by linarith
    subst hy1
    have : z2 = 1 ∧ y2 = 1 := corner_aux hs0 hs1 hz hy b3 (by linarith) (by linarith)
    obtain ⟨e2, e1⟩ := this
    ext <;> simp <;> linarith
  · have hy1 : y1 = 1 - y2 := by linarith
    have hz1 : z1 = 1 - z2 := by linarith
    subst hy1 hz1
    have : (1 - s) * (z2 - y2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · ext <;> simp <;> linarith

end Lean42
