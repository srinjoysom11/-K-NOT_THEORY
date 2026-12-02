/-
  Lean42.FanGeo -- the four shapes of fan triangles in one form (ideation/FAN_PLAN.md).

  A fan triangle `(z, b*, z')` is described by the slopes of its two rays: `θ` for the ray `b* z` (or `none` when
  `z = a`) and `θ'` for the ray `b* z'` (or `none` when `z' = b`), and by the side of `T` that carries its side
  `L = (z, z')` (`ac` or `cb`).  Its three barycentric coordinates are positive multiples of
  * `fL`: `Y.1` (side `ac`) or `1 - Y.1 - Y.2` (side `cb`): the distance from the line of `L`,
  * `fB θ`: `-gs θ Y` (strictly beyond the ray of slope `θ`), or `Y.2` when `z = a`,
  * `fR θ'`: `gs θ' Y` (strictly before the ray of slope `θ'`), or `Y.2` when `z' = b`,
  evaluated at the chart `Y` of the point.  So the open fan triangle is cut out by `fL, fB, fR > 0`.
-/
import Lean42.FanTri
import Lean42.Local

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Lean42

/-- the coordinate of the side `L`: `ac` (`true`) or `cb` (`false`) -/
def fL (onAC : Bool) (Y : ℚ × ℚ) : ℚ := if onAC then Y.1 else 1 - Y.1 - Y.2

/-- the coordinate of the side `B` (ray of slope `θ`, or the side `ab` when `θ = none`) -/
def fB (s : ℚ) : Option ℚ → ℚ × ℚ → ℚ
  | none, Y => Y.2
  | some θ, Y => -gs s θ Y

/-- the coordinate of the side `R` (ray of slope `θ'`, or the side `ab` when `θ' = none`) -/
def fR (s : ℚ) : Option ℚ → ℚ × ℚ → ℚ
  | none, Y => Y.2
  | some θ, Y => gs s θ Y

/-- the coordinates of the fan triangle `(z, b*, z')` are positive multiples of `fR, fL, fB` -/
def FanCd (α β : ℚ) (a b c z bs z' : Pt) (s : ℚ) (onAC : Bool) (θ θ' : Option ℚ) : Prop :=
  Odet α β z bs z' ≠ 0 ∧ ∃ pL pB pR : ℚ, 0 < pL ∧ 0 < pB ∧ 0 < pR ∧ ∀ Y : Pt,
    la α β z bs z' Y = pR * fR s θ' (ch α β a b c Y) ∧ lb α β z bs z' Y = pL * fL onAC (ch α β a b c Y) ∧
    lc α β z bs z' Y = pB * fB s θ (ch α β a b c Y)

section fangeo
variable {α β : ℚ} {a b c : Pt}

theorem fanCd_ac (hO : Odet α β a b c ≠ 0) (z bs z' : Pt) (s θ θ' : ℚ) (hs : 0 < s) (hθ' : s ≤ θ') (hθθ : θ' < θ)
    (hz : ch α β a b c z = (0, s / θ)) (hb : ch α β a b c bs = (s, 0)) (hz' : ch α β a b c z' = (0, s / θ')) :
    FanCd α β a b c z bs z' s true (some θ) (some θ') := by
  have h0 : 0 < θ' := lt_of_lt_of_le hs hθ'
  have h1 : 0 < θ := lt_trans h0 hθθ
  have hd : 0 < s * (θ - θ') := mul_pos hs (sub_pos.2 hθθ)
  obtain ⟨e1, e2, -⟩ := fanS_ac hO z bs z' s θ θ' hs hθ' hθθ hz hb hz' z
  refine ⟨by rw [e1]; exact mul_ne_zero hO (ne_of_gt e2), 1 / s, θ' / (s * (θ - θ')), θ / (s * (θ - θ')),
    by positivity, by positivity, by positivity, fun Y => ?_⟩
  obtain ⟨-, -, f2, f3, f4⟩ := fanS_ac hO z bs z' s θ θ' hs hθ' hθθ hz hb hz' Y
  refine ⟨?_, ?_, ?_⟩
  · rw [f4]; simp only [fR]; ring
  · rw [f2]; simp only [fL, if_true, Bool.false_eq_true, if_false]; ring
  · rw [f3]; simp only [fB]; ring

theorem fanCd_first (hO : Odet α β a b c ≠ 0) (bs z' : Pt) (s θ' : ℚ) (hs : 0 < s) (hθ' : s ≤ θ')
    (hb : ch α β a b c bs = (s, 0)) (hz' : ch α β a b c z' = (0, s / θ')) :
    FanCd α β a b c a bs z' s true none (some θ') := by
  have h0 : 0 < θ' := lt_of_lt_of_le hs hθ'
  obtain ⟨e1, e2, -⟩ := fanS_first hO bs z' s θ' hs hθ' hb hz' a
  refine ⟨by rw [e1]; exact mul_ne_zero hO (ne_of_gt e2), 1 / s, θ' / s, 1 / s,
    by positivity, by positivity, by positivity, fun Y => ?_⟩
  obtain ⟨-, -, f2, f3, f4⟩ := fanS_first hO bs z' s θ' hs hθ' hb hz' Y
  refine ⟨?_, ?_, ?_⟩
  · rw [f4]; simp only [fR]; ring
  · rw [f2]; simp only [fL, if_true, Bool.false_eq_true, if_false]; ring
  · rw [f3]; simp only [fB]; ring

theorem fanCd_cb (hO : Odet α β a b c ≠ 0) (z bs z' : Pt) (s θ θ' : ℚ) (hs1 : s < 1) (hθ : θ ≤ s) (hθθ : θ' < θ)
    (hz : ch α β a b c z = ((s - θ) / (1 - θ), 1 - (s - θ) / (1 - θ))) (hb : ch α β a b c bs = (s, 0))
    (hz' : ch α β a b c z' = ((s - θ') / (1 - θ'), 1 - (s - θ') / (1 - θ'))) :
    FanCd α β a b c z bs z' s false (some θ) (some θ') := by
  have h1 : 0 < 1 - θ := by linarith
  have h1' : 0 < 1 - θ' := by linarith
  have hs' : 0 < 1 - s := by linarith
  have hd : 0 < (θ - θ') * (1 - s) := mul_pos (sub_pos.2 hθθ) hs'
  obtain ⟨e1, e2, -⟩ := fanS_cb hO z bs z' s θ θ' hs1 hθ hθθ hz hb hz' z
  refine ⟨by rw [e1]; exact mul_ne_zero hO (ne_of_gt e2), 1 / (1 - s), (1 - θ') / ((θ - θ') * (1 - s)),
    (1 - θ) / ((θ - θ') * (1 - s)), by positivity, by positivity, by positivity, fun Y => ?_⟩
  obtain ⟨-, -, f2, f3, f4⟩ := fanS_cb hO z bs z' s θ θ' hs1 hθ hθθ hz hb hz' Y
  refine ⟨?_, ?_, ?_⟩
  · rw [f4]; simp only [fR]; ring
  · rw [f2]; simp only [fL, if_true, Bool.false_eq_true, if_false]; ring
  · rw [f3]; simp only [fB]; ring

theorem fanCd_last (hO : Odet α β a b c ≠ 0) (z bs : Pt) (s θ : ℚ) (hs1 : s < 1) (hθ : θ ≤ s)
    (hz : ch α β a b c z = ((s - θ) / (1 - θ), 1 - (s - θ) / (1 - θ))) (hb : ch α β a b c bs = (s, 0)) :
    FanCd α β a b c z bs b s false (some θ) none := by
  have h1 : 0 < 1 - θ := by linarith
  have hs' : 0 < 1 - s := by linarith
  obtain ⟨e1, e2, -⟩ := fanS_last hO z bs s θ hs1 hθ hz hb z
  refine ⟨by rw [e1]; exact mul_ne_zero hO (ne_of_gt e2), 1 / (1 - s), 1 / (1 - s), (1 - θ) / (1 - s),
    by positivity, by positivity, by positivity, fun Y => ?_⟩
  obtain ⟨-, -, f2, f3, f4⟩ := fanS_last hO z bs s θ hs1 hθ hz hb Y
  refine ⟨?_, ?_, ?_⟩
  · rw [f4]; simp only [fR]; ring
  · rw [f2]; simp only [fL, if_true, Bool.false_eq_true, if_false]; ring
  · rw [f3]; simp only [fB]; ring

end fangeo

section fancons
variable {α β : ℚ} {a b c z bs z' : Pt} {s : ℚ} {onAC : Bool} {θ θ' : Option ℚ}

theorem fanCd_inside (h : FanCd α β a b c z bs z' s onAC θ θ') (Y : Pt) :
    (∀ k : Fin 3, 0 < cd α β z bs z' k Y) ↔
      0 < fL onAC (ch α β a b c Y) ∧ 0 < fB s θ (ch α β a b c Y) ∧ 0 < fR s θ' (ch α β a b c Y) := by
  obtain ⟨-, pL, pB, pR, hL, hB, hR, hY⟩ := h
  obtain ⟨e0, e1, e2⟩ := hY Y
  constructor
  · intro hk
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    simp only [cd] at h0 h1 h2
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    exact ⟨pos_of_mul_pos_right h1 hL.le, pos_of_mul_pos_right h2 hB.le, pos_of_mul_pos_right h0 hR.le⟩
  · rintro ⟨q1, q2, q3⟩ k
    fin_cases k
    · show 0 < la α β z bs z' Y; rw [e0]; exact mul_pos hR q3
    · show 0 < lb α β z bs z' Y; rw [e1]; exact mul_pos hL q1
    · show 0 < lc α β z bs z' Y; rw [e2]; exact mul_pos hB q2

theorem fanCd_outside (h : FanCd α β a b c z bs z' s onAC θ θ') (Y : Pt) :
    (∃ k : Fin 3, cd α β z bs z' k Y < 0) ↔
      fL onAC (ch α β a b c Y) < 0 ∨ fB s θ (ch α β a b c Y) < 0 ∨ fR s θ' (ch α β a b c Y) < 0 := by
  obtain ⟨-, pL, pB, pR, hL, hB, hR, hY⟩ := h
  obtain ⟨e0, e1, e2⟩ := hY Y
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · simp only [cd] at hk; rw [e0] at hk; exact Or.inr (Or.inr (neg_of_mul_neg_right hk hR.le))
    · simp only [cd] at hk; rw [e1] at hk; exact Or.inl (neg_of_mul_neg_right hk hL.le)
    · simp only [cd] at hk; rw [e2] at hk; exact Or.inr (Or.inl (neg_of_mul_neg_right hk hB.le))
  · rintro (q | q | q)
    · exact ⟨1, show lb α β z bs z' Y < 0 by rw [e1]; exact mul_neg_of_pos_of_neg hL q⟩
    · exact ⟨2, show lc α β z bs z' Y < 0 by rw [e2]; exact mul_neg_of_pos_of_neg hB q⟩
    · exact ⟨0, show la α β z bs z' Y < 0 by rw [e0]; exact mul_neg_of_pos_of_neg hR q⟩

end fancons

/-! ### The drawn triangle `T` and slopes in the chart -/

def OpenT (Y : ℚ × ℚ) : Prop := 0 < Y.1 ∧ 0 < Y.2 ∧ Y.1 + Y.2 < 1
def ClosedT (Y : ℚ × ℚ) : Prop := 0 ≤ Y.1 ∧ 0 ≤ Y.2 ∧ Y.1 + Y.2 ≤ 1

/-- the slope of a chart point seen from the pivot `(s, 0)` -/
def tau (s : ℚ) (Y : ℚ × ℚ) : ℚ := (s - Y.1) / Y.2

/-- the slope `τ` lies strictly between the two rays (`none` = no bound) -/
def Btw (θ θ' : Option ℚ) (τ : ℚ) : Prop := (∀ t, θ = some t → τ < t) ∧ (∀ t, θ' = some t → t < τ)

/-- the admissible shapes of fan triangles -/
def FanShape (s : ℚ) : Bool → Option ℚ → Option ℚ → Prop
  | true, none, some θ' => 0 < s ∧ s < 1 ∧ s ≤ θ'
  | true, some θ, some θ' => 0 < s ∧ s < 1 ∧ s ≤ θ' ∧ θ' < θ
  | false, some θ, some θ' => 0 < s ∧ s < 1 ∧ θ ≤ s ∧ θ' < θ
  | false, some θ, none => 0 < s ∧ s < 1 ∧ θ ≤ s
  | _, _, _ => False

theorem gs_neg_iff (s θ : ℚ) (Y : ℚ × ℚ) (hY : 0 < Y.2) : gs s θ Y < 0 ↔ tau s Y < θ := by
  unfold gs tau; rw [div_lt_iff₀ hY]; constructor <;> intro h <;> linarith

theorem gs_pos_iff (s θ : ℚ) (Y : ℚ × ℚ) (hY : 0 < Y.2) : 0 < gs s θ Y ↔ θ < tau s Y := by
  unfold gs tau; rw [lt_div_iff₀ hY]; constructor <;> intro h <;> linarith

/-- a point of the open triangle `T` is in the open fan triangle iff its slope is between the two rays -/
theorem inside_iff_btw (s : ℚ) (onAC : Bool) (θ θ' : Option ℚ) (Y : ℚ × ℚ) (hY : OpenT Y) :
    (0 < fL onAC Y ∧ 0 < fB s θ Y ∧ 0 < fR s θ' Y) ↔ Btw θ θ' (tau s Y) := by
  obtain ⟨h1, h2, h3⟩ := hY
  have hL : 0 < fL onAC Y := by cases onAC <;> simp [fL] <;> linarith
  have hB : 0 < fB s θ Y ↔ ∀ t, θ = some t → tau s Y < t := by
    cases θ with
    | none => simp [fB, h2]
    | some t => simp only [fB, neg_pos, Option.some.injEq, forall_eq']; exact gs_neg_iff s t Y h2
  have hR : 0 < fR s θ' Y ↔ ∀ t, θ' = some t → t < tau s Y := by
    cases θ' with
    | none => simp [fR, h2]
    | some t => simp only [fR, Option.some.injEq, forall_eq']; exact gs_pos_iff s t Y h2
  unfold Btw; rw [← hB, ← hR]; tauto

/-- a point of the open triangle `T` whose slope is not between the rays and on neither ray is strictly outside -/
theorem outside_of_not_btw (s : ℚ) (onAC : Bool) (θ θ' : Option ℚ) (Y : ℚ × ℚ) (hY : OpenT Y)
    (hn : ¬ Btw θ θ' (tau s Y)) (h1 : ∀ t, θ = some t → tau s Y ≠ t) (h2 : ∀ t, θ' = some t → tau s Y ≠ t) :
    fL onAC Y < 0 ∨ fB s θ Y < 0 ∨ fR s θ' Y < 0 := by
  obtain ⟨y1, y2, y3⟩ := hY
  unfold Btw at hn
  rw [not_and_or] at hn
  rcases hn with hn | hn
  · push_neg at hn
    obtain ⟨t, ht, hle⟩ := hn
    subst ht
    right; left
    simp only [fB, neg_neg_iff_pos]
    exact (gs_pos_iff s t Y y2).2 (lt_of_le_of_ne hle (Ne.symm (h1 t rfl)))
  · push_neg at hn
    obtain ⟨t, ht, hle⟩ := hn
    subst ht
    right; right
    simp only [fR]
    exact (gs_neg_iff s t Y y2).2 (lt_of_le_of_ne hle (h2 t rfl))

theorem closed_cb (s t y1 y2 : ℚ) (hs0 : 0 < s) (hs1 : s < 1) (hts : t ≤ s) (c1 : 0 ≤ 1 - y1 - y2) (c2 : s ≤ y1 + t * y2)
    (hy2 : 0 ≤ y2) : ClosedT (y1, y2) := by
  refine ⟨?_, hy2, by simp only; linarith⟩
  simp only
  rcases le_or_gt 0 t with ht | ht
  · have : t * y2 ≤ t * (1 - y1) := mul_le_mul_of_nonneg_left (by linarith) ht
    nlinarith
  · have : t * y2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht.le hy2
    linarith

theorem closed_ac (s t' y1 y2 : ℚ) (hs0 : 0 < s) (hs1 : s < 1) (hts : s ≤ t') (c1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (c3 : 0 ≤ s - y1 - t' * y2) : ClosedT (y1, y2) := by
  refine ⟨c1, hy2, ?_⟩
  simp only
  have h1 : s * y2 ≤ t' * y2 := mul_le_mul_of_nonneg_right hts hy2
  by_contra h
  push_neg at h
  have : s * 1 < s * (y1 + y2) := mul_lt_mul_of_pos_left h hs0
  nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ 1 - s) c1]

/-- a point drawn outside the closed triangle `T` is strictly outside every fan triangle -/
theorem outside_of_not_closed (s : ℚ) (onAC : Bool) (θ θ' : Option ℚ) (hsh : FanShape s onAC θ θ')
    (Y : ℚ × ℚ) (hY : ¬ ClosedT Y) : fL onAC Y < 0 ∨ fB s θ Y < 0 ∨ fR s θ' Y < 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨c1, c2, c3⟩ := hc
  apply hY
  obtain ⟨y1, y2⟩ := Y
  match onAC, θ, θ', hsh, c1, c2, c3 with
  | true, none, some t', ⟨hs0, hs1, hts⟩, c1, c2, c3 =>
    simp only [fL, fB, fR, gs, if_true] at c1 c2 c3
    exact closed_ac s t' y1 y2 hs0 hs1 hts c1 c2 (by linarith)
  | true, some t, some t', ⟨hs0, hs1, hts, htt⟩, c1, c2, c3 =>
    simp only [fL, fB, fR, gs, if_true] at c1 c2 c3
    have hy2 : 0 ≤ y2 := by nlinarith
    exact closed_ac s t' y1 y2 hs0 hs1 hts c1 hy2 (by linarith)
  | false, some t, some t', ⟨hs0, hs1, hts, htt⟩, c1, c2, c3 =>
    simp only [fL, fB, fR, gs, Bool.false_eq_true, if_false] at c1 c2 c3
    have hy2 : 0 ≤ y2 := by nlinarith
    exact closed_cb s t y1 y2 hs0 hs1 hts (by linarith) (by linarith) hy2
  | false, some t, none, ⟨hs0, hs1, hts⟩, c1, c2, c3 =>
    simp only [fL, fB, fR, gs, Bool.false_eq_true, if_false] at c1 c2 c3
    exact closed_cb s t y1 y2 hs0 hs1 hts (by linarith) (by linarith) c3

end Lean42
