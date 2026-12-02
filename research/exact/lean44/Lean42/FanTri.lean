/-
  Lean42.FanTri -- the fan triangles in the chart of the Delta-triangle (ideation/FAN_PLAN.md).

  A fan triangle has the corners `z, b*, z'`: the pivot `b*` on the side `ab` (chart `(s, 0)`) and two fan points
  `z, z'` on the side `ac` (charts `(0, v)`, `(0, v')`, `v < v'`) or on the side `cb` (charts `(u, 1-u)`,
  `(u', 1-u')`, `u < u'`).  Here we compute its orientation and its barycentric coordinates in the chart, and
  express "the drawing of `Y` is in the open fan triangle" by the slope of `Y` seen from `b*`: with
  `gs θ Y = (s - Y.1) - θ Y.2`, a point of the open triangle `T` is in the open fan triangle iff it is strictly
  between the rays of slopes `θ` (through `z`) and `θ'` (through `z'`).
-/
import Lean42.Chart

set_option autoImplicit false

namespace Lean42

section fantri
variable {α β : ℚ} {a b c : Pt}

/-- the side of the ray of slope `θ` from the pivot `(s, 0)` on which the chart point `Y` lies -/
def gs (s θ : ℚ) (Y : ℚ × ℚ) : ℚ := (s - Y.1) - θ * Y.2

/-- **Fan triangle on `ac`**: orientation and coordinates. -/
theorem fan_ac (hO : Odet α β a b c ≠ 0) (z bs z' : Pt) (s v v' : ℚ) (hs : 0 < s) (hvv : v < v')
    (hz : ch α β a b c z = (0, v)) (hb : ch α β a b c bs = (s, 0)) (hz' : ch α β a b c z' = (0, v')) (Y : Pt) :
    Odet α β z bs z' = Odet α β a b c * (s * (v' - v)) ∧
    lb α β z bs z' Y = (ch α β a b c Y).1 / s ∧
    lc α β z bs z' Y = (s * ((ch α β a b c Y).2 - v) + v * (ch α β a b c Y).1) / (s * (v' - v)) ∧
    la α β z bs z' Y = (s * (v' - (ch α β a b c Y).2) - v' * (ch α β a b c Y).1) / (s * (v' - v)) := by
  have hd : v' - v ≠ 0 := sub_ne_zero.2 (ne_of_gt hvv)
  have hs' : s ≠ 0 := ne_of_gt hs
  have hO' := odet_chart (α := α) (β := β) hO z bs z'
  have hb' := lb_chart (α := α) (β := β) hO z bs z' Y
  have hc' := lc_chart (α := α) (β := β) hO z bs z' Y
  rw [hz, hb, hz'] at hO' hb' hc'
  simp only [det2] at hO' hb' hc'
  refine ⟨by rw [hO']; ring, ?_, ?_, ?_⟩
  · rw [hb']; field_simp; ring
  · rw [hc']; field_simp; ring
  · unfold la; rw [hb', hc']; field_simp; ring

/-- **Fan triangle on `cb`**: orientation and coordinates. -/
theorem fan_cb (hO : Odet α β a b c ≠ 0) (z bs z' : Pt) (s u u' : ℚ) (hs : s < 1) (huu : u < u')
    (hz : ch α β a b c z = (u, 1 - u)) (hb : ch α β a b c bs = (s, 0)) (hz' : ch α β a b c z' = (u', 1 - u'))
    (Y : Pt) :
    Odet α β z bs z' = Odet α β a b c * ((u' - u) * (1 - s)) ∧
    lb α β z bs z' Y = (1 - (ch α β a b c Y).1 - (ch α β a b c Y).2) / (1 - s) ∧
    lc α β z bs z' Y = ((s - u) * ((ch α β a b c Y).2 - 1 + u) - (u - 1) * ((ch α β a b c Y).1 - u)) /
      ((u' - u) * (1 - s)) ∧
    la α β z bs z' Y = ((u' - 1) * ((ch α β a b c Y).1 - u') - (s - u') * ((ch α β a b c Y).2 - 1 + u')) /
      ((u' - u) * (1 - s)) := by
  have hd : u' - u ≠ 0 := sub_ne_zero.2 (ne_of_gt huu)
  have hs' : 1 - s ≠ 0 := sub_ne_zero.2 (ne_of_gt hs)
  have hO' := odet_chart (α := α) (β := β) hO z bs z'
  have hb' := lb_chart (α := α) (β := β) hO z bs z' Y
  have hc' := lc_chart (α := α) (β := β) hO z bs z' Y
  rw [hz, hb, hz'] at hO' hb' hc'
  simp only [det2] at hO' hb' hc'
  have hD : (s - u) * (1 - u' - (1 - u)) - (0 - (1 - u)) * (u' - u) = (u' - u) * (1 - s) := by ring
  rw [hD] at hb' hc'
  refine ⟨by rw [hO']; ring, ?_, ?_, ?_⟩
  · rw [hb']; field_simp; ring
  · rw [hc']; field_simp; ring
  · unfold la; rw [hb', hc']; field_simp; ring

/-! ### Fan triangles with corners given by slopes

  The fan point of slope `θ` has the chart `(0, s/θ)` on `ac` (for `θ ≥ s`) and `(u, 1-u)` with
  `u = (s-θ)/(1-θ)` on `cb` (for `θ < s`).  In each of the four shapes below (inner on `ac`, first, inner on `cb`,
  last) the coordinates of the fan triangle are positive multiples of `y1` or `1 - y1 - y2` (the side `L`),
  `-gs θ Y` (the side `B`, the ray through `z`) and `gs θ' Y` (the side `R`, the ray through `z'`). -/

theorem fanS_ac (hO : Odet α β a b c ≠ 0) (z bs z' : Pt) (s θ θ' : ℚ) (hs : 0 < s) (hθ' : s ≤ θ') (hθθ : θ' < θ)
    (hz : ch α β a b c z = (0, s / θ)) (hb : ch α β a b c bs = (s, 0)) (hz' : ch α β a b c z' = (0, s / θ'))
    (Y : Pt) :
    Odet α β z bs z' = Odet α β a b c * (s * (s / θ' - s / θ)) ∧ 0 < s * (s / θ' - s / θ) ∧
    lb α β z bs z' Y = (ch α β a b c Y).1 / s ∧
    lc α β z bs z' Y = -θ' * gs s θ (ch α β a b c Y) / (s * (θ - θ')) ∧
    la α β z bs z' Y = θ * gs s θ' (ch α β a b c Y) / (s * (θ - θ')) := by
  have h0 : 0 < θ' := lt_of_lt_of_le hs hθ'
  have h1 : 0 < θ := lt_trans h0 hθθ
  have hvv : s / θ < s / θ' := div_lt_div_of_pos_left hs h0 hθθ
  obtain ⟨e1, e2, e3, e4⟩ := fan_ac hO z bs z' s (s / θ) (s / θ') hs hvv hz hb hz' Y
  have hd : θ - θ' ≠ 0 := sub_ne_zero.2 (ne_of_gt hθθ)
  refine ⟨e1, mul_pos hs (sub_pos.2 hvv), e2, ?_, ?_⟩
  · rw [e3]; unfold gs; field_simp; ring
  · rw [e4]; unfold gs; field_simp; ring

theorem fanS_first (hO : Odet α β a b c ≠ 0) (bs z' : Pt) (s θ' : ℚ) (hs : 0 < s) (hθ' : s ≤ θ')
    (hb : ch α β a b c bs = (s, 0)) (hz' : ch α β a b c z' = (0, s / θ')) (Y : Pt) :
    Odet α β a bs z' = Odet α β a b c * (s * (s / θ')) ∧ 0 < s * (s / θ') ∧
    lb α β a bs z' Y = (ch α β a b c Y).1 / s ∧
    lc α β a bs z' Y = θ' * (ch α β a b c Y).2 / s ∧
    la α β a bs z' Y = gs s θ' (ch α β a b c Y) / s := by
  have h0 : 0 < θ' := lt_of_lt_of_le hs hθ'
  have hvv : (0 : ℚ) < s / θ' := div_pos hs h0
  have hz : ch α β a b c a = (0, 0) := ch_a
  have hsn : s ≠ 0 := ne_of_gt hs
  have hθn : θ' ≠ 0 := ne_of_gt h0
  obtain ⟨e1, e2, e3, e4⟩ := fan_ac hO a bs z' s 0 (s / θ') hs hvv hz hb hz' Y
  refine ⟨by rw [e1]; ring, mul_pos hs hvv, e2, ?_, ?_⟩
  · rw [e3]; simp only [sub_zero, zero_mul, add_zero]; field_simp
  · rw [e4]; unfold gs; simp only [sub_zero]; field_simp; ring

theorem fanS_cb (hO : Odet α β a b c ≠ 0) (z bs z' : Pt) (s θ θ' : ℚ) (hs1 : s < 1) (hθ : θ ≤ s) (hθθ : θ' < θ)
    (hz : ch α β a b c z = ((s - θ) / (1 - θ), 1 - (s - θ) / (1 - θ))) (hb : ch α β a b c bs = (s, 0))
    (hz' : ch α β a b c z' = ((s - θ') / (1 - θ'), 1 - (s - θ') / (1 - θ'))) (Y : Pt) :
    Odet α β z bs z' = Odet α β a b c * (((s - θ') / (1 - θ') - (s - θ) / (1 - θ)) * (1 - s)) ∧
    0 < ((s - θ') / (1 - θ') - (s - θ) / (1 - θ)) * (1 - s) ∧
    lb α β z bs z' Y = (1 - (ch α β a b c Y).1 - (ch α β a b c Y).2) / (1 - s) ∧
    lc α β z bs z' Y = -(1 - θ') * gs s θ (ch α β a b c Y) / ((θ - θ') * (1 - s)) ∧
    la α β z bs z' Y = (1 - θ) * gs s θ' (ch α β a b c Y) / ((θ - θ') * (1 - s)) := by
  have h1 : 0 < 1 - θ := by linarith
  have h1' : 0 < 1 - θ' := by linarith
  have hs' : 0 < 1 - s := by linarith
  have hk : (s - θ') / (1 - θ') - (s - θ) / (1 - θ) = (θ - θ') * (1 - s) / ((1 - θ) * (1 - θ')) := by
    field_simp; ring
  have hpos : 0 < (s - θ') / (1 - θ') - (s - θ) / (1 - θ) := by
    rw [hk]; exact div_pos (mul_pos (sub_pos.2 hθθ) hs') (mul_pos h1 h1')
  have huu : (s - θ) / (1 - θ) < (s - θ') / (1 - θ') := sub_pos.1 hpos
  obtain ⟨e1, e2, e3, e4⟩ := fan_cb hO z bs z' s _ _ hs1 huu hz hb hz' Y
  have hd : θ - θ' ≠ 0 := sub_ne_zero.2 (ne_of_gt hθθ)
  have h1n : 1 - θ ≠ 0 := ne_of_gt h1
  have h1n' : 1 - θ' ≠ 0 := ne_of_gt h1'
  have hsn : 1 - s ≠ 0 := ne_of_gt hs'
  refine ⟨e1, mul_pos hpos hs', e2, ?_, ?_⟩
  · rw [e3, hk]; unfold gs; field_simp; ring
  · rw [e4, hk]; unfold gs; field_simp; ring

theorem fanS_last (hO : Odet α β a b c ≠ 0) (z bs : Pt) (s θ : ℚ) (hs1 : s < 1) (hθ : θ ≤ s)
    (hz : ch α β a b c z = ((s - θ) / (1 - θ), 1 - (s - θ) / (1 - θ))) (hb : ch α β a b c bs = (s, 0)) (Y : Pt) :
    Odet α β z bs b = Odet α β a b c * ((1 - (s - θ) / (1 - θ)) * (1 - s)) ∧
    0 < (1 - (s - θ) / (1 - θ)) * (1 - s) ∧
    lb α β z bs b Y = (1 - (ch α β a b c Y).1 - (ch α β a b c Y).2) / (1 - s) ∧
    lc α β z bs b Y = -gs s θ (ch α β a b c Y) / (1 - s) ∧
    la α β z bs b Y = (1 - θ) * (ch α β a b c Y).2 / (1 - s) := by
  have h1 : 0 < 1 - θ := by linarith
  have hs' : 0 < 1 - s := by linarith
  have hk : 1 - (s - θ) / (1 - θ) = (1 - s) / (1 - θ) := by field_simp; ring
  have hpos : 0 < 1 - (s - θ) / (1 - θ) := by rw [hk]; exact div_pos hs' h1
  have huu : (s - θ) / (1 - θ) < 1 := by linarith
  have hb' : ch α β a b c b = (1, 1 - 1) := by rw [ch_b hO]; norm_num
  obtain ⟨e1, e2, e3, e4⟩ := fan_cb hO z bs b s _ 1 hs1 huu hz hb hb' Y
  have h1n : 1 - θ ≠ 0 := ne_of_gt h1
  have hsn : 1 - s ≠ 0 := ne_of_gt hs'
  refine ⟨e1, mul_pos hpos hs', e2, ?_, ?_⟩
  · rw [e3, hk]; unfold gs; field_simp; ring
  · rw [e4, hk]; field_simp; ring

end fantri

end Lean42
