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

end fantri

end Lean42
