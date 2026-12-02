/-
  Lean42.Chart -- the chart of a drawn triangle (DELTA_TO_R.md, 2.8).

  Fix a drawn triangle `T = abc` with `O = Odet α β a b c ≠ 0`.  The chart of a point `x` is the pair
  `ch x = (lb x, lc x)` of its barycentric coordinates in `T`: `a, b, c` have charts `(0,0), (1,0), (0,1)`.
  Every drawn point is determined by its chart (`recon`), and determinants of drawn vectors are `O` times the
  determinants of the chart vectors (`det_chart`).  Hence the orientation and the barycentric coordinates of any
  other triangle `a'b'c'` are computed in the chart (`odet_chart`, `lb_chart`, `lc_chart`).  The fan
  construction works entirely in the chart.
-/
import Lean42.Frame

set_option autoImplicit false

namespace Lean42

section chart
variable {α β : ℚ} {a b c : Pt}

/-- the chart of a point in the frame of the drawn triangle `abc` -/
def ch (α β : ℚ) (a b c : Pt) (x : Pt) : ℚ × ℚ := (lb α β a b c x, lc α β a b c x)

/-- **Determinants in the chart.**  The determinant of two drawn difference vectors is `O` times the determinant of
    the chart difference vectors. -/
theorem det_chart (hO : Odet α β a b c ≠ 0) (p q r s : Pt) :
    det2 ((prj α β p).1 - (prj α β q).1, (prj α β p).2 - (prj α β q).2)
        ((prj α β r).1 - (prj α β s).1, (prj α β r).2 - (prj α β s).2) =
      Odet α β a b c * det2 ((ch α β a b c p).1 - (ch α β a b c q).1, (ch α β a b c p).2 - (ch α β a b c q).2)
        ((ch α β a b c r).1 - (ch α β a b c s).1, (ch α β a b c r).2 - (ch α β a b c s).2) := by
  have hp := recon hO p
  have hq := recon hO q
  have hr := recon hO r
  have hs := recon hO s
  simp only [ch]
  rw [hp, hq, hr, hs]
  simp only [Odet, det2]
  ring

theorem odet_chart (hO : Odet α β a b c ≠ 0) (a' b' c' : Pt) :
    Odet α β a' b' c' =
      Odet α β a b c * det2 ((ch α β a b c b').1 - (ch α β a b c a').1, (ch α β a b c b').2 - (ch α β a b c a').2)
        ((ch α β a b c c').1 - (ch α β a b c a').1, (ch α β a b c c').2 - (ch α β a b c a').2) := by
  unfold Odet
  exact det_chart hO b' a' c' a'

theorem lb_chart (hO : Odet α β a b c ≠ 0) (a' b' c' x : Pt) :
    lb α β a' b' c' x =
      det2 ((ch α β a b c x).1 - (ch α β a b c a').1, (ch α β a b c x).2 - (ch α β a b c a').2)
        ((ch α β a b c c').1 - (ch α β a b c a').1, (ch α β a b c c').2 - (ch α β a b c a').2) /
      det2 ((ch α β a b c b').1 - (ch α β a b c a').1, (ch α β a b c b').2 - (ch α β a b c a').2)
        ((ch α β a b c c').1 - (ch α β a b c a').1, (ch α β a b c c').2 - (ch α β a b c a').2) := by
  unfold lb
  rw [det_chart hO x a' c' a', odet_chart hO a' b' c', mul_div_mul_left _ _ hO]

theorem lc_chart (hO : Odet α β a b c ≠ 0) (a' b' c' x : Pt) :
    lc α β a' b' c' x =
      det2 ((ch α β a b c b').1 - (ch α β a b c a').1, (ch α β a b c b').2 - (ch α β a b c a').2)
        ((ch α β a b c x).1 - (ch α β a b c a').1, (ch α β a b c x).2 - (ch α β a b c a').2) /
      det2 ((ch α β a b c b').1 - (ch α β a b c a').1, (ch α β a b c b').2 - (ch α β a b c a').2)
        ((ch α β a b c c').1 - (ch α β a b c a').1, (ch α β a b c c').2 - (ch α β a b c a').2) := by
  unfold lc
  rw [det_chart hO b' a' x a', odet_chart hO a' b' c', mul_div_mul_left _ _ hO]

/-- the chart of a point of a segment -/
theorem ch_lerp (x y : Pt) (t : ℚ) :
    ch α β a b c (lerp3 x y t) = ((ch α β a b c x).1 + t * ((ch α β a b c y).1 - (ch α β a b c x).1),
      (ch α β a b c x).2 + t * ((ch α β a b c y).2 - (ch α β a b c x).2)) := by
  simp only [ch, lb_lerp, lc_lerp]

theorem ch_a : ch α β a b c a = (0, 0) := by simp [ch, lb_a, lc_a]
theorem ch_b (hO : Odet α β a b c ≠ 0) : ch α β a b c b = (1, 0) := by simp [ch, lb_b hO, lc_b]
theorem ch_c (hO : Odet α β a b c ≠ 0) : ch α β a b c c = (0, 1) := by simp [ch, lb_c, lc_c hO]

/-- two points with the same chart have the same drawing -/
theorem prj_of_ch (hO : Odet α β a b c ≠ 0) (x y : Pt) (h : ch α β a b c x = ch α β a b c y) :
    prj α β x = prj α β y := by
  have h1 : lb α β a b c x = lb α β a b c y := congrArg Prod.fst h
  have h2 : lc α β a b c x = lc α β a b c y := congrArg Prod.snd h
  rw [recon hO x, recon hO y, h1, h2]

end chart

end Lean42

namespace Lean42
section chartpts
variable {α β : ℚ} {a b c : Pt}

theorem ch_ac (hO : Odet α β a b c ≠ 0) (v : ℚ) : ch α β a b c (lerp3 a c v) = (0, v) := by
  rw [ch_lerp, ch_a, ch_c hO]; simp

theorem ch_cb (hO : Odet α β a b c ≠ 0) (u : ℚ) : ch α β a b c (lerp3 c b u) = (u, 1 - u) := by
  rw [ch_lerp, ch_c hO, ch_b hO]; ext <;> simp; ring

theorem ch_ab (hO : Odet α β a b c ≠ 0) (t : ℚ) : ch α β a b c (lerp3 a b t) = (t, 0) := by
  rw [ch_lerp, ch_a, ch_b hO]; simp

end chartpts
end Lean42
