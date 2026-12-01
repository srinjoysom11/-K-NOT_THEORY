/-
  Lean42.FXGeom -- the geometry of the step FX: two passive chords `e1`, `e2` that cross at a point `X` of the open fan
  triangle (DELTA_TO_R.md, section 3, case FX).

  * `chord_between`: a point of a passive chord in the open triangle lies strictly between its two feet;
  * `cross_orders`: two chords that meet in the open triangle meet `B` and `R` in opposite orders (O1, contrapositive);
  * `eOver_hgt`: at a crossing, the edge that is over is the one higher above the plane of the Delta-triangle;
  * `fx_pattern`: the fourth height pattern (the under strand above the plane, the over strand below) is impossible;
  * `three_line`, `three_line_sign`: the R3 sign identity `mu * det(dT, dM) = nu * det(dT, dB)` for three lines.
-/
import Lean42.Hairpin

namespace Lean42

section fxgeom
variable {α β : ℚ} {a b c tA tB tC : Pt}

theorem aff_sign (f0 k s s0 s1 : ℚ) (h0 : f0 + s0 * k = 0) (h1 : 0 < f0 + s1 * k) (hs : 0 < f0 + s * k) :
    0 < (s - s0) * (s1 - s0) := by
  have e1 : f0 + s * k = (s - s0) * k := by linarith
  have e2 : f0 + s1 * k = (s1 - s0) * k := by linarith
  rw [e1] at hs; rw [e2] at h1
  have : 0 < ((s - s0) * k) * ((s1 - s0) * k) := mul_pos hs h1
  have hk : 0 < k ^ 2 := by
    have : k ≠ 0 := by rintro rfl; simp at hs
    positivity
  have e3 : ((s - s0) * k) * ((s1 - s0) * k) = k ^ 2 * ((s - s0) * (s1 - s0)) := by ring
  rw [e3] at this
  exact (pos_iff_of_mul_pos this).1 hk

/-- **A point of a passive chord in the open triangle lies between its feet.** -/
theorem chord_between (hO : Odet α β a b c ≠ 0) (u v : Pt) (xB xR : Xing)
    (hB : xing α β (u, v) (a, b) = some xB) (hR : xing α β (u, v) (c, b) = some xR) (s : ℚ)
    (hs : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 u v s)) :
    min xB.s xR.s < s ∧ s < max xB.s xR.s := by
  obtain ⟨_, _, aB, cB, rB⟩ := xing_B_data hO u v xB hB
  obtain ⟨_, _, cR, aR, rR⟩ := xing_R_data hO u v xR hR
  have l1 := aff_sign (lc α β a b c u) (lc α β a b c v - lc α β a b c u) s xB.s xR.s
    (by rw [← lc_lerp]; exact cB) (by rw [← lc_lerp, cR]; linarith [rR.2.2.2]) (by rw [← lc_lerp]; exact hs 2)
  have l2 := aff_sign (la α β a b c u) (la α β a b c v - la α β a b c u) s xR.s xB.s
    (by rw [← la_lerp]; exact aR) (by rw [← la_lerp, aB]; linarith [rB.2.2.2]) (by rw [← la_lerp]; exact hs 0)
  rcases lt_or_ge xB.s xR.s with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

/-- **O1, contrapositive.**  Two passive chords that meet at a point of the open triangle meet `B` and `R` in opposite
    orders. -/
theorem cross_orders (hO : Odet α β a b c ≠ 0) (u v u' v' : Pt) (xB xR xB' xR' : Xing)
    (hB : xing α β (u, v) (a, b) = some xB) (hR : xing α β (u, v) (c, b) = some xR)
    (hB' : xing α β (u', v') (a, b) = some xB') (hR' : xing α β (u', v') (c, b) = some xR')
    (s s' : ℚ) (hpt : prj α β (lerp3 u v s) = prj α β (lerp3 u' v' s'))
    (hin : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 u' v' s')) :
    ¬ (0 < (xB'.t - xB.t) * (xR'.t - xR.t)) := by
  intro hsame
  obtain ⟨_, tB, _, cB, rB⟩ := xing_B_data hO u v xB hB
  obtain ⟨_, tR, cR, _, rR⟩ := xing_R_data hO u v xR hR
  -- the line function of the first chord vanishes along it
  set ℓ := lineF α β a b c xB.t xR.t with hℓ
  have hzero : ∀ r : ℚ, ℓ (lerp3 u v r) = 0 := by
    intro r
    have k1 : ℓ (lerp3 u v xB.s) = 0 := by rw [hℓ]; unfold lineF; rw [cB, ← tB]; ring
    have k2 : ℓ (lerp3 u v xR.s) = 0 := by rw [hℓ]; unfold lineF; rw [cR, ← tR]; ring
    have aff : ∀ t : ℚ, ℓ (lerp3 u v t) = ℓ u + t * (ℓ v - ℓ u) := by
      intro t; rw [hℓ]; unfold lineF; rw [lb_lerp, lc_lerp]; ring
    rw [aff] at k1 k2 ⊢
    have hne : xB.s ≠ xR.s := by
      intro h
      have := cB; rw [h, cR] at this; linarith [rR.2.2.2]
    have hk : ℓ v - ℓ u = 0 := by
      have : (xB.s - xR.s) * (ℓ v - ℓ u) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hne
      · exact h
    rw [hk] at k1 ⊢; linarith
  have hX : ℓ (lerp3 u' v' s') = 0 := by
    have := hzero s
    rw [hℓ] at this ⊢; unfold lineF at this ⊢
    rw [← lb_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt,
      ← lc_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt]
    exact this
  -- at the feet of the second chord it has the same strict sign
  have f1 := lineF_B hO xB.t xR.t u' v' xB' hB'
  have f2 := lineF_R hO xB.t xR.t u' v' xR' hR'
  have hbt := chord_between hO u' v' xB' xR' hB' hR' s' hin
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := between_theta xB'.s xR'.s s' hbt
  have aff' : ℓ (lerp3 u' v' s') = (1 - θ) * ℓ (lerp3 u' v' xB'.s) + θ * ℓ (lerp3 u' v' xR'.s) := by
    rw [hθ, hℓ]; unfold lineF; rw [lb_comb, lc_comb]; ring
  rw [← hℓ] at f1 f2
  rw [aff', f1, f2] at hX
  have h1ρ : 0 < 1 - xR.t := by linarith [rR.2.2.2]
  have h1β : 0 < 1 - xB.t := by linarith [rB.2.2.2]
  rcases lt_or_gt_of_ne (show xB'.t - xB.t ≠ 0 by intro h; rw [h] at hsame; simp at hsame) with h | h
  · have h' : xR'.t - xR.t < 0 := by
      by_contra hc; push_neg at hc; nlinarith
    have : 0 < (1 - θ) * (-(1 - xR.t) * (xB'.t - xB.t)) + θ * ((xR.t - xR'.t) * (1 - xB.t)) := by
      have p1 : 0 < -(1 - xR.t) * (xB'.t - xB.t) := by nlinarith
      have p2 : 0 < (xR.t - xR'.t) * (1 - xB.t) := mul_pos (by linarith) h1β
      exact add_pos (mul_pos (by linarith) p1) (mul_pos hθ0 p2)
    linarith
  · have h' : 0 < xR'.t - xR.t := by
      by_contra hc; push_neg at hc; nlinarith
    have : (1 - θ) * (-(1 - xR.t) * (xB'.t - xB.t)) + θ * ((xR.t - xR'.t) * (1 - xB.t)) < 0 := by
      have p1 : -(1 - xR.t) * (xB'.t - xB.t) < 0 := by nlinarith
      have p2 : (xR.t - xR'.t) * (1 - xB.t) < 0 := mul_neg_of_neg_of_pos (by linarith) h1β
      exact add_neg (mul_neg_of_pos_of_neg (by linarith) p1) (mul_neg_of_pos_of_neg hθ0 p2)
    linarith

/-- at a crossing, the over edge is the one higher above the plane of the Delta-triangle -/
theorem eOver_hgt (u v m1 m2 : Pt) (x : Xing) (h : xing α β (u, v) (m1, m2) = some x) :
    (x.eOver = true ↔ hgt α β tA tB tC (lerp3 m1 m2 x.t) < hgt α β tA tB tC (lerp3 u v x.s)) := by
  have hd := (xing_data α β (u, v) (m1, m2) x h).1
  have hpt := xing_point α β (u, v) (m1, m2) x h
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have hz : zT α β tA tB tC (lerp3 u v x.s) = zT α β tA tB tC (lerp3 m1 m2 x.t) := by
    unfold zT
    rw [la_prj (α := α) (β := β) (a := tA) (b := tB) (c := tC) _ _ hpt,
      lb_prj (α := α) (β := β) (a := tA) (b := tB) (c := tC) _ _ hpt,
      lc_prj (α := α) (β := β) (a := tA) (b := tB) (c := tC) _ _ hpt]
  rw [hd]
  unfold hgt
  rw [hz, lerp3_apply, lerp3_apply]
  simp only [Fin.isValue]
  constructor <;> intro hh <;> linarith

/-- **The impossible height pattern.**  If `e1` is over `e2` at a crossing in the open triangle, then `e1` is not below
    the plane while `e2` is above it. -/
theorem fx_pattern (hO : Odet α β a b c ≠ 0) (u1 v1 u2 v2 : Pt) (x0 : Xing)
    (hx0 : xing α β (u1, v1) (u2, v2) = some x0) (hov : x0.eOver = true)
    (hin : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 u1 v1 x0.s))
    (hdr : ∀ y : Pt, 0 ≤ la α β a b c y → 0 ≤ lb α β a b c y → 0 ≤ lc α β a b c y → InDrawn α β tA tB tC y)
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0)
    (hfr1 : Free α β tA tB tC u1 v1) (hfr2 : Free α β tA tB tC u2 v2)
    (y1 y2 : Xing) (hy1 : xing α β (u1, v1) (a, b) = some y1) (hy2 : xing α β (u2, v2) (a, b) = some y2) :
    ¬ (y1.eOver = false ∧ y2.eOver = true) := by
  rintro ⟨h1, h2⟩
  have hpt := xing_point α β (u1, v1) (u2, v2) x0 hx0
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have hin2 : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 u2 v2 x0.t) := by
    intro k; rw [← cd_prj k _ _ hpt]; exact hin k
  have hD1 : InDrawn α β tA tB tC (lerp3 u1 v1 x0.s) := hdr _ (hin 0).le (hin 1).le (hin 2).le
  have hD2 : InDrawn α β tA tB tC (lerp3 u2 v2 x0.t) := hdr _ (hin2 0).le (hin2 1).le (hin2 2).le
  obtain ⟨_, _, hxs⟩ := xing_params α β (u1, v1) (u2, v2) x0 hx0
  obtain ⟨_, _, r1⟩ := xing_params α β (u1, v1) (a, b) y1 hy1
  obtain ⟨_, _, r2⟩ := xing_params α β (u2, v2) (a, b) y2 hy2
  have hf1 := eOver_iff (tA := tA) (tB := tB) (tC := tC) α β u1 v1 a b y1 hy1 hpa hpb
  have hf2 := eOver_iff (tA := tA) (tB := tB) (tC := tC) α β u2 v2 a b y2 hy2 hpa hpb
  have hI1 : InDrawn α β tA tB tC (lerp3 u1 v1 y1.s) := side_indrawn hO 2 u1 v1 y1 hy1 hdr
  have hI2 : InDrawn α β tA tB tC (lerp3 u2 v2 y2.s) := side_indrawn hO 2 u2 v2 y2 hy2 hdr
  have s1 := hfr1.same y1.s x0.s r1.1.le r1.2.1.le hxs.1.le hxs.2.1.le hI1 hD1
  have s2 := hfr2.same y2.s x0.t r2.1.le r2.2.1.le hxs.2.2.1.le hxs.2.2.2.le hI2 hD2
  have n1 := hfr1.ne x0.s hxs.1.le hxs.2.1.le hD1
  have a1 : hgt α β tA tB tC (lerp3 u1 v1 x0.s) < 0 := by
    rcases lt_or_gt_of_ne n1 with h | h
    · exact h
    · exfalso; have := (hf1.2 (s1.2 h)); rw [h1] at this; exact Bool.false_ne_true this
  have a2 : 0 < hgt α β tA tB tC (lerp3 u2 v2 x0.t) := s2.1 (hf2.1 h2)
  have := (eOver_hgt (tA := tA) (tB := tB) (tC := tC) u1 v1 u2 v2 x0 hx0).1 hov
  linarith

/-- **The three-line identity.** -/
theorem three_line (pT qT pM qM pB qB : ℚ × ℚ) (sTx sTy sMx sMz sBy sBz : ℚ)
    (hx : dl pT qT sTx = dl pM qM sMx) (hy : dl pT qT sTy = dl pB qB sBy) (hz : dl pM qM sMz = dl pB qB sBz) :
    (sMz - sMx) * det2 (qT.1 - pT.1, qT.2 - pT.2) (qM.1 - pM.1, qM.2 - pM.2) =
      (sBz - sBy) * det2 (qT.1 - pT.1, qT.2 - pT.2) (qB.1 - pB.1, qB.2 - pB.2) := by
  simp only [dl, Prod.mk.injEq] at hx hy hz
  unfold det2
  simp only
  linear_combination (qT.1 - pT.1) * (hz.2 + hx.2 - hy.2) - (qT.2 - pT.2) * (hz.1 + hx.1 - hy.1)

/-- **The R3 sign condition** from the three-line identity: all four numbers non-zero. -/
theorem three_line_sign (μ ν dm db : ℚ) (h : μ * dm = ν * db) (hμ : μ ≠ 0) (hν : ν ≠ 0) (hm : dm ≠ 0) (hb : db ≠ 0) :
    (decide (0 < dm) = decide (0 < db)) ↔ (decide (0 < μ) = decide (0 < ν)) := by
  rcases lt_or_gt_of_ne hμ with h1 | h1 <;> rcases lt_or_gt_of_ne hν with h2 | h2 <;>
    rcases lt_or_gt_of_ne hm with h3 | h3 <;> rcases lt_or_gt_of_ne hb with h4 | h4 <;>
    simp [h1, h2, h3, h4, not_lt.2 h1.le, not_lt.2 h2.le, not_lt.2 h3.le, not_lt.2 h4.le] <;> nlinarith

end fxgeom

end Lean42
