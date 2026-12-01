/-
  Lean42.Order -- the feet of two passive strands on the old side and on the new side are in the same order
  (DELTA_TO_R.md, 2.5, lemma O1).  Otherwise the two chords would meet in the open triangle, which is a feature.
-/
import Lean42.Arc

namespace Lean42

section order
variable {α β : ℚ} {a b c : Pt}

/-- `NF` for two strands: no point of the open drawn triangle is on both -/
def NoShared (α β : ℚ) (a b c : Pt) (u v u' v' : Pt) : Prop :=
  ∀ r r' : ℚ, 0 < r → r < 1 → 0 < r' → r' < 1 → prj α β (lerp3 u v r) = prj α β (lerp3 u' v' r') →
    ¬ (0 < la α β a b c (lerp3 u v r) ∧ 0 < lb α β a b c (lerp3 u v r) ∧ 0 < lc α β a b c (lerp3 u v r))

/-- **O1.** Two passive strands that share no point of the open triangle cross the old side and the new side in
    the same order. -/
theorem passive_order (hO : Odet α β a b c ≠ 0) (u v u' v' : Pt)
    (xB xR xB' xR' : Xing)
    (hB : xing α β (u, v) (a, b) = some xB) (hR : xing α β (u, v) (c, b) = some xR)
    (hB' : xing α β (u', v') (a, b) = some xB') (hR' : xing α β (u', v') (c, b) = some xR')
    (hNF : NoShared α β a b c u v u' v') (hne : xR.t ≠ xR'.t) (hlt : xB.t < xB'.t) : xR.t < xR'.t := by
  obtain ⟨sB, tB, aB, cB, rB⟩ := xing_B_data hO u v xB hB
  obtain ⟨sR, tR, cR, aR, rR⟩ := xing_R_data hO u v xR hR
  obtain ⟨sB', tB', aB', cB', rB'⟩ := xing_B_data hO u' v' xB' hB'
  obtain ⟨sR', tR', cR', aR', rR'⟩ := xing_R_data hO u' v' xR' hR'
  by_contra hcon
  push_neg at hcon
  have hgt' : xR'.t < xR.t := lt_of_le_of_ne hcon (Ne.symm hne)
  have hch := chords_meet xB.t xR.t xB'.t xR'.t ⟨rB.2.2.1, rB.2.2.2⟩ ⟨rR.2.2.1, rR.2.2.2⟩
    ⟨rB'.2.2.1, rB'.2.2.2⟩ ⟨rR'.2.2.1, rR'.2.2.2⟩
    (mul_neg_of_neg_of_pos (sub_neg.2 hlt) (sub_pos.2 hgt'))
  obtain ⟨σ, σ', hσ0, hσ1, hσ'0, hσ'1, e1, e2⟩ := hch
  set r := xB.s + σ * (xR.s - xB.s) with hr
  set r' := xB'.s + σ' * (xR'.s - xB'.s) with hr'
  have hrc : r = (1 - σ) * xB.s + σ * xR.s := by rw [hr]; ring
  have hrc1 : 1 - r = (1 - σ) * (1 - xB.s) + σ * (1 - xR.s) := by rw [hr]; ring
  have hr'c : r' = (1 - σ') * xB'.s + σ' * xR'.s := by rw [hr']; ring
  have hr'c1 : 1 - r' = (1 - σ') * (1 - xB'.s) + σ' * (1 - xR'.s) := by rw [hr']; ring
  have hr0 : 0 < r := by
    rw [hrc]; exact add_pos (mul_pos (by linarith) rB.1) (mul_pos hσ0 rR.1)
  have hr1 : r < 1 := by
    have : 0 < 1 - r := by
      rw [hrc1]; exact add_pos (mul_pos (by linarith) (by linarith [rB.2.1])) (mul_pos hσ0 (by linarith [rR.2.1]))
    linarith
  have hr'0 : 0 < r' := by
    rw [hr'c]; exact add_pos (mul_pos (by linarith) rB'.1) (mul_pos hσ'0 rR'.1)
  have hr'1 : r' < 1 := by
    have : 0 < 1 - r' := by
      rw [hr'c1]; exact add_pos (mul_pos (by linarith) (by linarith [rB'.2.1])) (mul_pos hσ'0 (by linarith [rR'.2.1]))
    linarith
  -- the barycentric coordinates along the two chords
  have lbB : lb α β a b c u + xB.s * (lb α β a b c v - lb α β a b c u) = xB.t := by rw [← lb_lerp, ← tB]
  have lbR : lb α β a b c u + xR.s * (lb α β a b c v - lb α β a b c u) = xR.t := by rw [← lb_lerp, ← tR]
  have lcB : lc α β a b c u + xB.s * (lc α β a b c v - lc α β a b c u) = 0 := by rw [← lc_lerp]; exact cB
  have lcR : lc α β a b c u + xR.s * (lc α β a b c v - lc α β a b c u) = 1 - xR.t := by rw [← lc_lerp]; exact cR
  have laB : la α β a b c u + xB.s * (la α β a b c v - la α β a b c u) = 1 - xB.t := by rw [← la_lerp]; exact aB
  have laR : la α β a b c u + xR.s * (la α β a b c v - la α β a b c u) = 0 := by rw [← la_lerp]; exact aR
  have lbB' : lb α β a b c u' + xB'.s * (lb α β a b c v' - lb α β a b c u') = xB'.t := by rw [← lb_lerp, ← tB']
  have lbR' : lb α β a b c u' + xR'.s * (lb α β a b c v' - lb α β a b c u') = xR'.t := by rw [← lb_lerp, ← tR']
  have lcB' : lc α β a b c u' + xB'.s * (lc α β a b c v' - lc α β a b c u') = 0 := by rw [← lc_lerp]; exact cB'
  have lcR' : lc α β a b c u' + xR'.s * (lc α β a b c v' - lc α β a b c u') = 1 - xR'.t := by rw [← lc_lerp]; exact cR'
  have laB' : la α β a b c u' + xB'.s * (la α β a b c v' - la α β a b c u') = 1 - xB'.t := by rw [← la_lerp]; exact aB'
  have laR' : la α β a b c u' + xR'.s * (la α β a b c v' - la α β a b c u') = 0 := by rw [← la_lerp]; exact aR'
  have Lb : lb α β a b c (lerp3 u v r) = xB.t + σ * (xR.t - xB.t) := by
    rw [lb_lerp, hr]; linear_combination (1 - σ) * lbB + σ * lbR
  have Lc : lc α β a b c (lerp3 u v r) = σ * (1 - xR.t) := by
    rw [lc_lerp, hr]; linear_combination (1 - σ) * lcB + σ * lcR
  have La : la α β a b c (lerp3 u v r) = (1 - σ) * (1 - xB.t) := by
    rw [la_lerp, hr]; linear_combination (1 - σ) * laB + σ * laR
  have Lb' : lb α β a b c (lerp3 u' v' r') = xB'.t + σ' * (xR'.t - xB'.t) := by
    rw [lb_lerp, hr']; linear_combination (1 - σ') * lbB' + σ' * lbR'
  have Lc' : lc α β a b c (lerp3 u' v' r') = σ' * (1 - xR'.t) := by
    rw [lc_lerp, hr']; linear_combination (1 - σ') * lcB' + σ' * lcR'
  have hpt : prj α β (lerp3 u v r) = prj α β (lerp3 u' v' r') := by
    rw [recon hO (lerp3 u v r), recon hO (lerp3 u' v' r'), Lb, Lc, Lb', Lc', e1, e2]
  refine hNF r r' hr0 hr1 hr'0 hr'1 hpt ⟨?_, ?_, ?_⟩
  · rw [La]; exact mul_pos (by linarith) (by linarith [rB.2.2.2])
  · rw [Lb]
    have : xB.t + σ * (xR.t - xB.t) = (1 - σ) * xB.t + σ * xR.t := by ring
    rw [this]; exact add_pos (mul_pos (by linarith) rB.2.2.1) (mul_pos hσ0 rR.2.2.1)
  · rw [Lc]; exact mul_pos hσ0 (by linarith [rR.2.2.2])

theorem between_theta (s1 s2 s : ℚ) (h : min s1 s2 < s ∧ s < max s1 s2) :
    ∃ θ : ℚ, 0 < θ ∧ θ < 1 ∧ s = (1 - θ) * s1 + θ * s2 := by
  rcases lt_trichotomy s1 s2 with h1 | h1 | h1
  · rw [min_eq_left h1.le, max_eq_right h1.le] at h
    have hne : s2 - s1 ≠ 0 := sub_ne_zero.2 h1.ne'
    refine ⟨(s - s1) / (s2 - s1), div_pos (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_lt_one (by linarith)]; linarith
    · field_simp; ring
  · subst h1; rw [min_self, max_self] at h; linarith [h.1, h.2]
  · rw [min_eq_right h1.le, max_eq_left h1.le] at h
    have hne : s2 - s1 ≠ 0 := sub_ne_zero.2 h1.ne
    refine ⟨(s - s1) / (s2 - s1), div_pos_of_neg_of_neg (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_lt_one_of_neg (by linarith)]; linarith
    · field_simp; ring

/-- **W.**  No crossing of a passive strand with another edge lies between its two feet: such a point would be in the
    open triangle, on both edges. -/
theorem passive_gap (hO : Odet α β a b c ≠ 0) (u v : Pt) (xB xR : Xing)
    (hB : xing α β (u, v) (a, b) = some xB) (hR : xing α β (u, v) (c, b) = some xR)
    (f : Edge) (x : Xing) (hx : xing α β (u, v) f = some x)
    (hNF : NoShared α β a b c u v f.1 f.2) : ¬ (min xB.s xR.s < x.s ∧ x.s < max xB.s xR.s) := by
  intro hbt
  obtain ⟨sB, tB, aB, cB, rB⟩ := xing_B_data hO u v xB hB
  obtain ⟨sR, tR, cR, aR, rR⟩ := xing_R_data hO u v xR hR
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := between_theta xB.s xR.s x.s hbt
  have lbB : lb α β a b c u + xB.s * (lb α β a b c v - lb α β a b c u) = xB.t := by rw [← lb_lerp, ← tB]
  have lbR : lb α β a b c u + xR.s * (lb α β a b c v - lb α β a b c u) = xR.t := by rw [← lb_lerp, ← tR]
  have lcB : lc α β a b c u + xB.s * (lc α β a b c v - lc α β a b c u) = 0 := by rw [← lc_lerp]; exact cB
  have lcR : lc α β a b c u + xR.s * (lc α β a b c v - lc α β a b c u) = 1 - xR.t := by rw [← lc_lerp]; exact cR
  have laB : la α β a b c u + xB.s * (la α β a b c v - la α β a b c u) = 1 - xB.t := by rw [← la_lerp]; exact aB
  have laR : la α β a b c u + xR.s * (la α β a b c v - la α β a b c u) = 0 := by rw [← la_lerp]; exact aR
  have Lb : lb α β a b c (lerp3 u v x.s) = (1 - θ) * xB.t + θ * xR.t := by
    rw [lb_lerp, hθ]; linear_combination (1 - θ) * lbB + θ * lbR
  have Lc : lc α β a b c (lerp3 u v x.s) = θ * (1 - xR.t) := by
    rw [lc_lerp, hθ]; linear_combination (1 - θ) * lcB + θ * lcR
  have La : la α β a b c (lerp3 u v x.s) = (1 - θ) * (1 - xB.t) := by
    rw [la_lerp, hθ]; linear_combination (1 - θ) * laB + θ * laR
  obtain ⟨_, _, hxs⟩ := xing_params α β (u, v) f x hx
  have hpt := xing_point α β (u, v) f x hx
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  refine hNF x.s x.t hxs.1 hxs.2.1 hxs.2.2.1 hxs.2.2.2 hpt ⟨?_, ?_, ?_⟩
  · rw [La]; exact mul_pos (by linarith) (by linarith [rB.2.2.2])
  · rw [Lb]; exact add_pos (mul_pos (by linarith) rB.2.2.1) (mul_pos hθ0 rR.2.2.1)
  · rw [Lc]; exact mul_pos hθ0 (by linarith [rR.2.2.2])

end order

end Lean42
