/-
  Lean42.Order2 -- order of the feet of a crosser and of a passive chord (DELTA_TO_R.md, 2.5, lemma O2).
-/
import Lean42.Arc2
import Lean42.Order

namespace Lean42

section order2
variable {α β : ℚ} {a b c : Pt}

/-- **O2 (crosser to `B`).**  A strand that crosses `L` and `B` has its foot on `B` nearer to `a` than every passive chord
    (otherwise the two meet in the open triangle). -/
theorem crosser_first_B (hO : Odet α β a b c ≠ 0) (u v u' v' : Pt)
    (xB xL xB' xR' : Xing)
    (hB : xing α β (u, v) (a, b) = some xB) (hL : xing α β (u, v) (a, c) = some xL)
    (hB' : xing α β (u', v') (a, b) = some xB') (hR' : xing α β (u', v') (c, b) = some xR')
    (hNF : NoShared α β a b c u v u' v') (hne : xB.t ≠ xB'.t) : xB.t < xB'.t := by
  obtain ⟨sB, tB, aB, cB, rB⟩ := xing_B_data hO u v xB hB
  obtain ⟨sL, tL, aL, bL, rL⟩ := xing_L_data hO u v xL hL
  obtain ⟨sB', tB', aB', cB', rB'⟩ := xing_B_data hO u' v' xB' hB'
  obtain ⟨sR', tR', cR', aR', rR'⟩ := xing_R_data hO u' v' xR' hR'
  by_contra hcon
  push_neg at hcon
  have hlt : xB'.t < xB.t := lt_of_le_of_ne hcon (Ne.symm hne)
  obtain ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩ := chords_meet_LB xL.t xB.t xB'.t xR'.t ⟨rL.2.2.1, rL.2.2.2⟩
    ⟨rB.2.2.1, rB.2.2.2⟩ ⟨rB'.2.2.1, rB'.2.2.2⟩ ⟨rR'.2.2.1, rR'.2.2.2⟩ hlt
  set r := (1 - τ) * xL.s + τ * xB.s with hr
  set r' := (1 - σ) * xB'.s + σ * xR'.s with hr'
  have hr0 : 0 < r := add_pos (mul_pos (by linarith) rL.1) (mul_pos hτ0 rB.1)
  have hr1 : r < 1 := by
    have : 0 < 1 - r := by
      have : 1 - r = (1 - τ) * (1 - xL.s) + τ * (1 - xB.s) := by rw [hr]; ring
      rw [this]; exact add_pos (mul_pos (by linarith) (by linarith [rL.2.1])) (mul_pos hτ0 (by linarith [rB.2.1]))
    linarith
  have hr'0 : 0 < r' := add_pos (mul_pos (by linarith) rB'.1) (mul_pos hσ0 rR'.1)
  have hr'1 : r' < 1 := by
    have : 0 < 1 - r' := by
      have : 1 - r' = (1 - σ) * (1 - xB'.s) + σ * (1 - xR'.s) := by rw [hr']; ring
      rw [this]; exact add_pos (mul_pos (by linarith) (by linarith [rB'.2.1])) (mul_pos hσ0 (by linarith [rR'.2.1]))
    linarith
  -- barycentric coordinates along the two chords
  have lbL : lb α β a b c u + xL.s * (lb α β a b c v - lb α β a b c u) = 0 := by rw [← lb_lerp]; exact bL
  have lbB : lb α β a b c u + xB.s * (lb α β a b c v - lb α β a b c u) = xB.t := by rw [← lb_lerp, ← tB]
  have lcL : lc α β a b c u + xL.s * (lc α β a b c v - lc α β a b c u) = xL.t := by rw [← lc_lerp, ← tL]
  have lcB : lc α β a b c u + xB.s * (lc α β a b c v - lc α β a b c u) = 0 := by rw [← lc_lerp]; exact cB
  have laL : la α β a b c u + xL.s * (la α β a b c v - la α β a b c u) = 1 - xL.t := by rw [← la_lerp]; exact aL
  have laB : la α β a b c u + xB.s * (la α β a b c v - la α β a b c u) = 1 - xB.t := by rw [← la_lerp]; exact aB
  have lbB' : lb α β a b c u' + xB'.s * (lb α β a b c v' - lb α β a b c u') = xB'.t := by rw [← lb_lerp, ← tB']
  have lbR' : lb α β a b c u' + xR'.s * (lb α β a b c v' - lb α β a b c u') = xR'.t := by rw [← lb_lerp, ← tR']
  have lcB' : lc α β a b c u' + xB'.s * (lc α β a b c v' - lc α β a b c u') = 0 := by rw [← lc_lerp]; exact cB'
  have lcR' : lc α β a b c u' + xR'.s * (lc α β a b c v' - lc α β a b c u') = 1 - xR'.t := by rw [← lc_lerp]; exact cR'
  have Lb : lb α β a b c (lerp3 u v r) = τ * xB.t := by
    rw [lb_lerp, hr]; linear_combination (1 - τ) * lbL + τ * lbB
  have Lc : lc α β a b c (lerp3 u v r) = (1 - τ) * xL.t := by
    rw [lc_lerp, hr]; linear_combination (1 - τ) * lcL + τ * lcB
  have La : la α β a b c (lerp3 u v r) = (1 - τ) * (1 - xL.t) + τ * (1 - xB.t) := by
    rw [la_lerp, hr]; linear_combination (1 - τ) * laL + τ * laB
  have Lb' : lb α β a b c (lerp3 u' v' r') = xB'.t + σ * (xR'.t - xB'.t) := by
    rw [lb_lerp, hr']; linear_combination (1 - σ) * lbB' + σ * lbR'
  have Lc' : lc α β a b c (lerp3 u' v' r') = σ * (1 - xR'.t) := by
    rw [lc_lerp, hr']; linear_combination (1 - σ) * lcB' + σ * lcR'
  have hpt : prj α β (lerp3 u v r) = prj α β (lerp3 u' v' r') := by
    rw [recon hO (lerp3 u v r), recon hO (lerp3 u' v' r'), Lb, Lc, Lb', Lc', e1, e2]
  refine hNF r r' hr0 hr1 hr'0 hr'1 hpt ⟨?_, ?_, ?_⟩
  · rw [La]
    exact add_pos (mul_pos (by linarith) (by linarith [rL.2.2.2])) (mul_pos hτ0 (by linarith [rB.2.2.2]))
  · rw [Lb]; exact mul_pos hτ0 rB.2.2.1
  · rw [Lc]; exact mul_pos (by linarith) rL.2.2.1

/-- **O2 (crosser to `R`).**  A strand that crosses `L` and `R` has its foot on `R` nearer to `c` than every passive chord. -/
theorem crosser_first_R (hO : Odet α β a b c ≠ 0) (u v u' v' : Pt)
    (xL xR xB' xR' : Xing)
    (hL : xing α β (u, v) (a, c) = some xL) (hR : xing α β (u, v) (c, b) = some xR)
    (hB' : xing α β (u', v') (a, b) = some xB') (hR' : xing α β (u', v') (c, b) = some xR')
    (hNF : NoShared α β a b c u v u' v') (hne : xR.t ≠ xR'.t) : xR.t < xR'.t := by
  obtain ⟨sL, tL, aL, bL, rL⟩ := xing_L_data hO u v xL hL
  obtain ⟨sR, tR, cR, aR, rR⟩ := xing_R_data hO u v xR hR
  obtain ⟨sB', tB', aB', cB', rB'⟩ := xing_B_data hO u' v' xB' hB'
  obtain ⟨sR', tR', cR', aR', rR'⟩ := xing_R_data hO u' v' xR' hR'
  by_contra hcon
  push_neg at hcon
  have hlt : xR'.t < xR.t := lt_of_le_of_ne hcon (Ne.symm hne)
  obtain ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩ := chords_meet_LR xL.t xR.t xB'.t xR'.t ⟨rL.2.2.1, rL.2.2.2⟩
    ⟨rR.2.2.1, rR.2.2.2⟩ ⟨rB'.2.2.1, rB'.2.2.2⟩ ⟨rR'.2.2.1, rR'.2.2.2⟩ hlt
  set r := (1 - τ) * xL.s + τ * xR.s with hr
  set r' := (1 - σ) * xB'.s + σ * xR'.s with hr'
  have hr0 : 0 < r := add_pos (mul_pos (by linarith) rL.1) (mul_pos hτ0 rR.1)
  have hr1 : r < 1 := by
    have : 0 < 1 - r := by
      have : 1 - r = (1 - τ) * (1 - xL.s) + τ * (1 - xR.s) := by rw [hr]; ring
      rw [this]; exact add_pos (mul_pos (by linarith) (by linarith [rL.2.1])) (mul_pos hτ0 (by linarith [rR.2.1]))
    linarith
  have hr'0 : 0 < r' := add_pos (mul_pos (by linarith) rB'.1) (mul_pos hσ0 rR'.1)
  have hr'1 : r' < 1 := by
    have : 0 < 1 - r' := by
      have : 1 - r' = (1 - σ) * (1 - xB'.s) + σ * (1 - xR'.s) := by rw [hr']; ring
      rw [this]; exact add_pos (mul_pos (by linarith) (by linarith [rB'.2.1])) (mul_pos hσ0 (by linarith [rR'.2.1]))
    linarith
  have lbL : lb α β a b c u + xL.s * (lb α β a b c v - lb α β a b c u) = 0 := by rw [← lb_lerp]; exact bL
  have lbR : lb α β a b c u + xR.s * (lb α β a b c v - lb α β a b c u) = xR.t := by rw [← lb_lerp, ← tR]
  have lcL : lc α β a b c u + xL.s * (lc α β a b c v - lc α β a b c u) = xL.t := by rw [← lc_lerp, ← tL]
  have lcR : lc α β a b c u + xR.s * (lc α β a b c v - lc α β a b c u) = 1 - xR.t := by rw [← lc_lerp]; exact cR
  have laL : la α β a b c u + xL.s * (la α β a b c v - la α β a b c u) = 1 - xL.t := by rw [← la_lerp]; exact aL
  have laR : la α β a b c u + xR.s * (la α β a b c v - la α β a b c u) = 0 := by rw [← la_lerp]; exact aR
  have lbB' : lb α β a b c u' + xB'.s * (lb α β a b c v' - lb α β a b c u') = xB'.t := by rw [← lb_lerp, ← tB']
  have lbR' : lb α β a b c u' + xR'.s * (lb α β a b c v' - lb α β a b c u') = xR'.t := by rw [← lb_lerp, ← tR']
  have lcB' : lc α β a b c u' + xB'.s * (lc α β a b c v' - lc α β a b c u') = 0 := by rw [← lc_lerp]; exact cB'
  have lcR' : lc α β a b c u' + xR'.s * (lc α β a b c v' - lc α β a b c u') = 1 - xR'.t := by rw [← lc_lerp]; exact cR'
  have Lb : lb α β a b c (lerp3 u v r) = τ * xR.t := by
    rw [lb_lerp, hr]; linear_combination (1 - τ) * lbL + τ * lbR
  have Lc : lc α β a b c (lerp3 u v r) = (1 - τ) * xL.t + τ * (1 - xR.t) := by
    rw [lc_lerp, hr]; linear_combination (1 - τ) * lcL + τ * lcR
  have La : la α β a b c (lerp3 u v r) = (1 - τ) * (1 - xL.t) := by
    rw [la_lerp, hr]; linear_combination (1 - τ) * laL + τ * laR
  have Lb' : lb α β a b c (lerp3 u' v' r') = xB'.t + σ * (xR'.t - xB'.t) := by
    rw [lb_lerp, hr']; linear_combination (1 - σ) * lbB' + σ * lbR'
  have Lc' : lc α β a b c (lerp3 u' v' r') = σ * (1 - xR'.t) := by
    rw [lc_lerp, hr']; linear_combination (1 - σ) * lcB' + σ * lcR'
  have hpt : prj α β (lerp3 u v r) = prj α β (lerp3 u' v' r') := by
    rw [recon hO (lerp3 u v r), recon hO (lerp3 u' v' r'), Lb, Lc, Lb', Lc', e1, e2]
  refine hNF r r' hr0 hr1 hr'0 hr'1 hpt ⟨?_, ?_, ?_⟩
  · rw [La]; exact mul_pos (by linarith) (by linarith [rL.2.2.2])
  · rw [Lb]; exact mul_pos hτ0 rR.2.2.1
  · rw [Lc]
    exact add_pos (mul_pos (by linarith) rL.2.2.1) (mul_pos hτ0 (by linarith [rR.2.2.2]))

/-- **O2 (corner strand).**  A strand that ends at the corner `a` and crosses `R` has its foot on `R` nearer to `c` than
    every passive chord. -/
theorem corner_first_R (hO : Odet α β a b c ≠ 0) (u v u' v' : Pt) (hv : v = a)
    (xR xB' xR' : Xing)
    (hR : xing α β (u, v) (c, b) = some xR)
    (hB' : xing α β (u', v') (a, b) = some xB') (hR' : xing α β (u', v') (c, b) = some xR')
    (hNF : NoShared α β a b c u v u' v') (hne : xR.t ≠ xR'.t) : xR.t < xR'.t := by
  obtain ⟨sR, tR, cR, aR, rR⟩ := xing_R_data hO u v xR hR
  obtain ⟨sB', tB', aB', cB', rB'⟩ := xing_B_data hO u' v' xB' hB'
  obtain ⟨sR', tR', cR', aR', rR'⟩ := xing_R_data hO u' v' xR' hR'
  by_contra hcon
  push_neg at hcon
  have hlt : xR'.t < xR.t := lt_of_le_of_ne hcon (Ne.symm hne)
  obtain ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩ := chords_meet_corner xB'.t xR.t xR'.t ⟨rR.2.2.1, rR.2.2.2⟩
    ⟨rB'.2.2.1, rB'.2.2.2⟩ ⟨rR'.2.2.1, rR'.2.2.2⟩ hlt
  set r := (1 - τ) * 1 + τ * xR.s with hr
  set r' := (1 - σ) * xB'.s + σ * xR'.s with hr'
  have hr0 : 0 < r := by
    have : r = (1 - τ) + τ * xR.s := by rw [hr]; ring
    rw [this]; exact add_pos (by linarith) (mul_pos hτ0 rR.1)
  have hr1 : r < 1 := by
    have : 1 - r = τ * (1 - xR.s) := by rw [hr]; ring
    have : 0 < 1 - r := by rw [this]; exact mul_pos hτ0 (by linarith [rR.2.1])
    linarith
  have hr'0 : 0 < r' := add_pos (mul_pos (by linarith) rB'.1) (mul_pos hσ0 rR'.1)
  have hr'1 : r' < 1 := by
    have : 0 < 1 - r' := by
      have : 1 - r' = (1 - σ) * (1 - xB'.s) + σ * (1 - xR'.s) := by rw [hr']; ring
      rw [this]; exact add_pos (mul_pos (by linarith) (by linarith [rB'.2.1])) (mul_pos hσ0 (by linarith [rR'.2.1]))
    linarith
  have hlbv : lb α β a b c v = 0 := by rw [hv]; exact lb_a
  have hlcv : lc α β a b c v = 0 := by rw [hv]; exact lc_a
  have hlav : la α β a b c v = 1 := by rw [hv]; exact la_a
  have lbR : lb α β a b c u + xR.s * (lb α β a b c v - lb α β a b c u) = xR.t := by rw [← lb_lerp, ← tR]
  have lcR : lc α β a b c u + xR.s * (lc α β a b c v - lc α β a b c u) = 1 - xR.t := by rw [← lc_lerp]; exact cR
  have laR : la α β a b c u + xR.s * (la α β a b c v - la α β a b c u) = 0 := by rw [← la_lerp]; exact aR
  have lbB' : lb α β a b c u' + xB'.s * (lb α β a b c v' - lb α β a b c u') = xB'.t := by rw [← lb_lerp, ← tB']
  have lbR' : lb α β a b c u' + xR'.s * (lb α β a b c v' - lb α β a b c u') = xR'.t := by rw [← lb_lerp, ← tR']
  have lcB' : lc α β a b c u' + xB'.s * (lc α β a b c v' - lc α β a b c u') = 0 := by rw [← lc_lerp]; exact cB'
  have lcR' : lc α β a b c u' + xR'.s * (lc α β a b c v' - lc α β a b c u') = 1 - xR'.t := by rw [← lc_lerp]; exact cR'
  have Lb : lb α β a b c (lerp3 u v r) = τ * xR.t := by
    rw [lb_lerp, hr]; rw [hlbv] at lbR ⊢; linear_combination τ * lbR
  have Lc : lc α β a b c (lerp3 u v r) = τ * (1 - xR.t) := by
    rw [lc_lerp, hr]; rw [hlcv] at lcR ⊢; linear_combination τ * lcR
  have La : la α β a b c (lerp3 u v r) = 1 - τ := by
    rw [la_lerp, hr]; rw [hlav] at laR ⊢; linear_combination τ * laR
  have Lb' : lb α β a b c (lerp3 u' v' r') = xB'.t + σ * (xR'.t - xB'.t) := by
    rw [lb_lerp, hr']; linear_combination (1 - σ) * lbB' + σ * lbR'
  have Lc' : lc α β a b c (lerp3 u' v' r') = σ * (1 - xR'.t) := by
    rw [lc_lerp, hr']; linear_combination (1 - σ) * lcB' + σ * lcR'
  have hpt : prj α β (lerp3 u v r) = prj α β (lerp3 u' v' r') := by
    rw [recon hO (lerp3 u v r), recon hO (lerp3 u' v' r'), Lb, Lc, Lb', Lc', e1, e2]
  refine hNF r r' hr0 hr1 hr'0 hr'1 hpt ⟨?_, ?_, ?_⟩
  · rw [La]; linarith
  · rw [Lb]; exact mul_pos hτ0 rR.2.2.1
  · rw [Lc]; exact mul_pos hτ0 (by linarith [rR.2.2.2])

end order2

end Lean42
