/-
  Lean42.Hairpin -- no foot of a passive chord lies between the two feet of a hairpin (DELTA_TO_R.md, 2.5, O2a).

  A hairpin is a vertex `V` inside the fan triangle whose two arms cross the same side (`B` in the step FBB, `R` in the step
  FRR).  A passive chord whose foot lies between the two feet of the hairpin would have to leave the region cut off by the
  hairpin: it would meet an arm in the open triangle, or pass through `V`.  The general statement `pieces_contra`: a chord
  whose line function has opposite signs at the feet of two arms at `V` meets one of the arms, or `V`.
-/
import Lean42.Arm

namespace Lean42

/-- **Two pieces meet a chord.**  In the coordinates `(lb, lc)`, a chord from `(β, 0)` to `(ρ, 1 - ρ)` and the two pieces
    `p → V` and `V → q` (with `p`, `q` in the closed triangle and `V` in the open triangle), where the line function of the
    chord has opposite signs at `p` and `q`, meet strictly before `V`, strictly after `V`, or at `V`. -/
theorem pieces_meet (β ρ p1 p2 q1 q2 vb vc : ℚ) (hβ : 0 < β ∧ β < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hp2 : 0 ≤ p2) (hpa : 0 ≤ 1 - p1 - p2) (hq2 : 0 ≤ q2) (hqa : 0 ≤ 1 - q1 - q2)
    (hvc : 0 < vc) (hva : 0 < 1 - vb - vc)
    (h : ((ρ - β) * p2 - (1 - ρ) * (p1 - β)) * ((ρ - β) * q2 - (1 - ρ) * (q1 - β)) < 0) :
    (∃ σ τ : ℚ, 0 < σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧
      β + σ * (ρ - β) = p1 + τ * (vb - p1) ∧ σ * (1 - ρ) = p2 + τ * (vc - p2)) ∨
    (∃ σ τ : ℚ, 0 < σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧
      β + σ * (ρ - β) = vb + τ * (q1 - vb) ∧ σ * (1 - ρ) = vc + τ * (q2 - vc)) ∨
    (∃ σ : ℚ, 0 < σ ∧ σ < 1 ∧ β + σ * (ρ - β) = vb ∧ σ * (1 - ρ) = vc) := by
  set lp := (ρ - β) * p2 - (1 - ρ) * (p1 - β) with hlp
  set lq := (ρ - β) * q2 - (1 - ρ) * (q1 - β) with hlq
  set lv := (ρ - β) * vc - (1 - ρ) * (vb - β) with hlv
  clear_value lp lq lv
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1β : 0 < 1 - β := by linarith
  have onchord : ∀ x y : ℚ, 0 < y → 0 < 1 - x - y → (ρ - β) * y - (1 - ρ) * (x - β) = 0 →
      ∃ σ : ℚ, 0 < σ ∧ σ < 1 ∧ β + σ * (ρ - β) = x ∧ σ * (1 - ρ) = y := by
    intro x y hy ha hl
    refine ⟨y / (1 - ρ), div_pos hy h1ρ, ?_, ?_, ?_⟩
    · have hx : x = β + y / (1 - ρ) * (ρ - β) := by field_simp; linarith
      have : 1 - x - y = (1 - β) * (1 - y / (1 - ρ)) := by rw [hx]; field_simp; ring
      rw [this] at ha
      have := (pos_iff_of_mul_pos (by linarith : (0 : ℚ) < (1 - β) * (1 - y / (1 - ρ)))).1 h1β
      linarith
    · field_simp; linarith
    · field_simp
  rcases lt_trichotomy (lp * lv) 0 with hpv | hpv | hpv
  · left
    obtain ⟨τ, hτ0, hτ1, hτ⟩ := aff_root lp lv hpv
    obtain ⟨σ, hσ0, hσ1, e1, e2⟩ := onchord (p1 + τ * (vb - p1)) (p2 + τ * (vc - p2))
      (by
        have : p2 + τ * (vc - p2) = (1 - τ) * p2 + τ * vc := by ring
        rw [this]; exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hp2) (mul_pos hτ0 hvc))
      (by
        have : 1 - (p1 + τ * (vb - p1)) - (p2 + τ * (vc - p2)) = (1 - τ) * (1 - p1 - p2) + τ * (1 - vb - vc) := by ring
        rw [this]; exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hpa) (mul_pos hτ0 hva))
      (by rw [hlp, hlv] at hτ; linear_combination hτ)
    exact ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩
  · have hlp0 : lp ≠ 0 := by intro h0; rw [h0] at h; simp at h
    have hv0 : lv = 0 := by
      rcases mul_eq_zero.1 hpv with h0 | h0
      · exact absurd h0 hlp0
      · exact h0
    right; right
    exact onchord vb vc hvc hva (by rw [hlv] at hv0; linarith)
  · right; left
    have hvq : lv * lq < 0 := by
      have hlp0 : lp ≠ 0 := by intro h0; rw [h0] at hpv; simp at hpv
      have hsq : 0 < lp ^ 2 := by positivity
      have e : (lp * lv) * (lp * lq) = lp ^ 2 * (lv * lq) := by ring
      have : lp ^ 2 * (lv * lq) < 0 := e ▸ mul_neg_of_pos_of_neg hpv h
      exact neg_of_mul_neg_right this hsq.le
    obtain ⟨τ, hτ0, hτ1, hτ⟩ := aff_root lv lq hvq
    obtain ⟨σ, hσ0, hσ1, e1, e2⟩ := onchord (vb + τ * (q1 - vb)) (vc + τ * (q2 - vc))
      (by
        have : vc + τ * (q2 - vc) = (1 - τ) * vc + τ * q2 := by ring
        rw [this]; exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hτ1) hvc) (mul_nonneg hτ0.le hq2))
      (by
        have : 1 - (vb + τ * (q1 - vb)) - (vc + τ * (q2 - vc)) = (1 - τ) * (1 - vb - vc) + τ * (1 - q1 - q2) := by ring
        rw [this]; exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hτ1) hva) (mul_nonneg hτ0.le hqa))
      (by rw [hlv, hlq] at hτ; linear_combination hτ)
    exact ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩

theorem comb_unit' {s0 sv τ : ℚ} (hs0 : 0 < s0 ∧ s0 < 1) (hsv : 0 ≤ sv ∧ sv ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    0 < (1 - τ) * s0 + τ * sv ∧ (1 - τ) * s0 + τ * sv < 1 := by
  constructor
  · nlinarith [mul_pos (sub_pos.2 hτ1) hs0.1, mul_nonneg hτ0.le hsv.1]
  · nlinarith [mul_pos (sub_pos.2 hτ1) (sub_pos.2 hs0.2), mul_nonneg hτ0.le (sub_nonneg.2 hsv.2)]

theorem comb_armPar' {s0 sv τ : ℚ} (hs0 : 0 < s0 ∧ s0 < 1) (hsv : 0 ≤ sv ∧ sv ≤ 1) (hne : sv ≠ s0) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) : ArmPar s0 sv ((1 - τ) * s0 + τ * sv) := by
  rcases lt_or_gt_of_ne hne with h | h
  · right; constructor <;> nlinarith [mul_pos hτ0 (sub_pos.2 h), mul_pos (sub_pos.2 hτ1) (sub_pos.2 h)]
  · left; constructor <;> nlinarith [mul_pos hτ0 (sub_pos.2 h), mul_pos (sub_pos.2 hτ1) (sub_pos.2 h)]

section pieces
variable {α β : ℚ} {a b c : Pt}

/-- the line function of the chord with feet `tB` on `B` and `tR` on `R`, in the coordinates of the triangle -/
def lineF (α β : ℚ) (a b c : Pt) (tB tR : ℚ) (x : Pt) : ℚ :=
  (tR - tB) * lc α β a b c x - (1 - tR) * (lb α β a b c x - tB)

/-- **O2.**  A passive chord whose line function has opposite signs at the feet of the two arms at an interior vertex
    `V` meets an arm in the open triangle, or passes through `V`. -/
theorem pieces_contra (hO : Odet α β a b c ≠ 0) (u v : Pt) (xB xR : Xing)
    (hB : xing α β (u, v) (a, b) = some xB) (hR : xing α β (u, v) (c, b) = some xR)
    (i : Fin 3) (u1 v1 : Pt) (y1 : Xing) (hy1 : xing α β (u1, v1) (sideE a b c i) = some y1) (s1 : ℚ) (hs1 : 0 ≤ s1 ∧ s1 ≤ 1)
    (j : Fin 3) (u2 v2 : Pt) (y2 : Xing) (hy2 : xing α β (u2, v2) (sideE a b c j) = some y2) (s2 : ℚ) (hs2 : 0 ≤ s2 ∧ s2 ≤ 1)
    (V : Pt) (hV1 : prj α β (lerp3 u1 v1 s1) = prj α β V) (hV2 : prj α β (lerp3 u2 v2 s2) = prj α β V)
    (hV : ∀ k : Fin 3, 0 < cd α β a b c k V)
    (hNF1 : NoShared α β a b c u v u1 v1) (hNF2 : NoShared α β a b c u v u2 v2)
    (hvx : ∀ r : ℚ, 0 < r → r < 1 → prj α β (lerp3 u v r) ≠ prj α β V)
    (hl : lineF α β a b c xB.t xR.t (lerp3 u1 v1 y1.s) * lineF α β a b c xB.t xR.t (lerp3 u2 v2 y2.s) < 0) : False := by
  obtain ⟨sB, tB, aB, cB, rB⟩ := xing_B_data hO u v xB hB
  obtain ⟨sR, tR, cR, aR, rR⟩ := xing_R_data hO u v xR hR
  obtain ⟨_, z1, p1, _, r1⟩ := xing_side hO i u1 v1 y1 hy1
  obtain ⟨_, z2, p2, _, r2⟩ := xing_side hO j u2 v2 y2 hy2
  have nn1 : ∀ k : Fin 3, 0 ≤ cd α β a b c k (lerp3 u1 v1 y1.s) := by
    intro k; by_cases hk : k = i
    · rw [hk, z1]
    · exact (p1 k hk).le
  have nn2 : ∀ k : Fin 3, 0 ≤ cd α β a b c k (lerp3 u2 v2 y2.s) := by
    intro k; by_cases hk : k = j
    · rw [hk, z2]
    · exact (p2 k hk).le
  have hVa : 0 < 1 - lb α β a b c V - lc α β a b c V := hV 0
  have hne1 : s1 ≠ y1.s := by
    intro h; have := hV i; rw [← cd_prj i _ _ hV1, h, z1] at this; exact lt_irrefl _ this
  have hne2 : s2 ≠ y2.s := by
    intro h; have := hV j; rw [← cd_prj j _ _ hV2, h, z2] at this; exact lt_irrefl _ this
  obtain h | h | h := pieces_meet xB.t xR.t (lb α β a b c (lerp3 u1 v1 y1.s)) (lc α β a b c (lerp3 u1 v1 y1.s))
    (lb α β a b c (lerp3 u2 v2 y2.s)) (lc α β a b c (lerp3 u2 v2 y2.s)) (lb α β a b c V) (lc α β a b c V)
    ⟨rB.2.2.1, rB.2.2.2⟩ ⟨rR.2.2.1, rR.2.2.2⟩ (nn1 2) (nn1 0) (nn2 2) (nn2 0) (hV 2) hVa hl
  · obtain ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩ := h
    obtain ⟨r, hr⟩ : ∃ r : ℚ, r = (1 - σ) * xB.s + σ * xR.s := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : ℚ, q = (1 - τ) * y1.s + τ * s1 := ⟨_, rfl⟩
    have hrU : 0 < r ∧ r < 1 := hr ▸ comb_strict ⟨rB.1, rB.2.1⟩ ⟨rR.1, rR.2.1⟩ hσ0 hσ1
    have hqU : 0 < q ∧ q < 1 := hq ▸ comb_unit' ⟨r1.1, r1.2.1⟩ hs1 hτ0 hτ1
    have Lb : lb α β a b c (lerp3 u v r) = lb α β a b c (lerp3 u1 v1 q) := by
      rw [hr, hq, lb_comb, lb_comb, lb_prj _ _ hV1, ← tB, ← tR]; linear_combination e1
    have Lc : lc α β a b c (lerp3 u v r) = lc α β a b c (lerp3 u1 v1 q) := by
      rw [hr, hq, lc_comb, lc_comb, lc_prj _ _ hV1, cB, cR]; linear_combination e2
    have hpt := prj_of_lb_lc hO _ _ Lb Lc
    have hop := arm_open hO i u1 v1 y1 hy1 s1 (fun k => by rw [cd_prj k _ _ hV1]; exact hV k) q (hq ▸ comb_armPar' ⟨r1.1, r1.2.1⟩ hs1 hne1 hτ0 hτ1)
    have ht := fun k => cd_prj (α := α) (β := β) (a := a) (b := b) (c := c) k _ _ hpt
    exact hNF1 r q hrU.1 hrU.2 hqU.1 hqU.2 hpt ⟨by rw [show la α β a b c (lerp3 u v r) = cd α β a b c 0 (lerp3 u v r) from rfl, ht 0]; exact hop 0,
      by rw [show lb α β a b c (lerp3 u v r) = cd α β a b c 1 (lerp3 u v r) from rfl, ht 1]; exact hop 1,
      by rw [show lc α β a b c (lerp3 u v r) = cd α β a b c 2 (lerp3 u v r) from rfl, ht 2]; exact hop 2⟩
  · obtain ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩ := h
    obtain ⟨r, hr⟩ : ∃ r : ℚ, r = (1 - σ) * xB.s + σ * xR.s := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : ℚ, q = (1 - (1 - τ)) * y2.s + (1 - τ) * s2 := ⟨_, rfl⟩
    have hrU : 0 < r ∧ r < 1 := hr ▸ comb_strict ⟨rB.1, rB.2.1⟩ ⟨rR.1, rR.2.1⟩ hσ0 hσ1
    have hτ0' : 0 < 1 - τ := by linarith
    have hτ1' : 1 - τ < 1 := by linarith
    have hqU : 0 < q ∧ q < 1 := hq ▸ comb_unit' ⟨r2.1, r2.2.1⟩ hs2 hτ0' hτ1'
    have Lb : lb α β a b c (lerp3 u v r) = lb α β a b c (lerp3 u2 v2 q) := by
      rw [hr, hq, lb_comb, lb_comb, lb_prj _ _ hV2, ← tB, ← tR]; linear_combination e1
    have Lc : lc α β a b c (lerp3 u v r) = lc α β a b c (lerp3 u2 v2 q) := by
      rw [hr, hq, lc_comb, lc_comb, lc_prj _ _ hV2, cB, cR]; linear_combination e2
    have hpt := prj_of_lb_lc hO _ _ Lb Lc
    have hop := arm_open hO j u2 v2 y2 hy2 s2 (fun k => by rw [cd_prj k _ _ hV2]; exact hV k) q (hq ▸ comb_armPar' ⟨r2.1, r2.2.1⟩ hs2 hne2 hτ0' hτ1')
    have ht := fun k => cd_prj (α := α) (β := β) (a := a) (b := b) (c := c) k _ _ hpt
    exact hNF2 r q hrU.1 hrU.2 hqU.1 hqU.2 hpt ⟨by rw [show la α β a b c (lerp3 u v r) = cd α β a b c 0 (lerp3 u v r) from rfl, ht 0]; exact hop 0,
      by rw [show lb α β a b c (lerp3 u v r) = cd α β a b c 1 (lerp3 u v r) from rfl, ht 1]; exact hop 1,
      by rw [show lc α β a b c (lerp3 u v r) = cd α β a b c 2 (lerp3 u v r) from rfl, ht 2]; exact hop 2⟩
  · obtain ⟨σ, hσ0, hσ1, e1, e2⟩ := h
    obtain ⟨r, hr⟩ : ∃ r : ℚ, r = (1 - σ) * xB.s + σ * xR.s := ⟨_, rfl⟩
    have hrU : 0 < r ∧ r < 1 := hr ▸ comb_strict ⟨rB.1, rB.2.1⟩ ⟨rR.1, rR.2.1⟩ hσ0 hσ1
    have Lb : lb α β a b c (lerp3 u v r) = lb α β a b c V := by
      rw [hr, lb_comb, ← tB, ← tR]; linear_combination e1
    have Lc : lc α β a b c (lerp3 u v r) = lc α β a b c V := by
      rw [hr, lc_comb, cB, cR]; linear_combination e2
    exact hvx r hrU.1 hrU.2 (prj_of_lb_lc hO _ _ Lb Lc)

/-- the line function at a foot on `B` -/
theorem lineF_B (hO : Odet α β a b c ≠ 0) (tB tR : ℚ) (u v : Pt) (y : Xing) (hy : xing α β (u, v) (a, b) = some y) :
    lineF α β a b c tB tR (lerp3 u v y.s) = -(1 - tR) * (y.t - tB) := by
  obtain ⟨_, t1, _, c1, _⟩ := xing_B_data hO u v y hy
  unfold lineF; rw [c1, ← t1]; ring

/-- the line function at a foot on `R` -/
theorem lineF_R (hO : Odet α β a b c ≠ 0) (tB tR : ℚ) (u v : Pt) (y : Xing) (hy : xing α β (u, v) (c, b) = some y) :
    lineF α β a b c tB tR (lerp3 u v y.s) = (tR - y.t) * (1 - tB) := by
  obtain ⟨_, t1, c1, _, _⟩ := xing_R_data hO u v y hy
  unfold lineF; rw [c1, ← t1]; ring

end pieces

end Lean42
