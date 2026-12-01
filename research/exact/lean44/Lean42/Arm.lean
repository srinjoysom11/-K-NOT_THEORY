/-
  Lean42.Arm -- a vertex `V` of the knot drawn inside the fan triangle (DELTA_TO_R.md, section 3, cases FBR, FBB, FRR).

  The two edges at `V` (the *arms*) each cross one side of the triangle.  The piece of an arm between its foot on the side
  and `V` lies in the open triangle (`arm_open`), so no other crossing of the arm lies there (`arm_gap`).  The two crossings
  of the arms with the sides have the same over/under bit (Lemma H: both arms are on the side of `V` of the plane of the
  Delta-triangle), and their signs are equal iff exactly one of the two sides is the old side `B` (`arm_pair`).  A passive
  chord meets the sides `B` and `R` in the same order as the bent chord formed by two arms that cross `B` and `R`
  (`bent_order`): otherwise the chord would meet one of the arms in the open triangle or pass through `V`.
-/
import Lean42.StepCLast

namespace Lean42

theorem lerp3_zero (x y : Pt) : lerp3 x y 0 = x := by unfold lerp3; simp
theorem lerp3_one (x y : Pt) : lerp3 x y 1 = y := by unfold lerp3; simp

/-- the root of an affine function between two points where it has opposite signs -/
theorem aff_root (l0 l1 : ℚ) (h : l0 * l1 < 0) :
    ∃ τ : ℚ, 0 < τ ∧ τ < 1 ∧ (1 - τ) * l0 + τ * l1 = 0 := by
  have hne : l0 - l1 ≠ 0 := by
    intro h0; have : l0 = l1 := by linarith
    rw [this] at h; nlinarith [sq_nonneg l1]
  refine ⟨l0 / (l0 - l1), ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne (show l0 ≠ 0 by rintro rfl; simp at h) with h0 | h0
    · have : 0 < l1 := by nlinarith
      exact div_pos_of_neg_of_neg h0 (by linarith)
    · have : l1 < 0 := by nlinarith
      exact div_pos h0 (by linarith)
  · rcases lt_or_gt_of_ne (show l0 ≠ 0 by rintro rfl; simp at h) with h0 | h0
    · have : 0 < l1 := by nlinarith
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · have : l1 < 0 := by nlinarith
      rw [div_lt_one (by linarith)]; linarith
  · field_simp; ring

/-- **Bent chords meet.**  In the coordinates `(lb, lc)` of the triangle, a chord from `(β, 0)` on `B` to `(ρ, 1 - ρ)` on `R`
    and a bent chord from `(β', 0)` through the interior point `(vb, vc)` to `(ρ', 1 - ρ')` with the opposite order of the
    feet meet: on the first piece (strictly before `V`), on the second piece (strictly after `V`), or at `V`. -/
theorem bent_meet (β ρ β' ρ' vb vc : ℚ) (hβ : 0 < β ∧ β < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hβ' : 0 < β' ∧ β' < 1) (hρ' : 0 < ρ' ∧ ρ' < 1) (hvb : 0 < vb) (hvc : 0 < vc) (hva : 0 < 1 - vb - vc)
    (h : (β - β') * (ρ - ρ') < 0) :
    (∃ σ τ : ℚ, 0 < σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧
      β + σ * (ρ - β) = β' + τ * (vb - β') ∧ σ * (1 - ρ) = τ * vc) ∨
    (∃ σ τ : ℚ, 0 < σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧
      β + σ * (ρ - β) = vb + τ * (ρ' - vb) ∧ σ * (1 - ρ) = vc + τ * (1 - ρ' - vc)) ∨
    (∃ σ : ℚ, 0 < σ ∧ σ < 1 ∧ β + σ * (ρ - β) = vb ∧ σ * (1 - ρ) = vc) := by
  -- the line function of the chord
  set lp := -(1 - ρ) * (β' - β) with hlp
  set lq := (ρ - ρ') * (1 - β) with hlq
  set lv := (ρ - β) * vc - (1 - ρ) * (vb - β) with hlv
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hpq : lp * lq < 0 := by
    have : lp * lq = (1 - ρ) * (1 - β) * ((β - β') * (ρ - ρ')) := by rw [hlp, hlq]; ring
    rw [this]; exact mul_neg_of_pos_of_neg (mul_pos h1ρ h1β) h
  -- a point `(x, y)` with `y > 0`, `1 - x - y > 0` on the line of the chord is on the open chord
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
  · -- the root is on the first piece
    left
    obtain ⟨τ, hτ0, hτ1, hτ⟩ := aff_root lp lv hpv
    obtain ⟨σ, hσ0, hσ1, e1, e2⟩ := onchord (β' + τ * (vb - β')) (τ * vc) (mul_pos hτ0 hvc)
      (by
        have : 1 - (β' + τ * (vb - β')) - τ * vc = (1 - τ) * (1 - β') + τ * (1 - vb - vc) := by ring
        rw [this]; exact add_pos (mul_pos (sub_pos.2 hτ1) (sub_pos.2 hβ'.2)) (mul_pos hτ0 hva))
      (by rw [hlp, hlv] at hτ; linear_combination hτ)
    exact ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩
  · -- `V` is on the line
    have hlp0 : lp ≠ 0 := by intro h0; rw [h0] at hpq; simp at hpq
    have hv0 : lv = 0 := by
      rcases mul_eq_zero.1 hpv with h0 | h0
      · exact absurd h0 hlp0
      · exact h0
    right; right
    exact onchord vb vc hvc hva (by rw [hlv] at hv0; linarith)
  · -- the root is on the second piece
    right; left
    have hvq : lv * lq < 0 := by
      have : (lp * lv) * (lp * lq) < 0 := mul_neg_of_pos_of_neg hpv hpq
      have : lp ^ 2 * (lv * lq) < 0 := by nlinarith
      by_contra hc; push_neg at hc
      nlinarith [sq_nonneg lp]
    obtain ⟨τ, hτ0, hτ1, hτ⟩ := aff_root lv lq hvq
    obtain ⟨σ, hσ0, hσ1, e1, e2⟩ := onchord (vb + τ * (ρ' - vb)) (vc + τ * (1 - ρ' - vc))
      (by
        have : vc + τ * (1 - ρ' - vc) = (1 - τ) * vc + τ * (1 - ρ') := by ring
        rw [this]; exact add_pos (mul_pos (sub_pos.2 hτ1) hvc) (mul_pos hτ0 (sub_pos.2 hρ'.2)))
      (by
        have : 1 - (vb + τ * (ρ' - vb)) - (vc + τ * (1 - ρ' - vc)) = (1 - τ) * (1 - vb - vc) := by ring
        rw [this]; exact mul_pos (sub_pos.2 hτ1) hva)
      (by rw [hlv, hlq] at hτ; linear_combination hτ)
    exact ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩

section arm
variable {α β : ℚ} {a b c : Pt}

/-- strictly between the foot `s0` and the vertex parameter `sv`, or at `sv` -/
def ArmPar (s0 sv r : ℚ) : Prop := (s0 < r ∧ r ≤ sv) ∨ (sv ≤ r ∧ r < s0)

/-- **The arm is in the open triangle** between its foot on side `i` and the vertex. -/
theorem arm_open (hO : Odet α β a b c ≠ 0) (i : Fin 3) (u v : Pt) (x : Xing)
    (hx : xing α β (u, v) (sideE a b c i) = some x) (sv : ℚ)
    (hV : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 u v sv)) (r : ℚ) (hr : ArmPar x.s sv r) (k : Fin 3) :
    0 < cd α β a b c k (lerp3 u v r) := by
  obtain ⟨_, z, p, _, _⟩ := xing_side hO i u v x hx
  have h0 : 0 ≤ cd α β a b c k (lerp3 u v x.s) := by
    by_cases hk : k = i
    · rw [hk, z]
    · exact (p k hk).le
  have hne : sv - x.s ≠ 0 := by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro h <;> linarith
  set θ := (r - x.s) / (sv - x.s) with hθ
  have hθ0 : 0 < θ := by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hθ, div_le_one (by linarith)]; linarith
    · rw [hθ, div_le_one_of_neg (by linarith)]; linarith
  have hrθ : r = (1 - θ) * x.s + θ * sv := by rw [hθ]; field_simp; ring
  rw [hrθ, cd_comb]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h0) (mul_pos hθ0 (hV k))

theorem armPar_unit {s0 sv r : ℚ} (hs0 : 0 < s0 ∧ s0 < 1) (hsv : 0 ≤ sv ∧ sv ≤ 1) (h : ArmPar s0 sv r) :
    0 ≤ r ∧ r ≤ 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **W for an arm.**  No crossing of the arm with another edge lies between its foot and the vertex (vertex excluded). -/
theorem arm_gap (hO : Odet α β a b c ≠ 0) (i : Fin 3) (u v : Pt) (x : Xing)
    (hx : xing α β (u, v) (sideE a b c i) = some x) (sv : ℚ)
    (hV : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 u v sv))
    (f : Edge) (y : Xing) (hy : xing α β (u, v) f = some y)
    (hNF : NoShared α β a b c u v f.1 f.2) : ¬ ArmPar x.s sv y.s := by
  intro hbt
  obtain ⟨_, _, hys⟩ := xing_params α β (u, v) f y hy
  have hpt := xing_point α β (u, v) f y hy
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have hopen := arm_open hO i u v x hx sv hV y.s hbt
  exact hNF y.s y.t hys.1 hys.2.1 hys.2.2.1 hys.2.2.2 hpt ⟨hopen 0, hopen 1, hopen 2⟩

/-- the slope of the coordinate of the side along an arm -/
theorem arm_slope (hO : Odet α β a b c ≠ 0) (i : Fin 3) (u v : Pt) (x : Xing)
    (hx : xing α β (u, v) (sideE a b c i) = some x) (sv : ℚ)
    (hV : 0 < cd α β a b c i (lerp3 u v sv)) :
    (sv - x.s) * (cd α β a b c i u - cd α β a b c i v) < 0 := by
  obtain ⟨_, z, _, _, _⟩ := xing_side hO i u v x hx
  have e1 := cd_lerp (α := α) (β := β) (a := a) (b := b) (c := c) i u v sv
  have e2 := cd_lerp (α := α) (β := β) (a := a) (b := b) (c := c) i u v x.s
  have : cd α β a b c i (lerp3 u v sv) - cd α β a b c i (lerp3 u v x.s) =
      -((sv - x.s) * (cd α β a b c i u - cd α β a b c i v)) := by rw [e1, e2]; ring
  rw [z] at this
  linarith

end arm

section armpair
variable {α β : ℚ} {a b c tA tB tC : Pt}

/-- **SL' for two arms.**  The crossings of the two arms at a vertex `V` inside the triangle (one arm ending at `V`, the
    other starting there) with sides `i` and `j` have the same over/under bit, and their signs are equal iff
    `kap i * kap j = -1`. -/
theorem arm_pair (hO : Odet α β a b c ≠ 0) (i j : Fin 3) (u1 v1 v2 : Pt) (x1 x2 : Xing)
    (hx1 : xing α β (u1, v1) (sideE a b c i) = some x1) (hx2 : xing α β (v1, v2) (sideE a b c j) = some x2)
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ y : Pt, 0 ≤ la α β a b c y → 0 ≤ lb α β a b c y → 0 ≤ lc α β a b c y → InDrawn α β tA tB tC y)
    (hfr1 : Free α β tA tB tC u1 v1) (hfr2 : Free α β tA tB tC v1 v2)
    (hV : ∀ k : Fin 3, 0 < cd α β a b c k v1) :
    x1.eOver = x2.eOver ∧ (kap i * kap j = -1 → x1.pos = x2.pos) ∧ (kap i * kap j = 1 → x1.pos ≠ x2.pos) := by
  obtain ⟨_, _, _, _, r1⟩ := xing_side hO i u1 v1 x1 hx1
  obtain ⟨_, _, _, _, r2⟩ := xing_side hO j v1 v2 x2 hx2
  have hb1 := eOver_iff (tA := tA) (tB := tB) (tC := tC) α β u1 v1 (sideE a b c i).1 (sideE a b c i).2 x1 hx1
    (side_plane i hpa hpb hpc).1 (side_plane i hpa hpb hpc).2
  have hb2 := eOver_iff (tA := tA) (tB := tB) (tC := tC) α β v1 v2 (sideE a b c j).1 (sideE a b c j).2 x2 hx2
    (side_plane j hpa hpb hpc).1 (side_plane j hpa hpb hpc).2
  have hVin : InDrawn α β tA tB tC v1 := hdr v1 (hV 0).le (hV 1).le (hV 2).le
  have hs1 := hfr1.same x1.s 1 r1.1.le r1.2.1.le zero_le_one le_rfl (side_indrawn hO i u1 v1 x1 hx1 hdr)
    (by rw [lerp3_one]; exact hVin)
  have hs2 := hfr2.same x2.s 0 r2.1.le r2.2.1.le le_rfl zero_le_one (side_indrawn hO j v1 v2 x2 hx2 hdr)
    (by rw [lerp3_zero]; exact hVin)
  rw [lerp3_one] at hs1
  rw [lerp3_zero] at hs2
  have hover : x1.eOver = x2.eOver := by
    rw [Bool.eq_iff_iff, hb1, hb2, hs1, hs2]
  have sl1 := arm_slope hO i u1 v1 x1 hx1 1 (by rw [lerp3_one]; exact hV i)
  have sl2 := arm_slope hO j v1 v2 x2 hx2 0 (by rw [lerp3_zero]; exact hV j)
  have hD1 : cd α β a b c i u1 - cd α β a b c i v1 < 0 := by
    have : 0 < 1 - x1.s := by linarith [r1.2.1]
    by_contra hc; push_neg at hc; nlinarith
  have hD2 : 0 < cd α β a b c j v1 - cd α β a b c j v2 := by
    by_contra hc; push_neg at hc; nlinarith [r2.1]
  have hsl : (cd α β a b c i u1 - cd α β a b c i v1) * (cd α β a b c j v1 - cd α β a b c j v2) < 0 :=
    mul_neg_of_neg_of_pos hD1 hD2
  refine ⟨hover, ?_, ?_⟩
  all_goals
    have hdi := (xing_data α β (u1, v1) (sideE a b c i) x1 hx1).2
    have hdj := (xing_data α β (v1, v2) (sideE a b c j) x2 hx2).2
    have hO2 : 0 < Odet α β a b c ^ 2 := by positivity
    have e1 := den_side hO i u1 v1
    have e2 := den_side hO j v1 v2
    rw [hdi, hdj, ← hover]
    set di := (pd α β (u1, v1) (sideE a b c i)).2.2.1 with hdi'
    set dj := (pd α β (v1, v2) (sideE a b c j)).2.2.1 with hdj'
    have hprod : di * dj = kap i * kap j * (Odet α β a b c ^ 2 * ((cd α β a b c i u1 - cd α β a b c i v1) *
        (cd α β a b c j v1 - cd α β a b c j v2))) := by rw [e1, e2]; ring
  · intro hk
    have hpos : 0 < di * dj := by
      rw [hprod, hk]
      have := mul_neg_of_pos_of_neg hO2 hsl
      linarith
    have := pos_iff_of_mul_pos hpos
    cases x1.eOver <;> simp [this]
  · intro hk
    have hneg : di * dj < 0 := by
      rw [hprod, hk]
      have := mul_neg_of_pos_of_neg hO2 hsl
      linarith
    have hne : di ≠ 0 := by intro h0; rw [h0] at hneg; simp at hneg
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : 0 < dj := by nlinarith
      cases x1.eOver <;> simp [not_lt.2 h1.le, h2]
    · have h2 : dj < 0 := by nlinarith
      cases x1.eOver <;> simp [h1, not_lt.2 h2.le]

end armpair

section bent
variable {α β : ℚ} {a b c : Pt}

theorem prj_of_lb_lc (hO : Odet α β a b c ≠ 0) (x y : Pt) (h1 : lb α β a b c x = lb α β a b c y)
    (h2 : lc α β a b c x = lc α β a b c y) : prj α β x = prj α β y := by
  rw [recon hO x, recon hO y, h1, h2]

/-- the barycentric coordinates of a point between two parameters of an edge -/
theorem lb_comb (u v : Pt) (s1 s2 θ : ℚ) :
    lb α β a b c (lerp3 u v ((1 - θ) * s1 + θ * s2)) =
      (1 - θ) * lb α β a b c (lerp3 u v s1) + θ * lb α β a b c (lerp3 u v s2) := cd_comb 1 u v s1 s2 θ

theorem lc_comb (u v : Pt) (s1 s2 θ : ℚ) :
    lc α β a b c (lerp3 u v ((1 - θ) * s1 + θ * s2)) =
      (1 - θ) * lc α β a b c (lerp3 u v s1) + θ * lc α β a b c (lerp3 u v s2) := cd_comb 2 u v s1 s2 θ

theorem comb_unit {s0 sv τ : ℚ} (hs0 : 0 < s0 ∧ s0 < 1) (hsv : sv = 0 ∨ sv = 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    0 < (1 - τ) * s0 + τ * sv ∧ (1 - τ) * s0 + τ * sv < 1 := by
  rcases hsv with rfl | rfl
  · constructor <;> nlinarith [mul_pos (sub_pos.2 hτ1) hs0.1]
  · constructor <;> nlinarith [mul_pos (sub_pos.2 hτ1) hs0.1, mul_pos (sub_pos.2 hτ1) (sub_pos.2 hs0.2)]

theorem comb_strict {s0 s1 σ : ℚ} (h0 : 0 < s0 ∧ s0 < 1) (h1 : 0 < s1 ∧ s1 < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    0 < (1 - σ) * s0 + σ * s1 ∧ (1 - σ) * s0 + σ * s1 < 1 := by
  constructor
  · nlinarith [mul_pos (sub_pos.2 hσ1) h0.1, mul_pos hσ0 h1.1]
  · nlinarith [mul_pos (sub_pos.2 hσ1) (sub_pos.2 h0.2), mul_pos hσ0 (sub_pos.2 h1.2)]

theorem comb_armPar {s0 sv τ : ℚ} (hs0 : 0 < s0 ∧ s0 < 1) (hsv : sv = 0 ∨ sv = 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ArmPar s0 sv ((1 - τ) * s0 + τ * sv) := by
  rcases hsv with rfl | rfl
  · right; constructor <;> nlinarith [mul_pos hτ0 hs0.1]
  · left; constructor <;> nlinarith [mul_pos hτ0 (sub_pos.2 hs0.2)]

/-- **O1 for a bent chord.**  A passive chord `(u, v)` from `B` to `R` and two arms at a vertex `V` inside the triangle,
    one crossing `B` and one crossing `R`, have their feet in the same order on `B` and on `R`. -/
theorem bent_order (hO : Odet α β a b c ≠ 0) (u v : Pt) (xB xR : Xing)
    (hB : xing α β (u, v) (a, b) = some xB) (hR : xing α β (u, v) (c, b) = some xR)
    (u1 v1 : Pt) (y1 : Xing) (hy1 : xing α β (u1, v1) (a, b) = some y1) (s1 : ℚ) (hs1 : s1 = 0 ∨ s1 = 1)
    (u2 v2 : Pt) (y2 : Xing) (hy2 : xing α β (u2, v2) (c, b) = some y2) (s2 : ℚ) (hs2 : s2 = 0 ∨ s2 = 1)
    (V : Pt) (hV1 : lerp3 u1 v1 s1 = V) (hV2 : lerp3 u2 v2 s2 = V) (hV : ∀ k : Fin 3, 0 < cd α β a b c k V)
    (hNF1 : NoShared α β a b c u v u1 v1) (hNF2 : NoShared α β a b c u v u2 v2)
    (hvx : ∀ r : ℚ, 0 < r → r < 1 → prj α β (lerp3 u v r) ≠ prj α β V) :
    ¬ ((xB.t - y1.t) * (xR.t - y2.t) < 0) := by
  intro hlt
  obtain ⟨sB, tB, aB, cB, rB⟩ := xing_B_data hO u v xB hB
  obtain ⟨sR, tR, cR, aR, rR⟩ := xing_R_data hO u v xR hR
  obtain ⟨s1', t1, a1, c1, r1⟩ := xing_B_data hO u1 v1 y1 hy1
  obtain ⟨s2', t2, c2, a2, r2⟩ := xing_R_data hO u2 v2 y2 hy2
  have hVa : 0 < 1 - lb α β a b c V - lc α β a b c V := hV 0
  obtain h | h | h := bent_meet xB.t xR.t y1.t y2.t (lb α β a b c V) (lc α β a b c V)
    ⟨rB.2.2.1, rB.2.2.2⟩ ⟨rR.2.2.1, rR.2.2.2⟩ ⟨r1.2.2.1, r1.2.2.2⟩ ⟨r2.2.2.1, r2.2.2.2⟩ (hV 1) (hV 2) hVa hlt
  · obtain ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩ := h
    obtain ⟨r, hr⟩ : ∃ r : ℚ, r = (1 - σ) * xB.s + σ * xR.s := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : ℚ, q = (1 - τ) * y1.s + τ * s1 := ⟨_, rfl⟩
    have hrU : 0 < r ∧ r < 1 := hr ▸ comb_strict ⟨rB.1, rB.2.1⟩ ⟨rR.1, rR.2.1⟩ hσ0 hσ1
    have hqU : 0 < q ∧ q < 1 := hq ▸ comb_unit ⟨r1.1, r1.2.1⟩ hs1 hτ0 hτ1
    have Lb : lb α β a b c (lerp3 u v r) = lb α β a b c (lerp3 u1 v1 q) := by
      rw [hr, hq, lb_comb, lb_comb, hV1, ← tB, ← tR, ← t1]; linear_combination e1
    have Lc : lc α β a b c (lerp3 u v r) = lc α β a b c (lerp3 u1 v1 q) := by
      rw [hr, hq, lc_comb, lc_comb, hV1, cB, cR, c1]; linear_combination e2
    have hpt := prj_of_lb_lc hO _ _ Lb Lc
    have hop := arm_open hO 2 u1 v1 y1 hy1 s1 (by rw [hV1]; exact hV) q (hq ▸ comb_armPar ⟨r1.1, r1.2.1⟩ hs1 hτ0 hτ1)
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
    have hqU : 0 < q ∧ q < 1 := hq ▸ comb_unit ⟨r2.1, r2.2.1⟩ hs2 hτ0' hτ1'
    have Lb : lb α β a b c (lerp3 u v r) = lb α β a b c (lerp3 u2 v2 q) := by
      rw [hr, hq, lb_comb, lb_comb, hV2, ← tB, ← tR, ← t2]; linear_combination e1
    have Lc : lc α β a b c (lerp3 u v r) = lc α β a b c (lerp3 u2 v2 q) := by
      rw [hr, hq, lc_comb, lc_comb, hV2, cB, cR, c2]; linear_combination e2
    have hpt := prj_of_lb_lc hO _ _ Lb Lc
    have hop := arm_open hO 0 u2 v2 y2 hy2 s2 (by rw [hV2]; exact hV) q (hq ▸ comb_armPar ⟨r2.1, r2.2.1⟩ hs2 hτ0' hτ1')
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

end bent

end Lean42
