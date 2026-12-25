/- **One piece of the curve with all corners cut.** A piece runs from a point `P0` to a point `P1` (points on two
faces of a cube). It is the straight segment between them, except very near the ends, where its direction is turned
so that it starts in the direction `v0` and ends in the direction `v1`. In the middle it lies exactly on the
segment from `P0` to `P1`. -/
import Lattice.Front
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Ropelength Real Set MeasureTheory
open scoped ContDiff

namespace Lattice
namespace Cut

/-! ### The speed along the segment -/

/-- the speed along the segment, zero at the two ends -/
noncomputable def beta (δ x : ℝ) : ℝ := smoothTransition (4 * x / δ) * smoothTransition (4 * (1-x) / δ)

theorem beta_smooth (δ : ℝ) : ContDiff ℝ ∞ (beta δ) :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const _)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _))

noncomputable def Ib (δ : ℝ) : ℝ := ∫ u in (0:ℝ)..1, beta δ u
noncomputable def Bb (δ x : ℝ) : ℝ := (∫ u in (0:ℝ)..x, beta δ u) / Ib δ

theorem beta_nonneg (δ x : ℝ) : 0 ≤ beta δ x := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
theorem beta_le (δ x : ℝ) : beta δ x ≤ 1 :=
  mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)
theorem beta_int (δ a b : ℝ) : IntervalIntegrable (beta δ) volume a b :=
  (beta_smooth δ).continuous.intervalIntegrable a b

variable {δ : ℝ}

theorem beta_zero : beta δ 0 = 0 := by
  unfold beta; rw [mul_zero, zero_div, smoothTransition.zero, zero_mul]
theorem beta_one : beta δ 1 = 0 := by
  unfold beta; rw [sub_self, mul_zero, zero_div, smoothTransition.zero, mul_zero]

theorem beta_pos (δ0 : 0 < δ) {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : 0 < beta δ x :=
  mul_pos (smoothTransition.pos_of_pos (div_pos (by linarith) δ0))
    (smoothTransition.pos_of_pos (div_pos (by linarith) δ0))

theorem beta_mid (δ0 : 0 < δ) {x : ℝ} (a : δ/4 ≤ x) (b : x ≤ 1 - δ/4) : beta δ x = 1 := by
  unfold beta
  rw [smoothTransition.one_of_one_le ((one_le_div δ0).2 (by linarith)),
    smoothTransition.one_of_one_le ((one_le_div δ0).2 (by linarith)), mul_one]

theorem Ib_bounds (δ0 : 0 < δ) (δ4 : δ ≤ 1/4) : 1/2 ≤ Ib δ ∧ Ib δ ≤ 1 := by
  constructor
  · have s1 := intervalIntegral.integral_add_adjacent_intervals (beta_int δ 0 δ) (beta_int δ δ 1)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (beta_int δ δ (1-δ)) (beta_int δ (1-δ) 1)
    have a : 0 ≤ ∫ u in (0:ℝ)..δ, beta δ u := intervalIntegral.integral_nonneg δ0.le fun u _ => beta_nonneg _ _
    have c : 0 ≤ ∫ u in (1-δ)..1, beta δ u :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => beta_nonneg _ _
    have m : ∫ u in δ..(1-δ), beta δ u = 1 - δ - δ := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun u hu => ?_]
      · simp
      · rw [uIcc_of_le (by linarith)] at hu
        exact beta_mid δ0 (by linarith [hu.1]) (by linarith [hu.2])
    unfold Ib; linarith
  · have := intervalIntegral.integral_mono_on zero_le_one (beta_int δ 0 1)
      (intervalIntegrable_const (c := (1:ℝ))) fun u _ => beta_le δ u
    simpa [Ib] using this

theorem Ib_pos (δ0 : 0 < δ) (δ4 : δ ≤ 1/4) : 0 < Ib δ := by linarith [(Ib_bounds δ0 δ4).1]

theorem Bb_zero : Bb δ 0 = 0 := by unfold Bb; rw [intervalIntegral.integral_same, zero_div]
theorem Bb_one (δ0 : 0 < δ) (δ4 : δ ≤ 1/4) : Bb δ 1 = 1 := div_self (Ib_pos δ0 δ4).ne'

theorem Bb_deriv (x : ℝ) : HasDerivAt (Bb δ) (beta δ x / Ib δ) x :=
  (((beta_smooth δ).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt).div_const _

theorem Bb_smooth : ContDiff ℝ ∞ (Bb δ) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (Bb_deriv x).differentiableAt, ?_⟩
  rw [show deriv (Bb δ) = fun x => beta δ x / Ib δ from funext fun x => (Bb_deriv x).deriv]
  exact (beta_smooth δ).div_const _

theorem Bb_strict (δ0 : 0 < δ) (δ4 : δ ≤ 1/4) {x y : ℝ} (x0 : 0 ≤ x) (h : x < y) (y1 : y ≤ 1) : Bb δ x < Bb δ y := by
  have e := intervalIntegral.integral_interval_sub_left (beta_int δ 0 y) (beta_int δ 0 x)
  have : 0 < ∫ u in x..y, beta δ u := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (beta_int _ _ _) (fun u hu => ?_) h
    exact beta_pos δ0 (lt_of_le_of_lt x0 hu.1) (lt_of_lt_of_le hu.2 y1)
  exact div_lt_div_of_pos_right (by linarith) (Ib_pos δ0 δ4)

theorem Bb_bounds (δ0 : 0 < δ) (δ4 : δ ≤ 1/4) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    0 ≤ Bb δ x ∧ Bb δ x ≤ 1 ∧ Bb δ x ≤ 2 * x ∧ 1 - Bb δ x ≤ 2 * (1 - x) := by
  have I := Ib_pos δ0 δ4
  have I2 := (Ib_bounds δ0 δ4).1
  have split := intervalIntegral.integral_add_adjacent_intervals (beta_int δ 0 x) (beta_int δ x 1)
  change _ = Ib δ at split
  have p0 : 0 ≤ ∫ u in (0:ℝ)..x, beta δ u := intervalIntegral.integral_nonneg x0 fun u _ => beta_nonneg _ _
  have p1 : 0 ≤ ∫ u in x..1, beta δ u := intervalIntegral.integral_nonneg x1 fun u _ => beta_nonneg _ _
  have u0 : ∫ u in (0:ℝ)..x, beta δ u ≤ x := by
    have := intervalIntegral.integral_mono_on x0 (beta_int δ 0 x)
      (intervalIntegrable_const (c := (1:ℝ))) fun u _ => beta_le δ u
    simpa using this
  have u1 : ∫ u in x..1, beta δ u ≤ 1 - x := by
    have := intervalIntegral.integral_mono_on x1 (beta_int δ x 1)
      (intervalIntegrable_const (c := (1:ℝ))) fun u _ => beta_le δ u
    simpa using this
  have e : 1 - Bb δ x = (∫ u in x..1, beta δ u) / Ib δ := by
    unfold Bb; rw [eq_div_iff I.ne', sub_mul, one_mul, div_mul_cancel₀ _ I.ne']; linarith
  refine ⟨div_nonneg p0 I.le, ?_, ?_, ?_⟩
  · have := div_nonneg p1 I.le; rw [← e] at this; linarith
  · unfold Bb; rw [div_le_iff₀ I]; nlinarith [mul_le_mul_of_nonneg_left I2 x0]
  · rw [e, div_le_iff₀ I]
    nlinarith [mul_le_mul_of_nonneg_left I2 (sub_nonneg.2 x1)]

/-! ### The bump that turns the end -/

noncomputable def psi (t : ℝ) : ℝ := t * smoothTransition (2 - 2*t)

theorem psi_smooth : ContDiff ℝ ∞ psi :=
  contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem psi_zero_of {t : ℝ} (h : 1 ≤ t) : psi t = 0 := by
  unfold psi; rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem psi_pos {t : ℝ} (t0 : 0 < t) (t1 : t < 1) : 0 < psi t :=
  mul_pos t0 (smoothTransition.pos_of_pos (by linarith))

theorem psi_nonneg {t : ℝ} (t0 : 0 ≤ t) : 0 ≤ psi t := mul_nonneg t0 (smoothTransition.nonneg _)

theorem psi_le_one {t : ℝ} (t0 : 0 ≤ t) : psi t ≤ 1 := by
  rcases le_total t 1 with h | h
  · exact mul_le_one₀ h (smoothTransition.nonneg _) (smoothTransition.le_one _)
  · rw [psi_zero_of h]; norm_num

/-- near `0` it is the identity -/
theorem psi_deriv_small {t : ℝ} (t2 : t < 1/2) : deriv psi t = 1 := by
  have : psi =ᶠ[nhds t] id := by
    filter_upwards [Iio_mem_nhds t2] with u hu
    have h : u < 1/2 := hu
    unfold psi; rw [smoothTransition.one_of_one_le (by linarith), mul_one]; rfl
  rw [this.deriv_eq, deriv_id]

theorem psi_deriv_large {t : ℝ} (t1 : 1 < t) : deriv psi t = 0 := by
  have : psi =ᶠ[nhds t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds t1] with u hu
    exact psi_zero_of (le_of_lt hu)
  rw [this.deriv_eq, deriv_const]

theorem psi_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → |deriv psi t| ≤ C := by
  have c : Continuous (deriv psi) := psi_smooth.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn c.continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨C, C0, fun t t0 => ?_⟩
  rcases le_or_gt t 2 with h | h
  · simpa using hC t ⟨t0, h⟩
  · rw [psi_deriv_large (by linarith), abs_zero]; exact C0

/-- the size of the bump, so small that its slope is at most `1/100` -/
noncomputable def eps : ℝ := 1 / (100 * (Classical.choose psi_deriv_bound + 1))

theorem eps_pos : 0 < eps := by
  have := (Classical.choose_spec psi_deriv_bound).1
  unfold eps; positivity

theorem eps_le : eps ≤ 1/100 := by
  have := (Classical.choose_spec psi_deriv_bound).1
  unfold eps; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

theorem eps_deriv {t : ℝ} (t0 : 0 ≤ t) : |eps * deriv psi t| ≤ 1/100 := by
  obtain ⟨C0, h⟩ := Classical.choose_spec psi_deriv_bound
  rw [abs_mul, abs_of_pos eps_pos]
  refine (mul_le_mul_of_nonneg_left (h t t0) eps_pos.le).trans ?_
  unfold eps
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- the bump at the start: slope `eps` at `0`, zero from `δ` on -/
noncomputable def Ab (δ x : ℝ) : ℝ := eps * δ * psi (x / δ)
noncomputable def Ab' (δ x : ℝ) : ℝ := eps * deriv psi (x / δ)

theorem Ab_zero : Ab δ 0 = 0 := by unfold Ab psi; rw [zero_div, zero_mul, mul_zero]

theorem Ab_far (δ0 : 0 < δ) {x : ℝ} (h : δ ≤ x) : Ab δ x = 0 := by
  unfold Ab; rw [psi_zero_of ((one_le_div δ0).2 h), mul_zero]

theorem Ab_pos (δ0 : 0 < δ) {x : ℝ} (x0 : 0 < x) (x1 : x < δ) : 0 < Ab δ x :=
  mul_pos (mul_pos eps_pos δ0) (psi_pos (div_pos x0 δ0) ((div_lt_one δ0).2 x1))

theorem Ab_nonneg (δ0 : 0 < δ) {x : ℝ} (x0 : 0 ≤ x) : 0 ≤ Ab δ x :=
  mul_nonneg (mul_nonneg eps_pos.le δ0.le) (psi_nonneg (div_nonneg x0 δ0.le))

theorem Ab_le (δ0 : 0 < δ) {x : ℝ} (x0 : 0 ≤ x) : Ab δ x ≤ δ := by
  have a := psi_le_one (div_nonneg x0 δ0.le)
  have b := eps_le
  have c := eps_pos
  unfold Ab
  refine le_trans (mul_le_mul_of_nonneg_left a (by positivity)) ?_
  rw [mul_one]; nlinarith

theorem Ab_deriv (δ0 : 0 < δ) (x : ℝ) : HasDerivAt (Ab δ) (Ab' δ x) x := by
  have h := ((psi_smooth.differentiable (by simp)) (x/δ)).hasDerivAt.comp x ((hasDerivAt_id x).div_const δ)
  refine (h.const_mul (eps * δ)).congr_deriv ?_
  unfold Ab'; field_simp

theorem Ab_smooth : ContDiff ℝ ∞ (Ab δ) := contDiff_const.mul (psi_smooth.comp (contDiff_id.div_const _))
theorem Ab'_smooth : ContDiff ℝ ∞ (Ab' δ) := by
  have : ContDiff ℝ ∞ (deriv psi) := (contDiff_infty_iff_deriv.1 psi_smooth).2
  exact contDiff_const.mul (this.comp (contDiff_id.div_const _))

/-! ### The piece -/

variable (δ) (P0 P1 v0 v1 : ℂ)

/-- the piece from `P0` to `P1`, leaving `P0` in the direction `v0` and arriving at `P1` in the direction `v1` -/
noncomputable def G (x : ℝ) : ℂ :=
  P0 + (P1 - P0) * (Bb δ x : ℂ) + v0 * (Ab δ x : ℂ) - v1 * (Ab δ (1-x) : ℂ)

/-- its derivative -/
noncomputable def G' (x : ℝ) : ℂ :=
  (P1 - P0) * ((beta δ x / Ib δ : ℝ) : ℂ) + v0 * (Ab' δ x : ℂ) + v1 * (Ab' δ (1-x) : ℂ)

theorem G_smooth : ContDiff ℝ ∞ (G δ P0 P1 v0 v1) := by
  have oc : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  unfold G
  exact ((contDiff_const.add (contDiff_const.mul (oc.comp Bb_smooth))).add
    (contDiff_const.mul (oc.comp Ab_smooth))).sub
    (contDiff_const.mul (oc.comp (Ab_smooth.comp (contDiff_const.sub contDiff_id))))

theorem G'_smooth : ContDiff ℝ ∞ (G' δ P0 P1 v0 v1) := by
  have oc : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  unfold G'
  exact ((contDiff_const.mul (oc.comp ((beta_smooth δ).div_const _))).add
    (contDiff_const.mul (oc.comp Ab'_smooth))).add
    (contDiff_const.mul (oc.comp (Ab'_smooth.comp (contDiff_const.sub contDiff_id))))

variable {δ} {P0 P1 v0 v1}
variable (δ0 : 0 < δ) (δ4 : δ ≤ 1/4)

include δ0 in
theorem G_deriv (x : ℝ) : HasDerivAt (G δ P0 P1 v0 v1) (G' δ P0 P1 v0 v1 x) x := by
  have b := (Bb_deriv (δ := δ) x).ofReal_comp
  have a := (Ab_deriv δ0 x).ofReal_comp
  have a1 : HasDerivAt (fun x => Ab δ (1-x)) (-(Ab' δ (1-x))) x := by
    have := (Ab_deriv δ0 (1-x)).comp x ((hasDerivAt_id x).const_sub 1)
    simpa using this
  have := (((b.const_mul (P1 - P0)).const_add P0).add (a.const_mul v0)).sub (a1.ofReal_comp.const_mul v1)
  refine this.congr_deriv ?_
  unfold G'; push_cast; ring

include δ0 δ4 in
theorem G_zero : G δ P0 P1 v0 v1 0 = P0 := by
  unfold G
  rw [Bb_zero, Ab_zero, sub_zero, Ab_far δ0 (by linarith : δ ≤ 1)]; simp

include δ0 δ4 in
theorem G_one : G δ P0 P1 v0 v1 1 = P1 := by
  unfold G
  rw [Bb_one δ0 δ4, sub_self, Ab_zero, Ab_far δ0 (by linarith : δ ≤ 1)]; push_cast; ring

include δ0 δ4 in
/-- in the first half -/
theorem G_left {x : ℝ} (h : x ≤ 1/2) :
    G δ P0 P1 v0 v1 x = P0 + (P1 - P0) * (Bb δ x : ℂ) + v0 * (Ab δ x : ℂ) := by
  unfold G
  rw [Ab_far δ0 (x := 1-x) (by linarith)]; simp

include δ0 δ4 in
/-- in the second half -/
theorem G_right {x : ℝ} (h : 1/2 ≤ x) :
    G δ P0 P1 v0 v1 x = P1 - (P1 - P0) * ((1 - Bb δ x : ℝ) : ℂ) - v1 * (Ab δ (1-x) : ℂ) := by
  unfold G
  rw [Ab_far δ0 (x := x) (by linarith)]
  push_cast; ring

include δ0 in
/-- away from the ends the piece lies on the segment -/
theorem G_mid {x : ℝ} (a : δ ≤ x) (b : x ≤ 1 - δ) :
    G δ P0 P1 v0 v1 x = P0 + (P1 - P0) * (Bb δ x : ℂ) := by
  unfold G
  rw [Ab_far δ0 a, Ab_far δ0 (x := 1-x) (by linarith)]; simp

include δ0 in
/-- everywhere the piece is close to the segment -/
theorem G_near (h0 : ‖v0‖ = 1) (h1 : ‖v1‖ = 1) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    ‖G δ P0 P1 v0 v1 x - (P0 + (P1 - P0) * (Bb δ x : ℂ))‖ ≤ 2 * δ := by
  have e : G δ P0 P1 v0 v1 x - (P0 + (P1 - P0) * (Bb δ x : ℂ))
      = v0 * (Ab δ x : ℂ) - v1 * (Ab δ (1-x) : ℂ) := by unfold G; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, h0, h1, one_mul, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Ab_nonneg δ0 x0), Real.norm_of_nonneg (Ab_nonneg δ0 (sub_nonneg.2 x1))]
  linarith [Ab_le δ0 x0, Ab_le δ0 (sub_nonneg.2 x1)]

theorem Ab'_zero (δ0 : 0 < δ) : Ab' δ 0 = eps := by
  unfold Ab'; rw [zero_div, psi_deriv_small (by norm_num), mul_one]

include δ0 δ4 in
theorem G'_zero : G' δ P0 P1 v0 v1 0 = v0 * (eps : ℂ) := by
  have z : Ab' δ (1 - 0) = 0 := by
    unfold Ab'; rw [sub_zero, psi_deriv_large ((one_lt_div δ0).2 (by linarith)), mul_zero]
  unfold G'
  rw [beta_zero, z, Ab'_zero δ0]; simp

include δ0 δ4 in
theorem G'_one : G' δ P0 P1 v0 v1 1 = v1 * (eps : ℂ) := by
  have z : Ab' δ 1 = 0 := by
    unfold Ab'; rw [psi_deriv_large ((one_lt_div δ0).2 (by linarith)), mul_zero]
  unfold G'
  rw [beta_one, z, sub_self, Ab'_zero δ0]; simp

/-! ### The direction -/

/-- `z` is not a negative real number or zero, seen from `w`: the two directions are not opposite -/
def NotOpp (z w : ℂ) : Prop := z * (starRingEnd ℂ) w ∈ Complex.slitPlane

include δ0 δ4 in
theorem G'_slit (h0 : NotOpp v0 (P1 - P0)) (h1 : NotOpp v1 (P1 - P0)) (n0 : ‖v0‖ = 1) (n1 : ‖v1‖ = 1)
    (long : 1/10 ≤ ‖P1 - P0‖) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    NotOpp (G' δ P0 P1 v0 v1 x) (P1 - P0) := by
  set D := P1 - P0 with hD
  have I := Ib_pos δ0 δ4
  have D0 : D ≠ 0 := by
    intro h; rw [h, norm_zero] at long; norm_num at long
  have Dn : 0 < Complex.normSq D := Complex.normSq_pos.2 D0
  -- one half; `z` is the direction at the near end
  have half : ∀ (β' a : ℝ) (z : ℂ), 0 ≤ β' → NotOpp z D → ‖z‖ = 1 → |a| ≤ 1/100 →
      (1 ≤ β') ∨ (0 < a) → (β' : ℂ) * (Complex.normSq D : ℂ) + (a:ℂ) * (z * (starRingEnd ℂ) D) ∈ Complex.slitPlane := by
    intro β' a z b0 hz nz small c
    rcases c with big | pos
    · refine Or.inl ?_
      rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      have re : |((a:ℂ) * (z * (starRingEnd ℂ) D)).re| ≤ 1/100 * ‖D‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, nz, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right small (norm_nonneg _)
      have sq : Complex.normSq D = ‖D‖^2 := Complex.normSq_eq_norm_sq _
      have m : ‖D‖^2 ≤ β' * Complex.normSq D := by
        rw [sq]; exact le_mul_of_one_le_left (sq_nonneg _) big
      have l := (abs_le.1 re).1
      nlinarith [norm_nonneg D]
    · rw [Complex.mem_slitPlane_iff]
      unfold NotOpp at hz
      rw [Complex.mem_slitPlane_iff] at hz
      rcases hz with p | p
      · refine Or.inl ?_
        rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_ofReal_mul]
        have := mul_nonneg b0 Dn.le
        have := mul_pos pos p
        linarith
      · refine Or.inr ?_
        rw [Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
        exact mul_ne_zero pos.ne' p
  have mc : D * (starRingEnd ℂ) D = (Complex.normSq D : ℂ) := Complex.mul_conj D
  have slope : ∀ y : ℝ, 0 ≤ y → |Ab' δ y| ≤ 1/100 := fun y y0 => eps_deriv (div_nonneg y0 δ0.le)
  have far : ∀ y : ℝ, δ < y → Ab' δ y = 0 := fun y h => by
    unfold Ab'; rw [psi_deriv_large ((one_lt_div δ0).2 h), mul_zero]
  have close : ∀ y : ℝ, y < δ/4 → 0 < Ab' δ y := fun y h => by
    unfold Ab'
    rw [psi_deriv_small (by rw [div_lt_iff₀ δ0]; linarith), mul_one]; exact eps_pos
  have fast : ∀ y : ℝ, δ/4 ≤ y → y ≤ 1 - δ/4 → 1 ≤ beta δ y / Ib δ := fun y a b => by
    rw [beta_mid δ0 a b, le_div_iff₀ I, one_mul]; exact (Ib_bounds δ0 δ4).2
  unfold NotOpp
  have b0 : 0 ≤ beta δ x / Ib δ := div_nonneg (beta_nonneg _ _) I.le
  by_cases h : x ≤ 1/2
  · have z : Ab' δ (1-x) = 0 := far _ (by linarith)
    have e : G' δ P0 P1 v0 v1 x * (starRingEnd ℂ) D
        = ((beta δ x / Ib δ : ℝ) : ℂ) * (Complex.normSq D : ℂ) + (Ab' δ x : ℂ) * (v0 * (starRingEnd ℂ) D) := by
      unfold G'; rw [← hD, z, ← mc]; push_cast; ring
    rw [e]
    refine half _ _ _ b0 h0 n0 (slope x x0) ?_
    by_cases c : δ/4 ≤ x
    · exact Or.inl (fast x c (by linarith))
    · exact Or.inr (close x (not_le.1 c))
  · push_neg at h
    have z : Ab' δ x = 0 := far _ (by linarith)
    have e : G' δ P0 P1 v0 v1 x * (starRingEnd ℂ) D
        = ((beta δ x / Ib δ : ℝ) : ℂ) * (Complex.normSq D : ℂ) + (Ab' δ (1-x) : ℂ) * (v1 * (starRingEnd ℂ) D) := by
      unfold G'; rw [← hD, z, ← mc]; push_cast; ring
    rw [e]
    refine half _ _ _ b0 h1 n1 (slope _ (by linarith)) ?_
    by_cases c : x ≤ 1 - δ/4
    · exact Or.inl (fast x (by linarith) c)
    · exact Or.inr (close _ (by linarith))

/-- the turn from `w` to `z`, in half-turns, in `(-1, 1]` -/
noncomputable def turn (w z : ℂ) : ℝ := Complex.arg (z * (starRingEnd ℂ) w) / π

theorem dir_turn {w z : ℂ} (hw : ‖w‖ = 1) (z0 : z ≠ 0) : dir (turn w z) * w = z / (‖z‖ : ℂ) := by
  have n0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 z0).ne'
  have key := Complex.norm_mul_exp_arg_mul_I (z * (starRingEnd ℂ) w)
  rw [norm_mul, Complex.norm_conj, hw, mul_one] at key
  have ww : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have d : dir (turn w z) = Complex.exp ((Complex.arg (z * (starRingEnd ℂ) w) : ℂ) * Complex.I) := by
    unfold dir turn; congr 2
    push_cast
    field_simp
  rw [eq_div_iff n0, d]
  linear_combination w * key + z * ww

theorem turn_slit_smooth {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) {w : ℂ} (h : NotOpp (f x) w) :
    ContDiffAt ℝ ∞ (fun x => turn w (f x)) x := by
  unfold turn
  refine ContDiffAt.div_const ?_ _
  have e : (fun x => Complex.arg (f x * (starRingEnd ℂ) w))
      = fun x => (Complex.log (f x * (starRingEnd ℂ) w)).im := by
    funext x; rw [Complex.log_im]
  rw [e]
  have l : ContDiffAt ℝ ∞ Complex.log (f x * (starRingEnd ℂ) w) :=
    (Complex.contDiffAt_log h).restrict_scalars ℝ
  exact Complex.imCLM.contDiff.contDiffAt.comp x (l.comp x (hf.mul contDiffAt_const))

end Cut
end Lattice
