/- **`Cut.Doubles` is true**, hence `OpenCurve`: `34 alpha(K) <= 9 Len(K)` for every nontrivial knot, from the two
published theorems alone. -/
import Lattice.CutDoubles
import Lattice.CutDone

open Ropelength Real Set Topology

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cell_surj cc)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### Angles between two chords -/

theorem Ab'_zero_ge {δ : ℝ} (δ0 : 0 < δ) {y : ℝ} (h : δ ≤ y) : Ab' δ y = 0 := by
  have cont : Continuous (Ab' δ) := (Ab'_smooth (δ := δ)).continuous
  have z : Set.EqOn (Ab' δ) (fun _ => 0) (Set.Ioi δ) := fun x hx => Ab'_zero_far δ δ0 hx
  have := z.closure cont continuous_const
  rw [closure_Ioi] at this
  exact this h

section angles
variable (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100)

include small in
/-- if two chords, one of them perhaps reversed, make an angle of less than `5/8` half-turns, the directions of the
pieces differ by that angle -/
theorem turn_mod (j k : ℤ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (z : ℂ)
    (hz : z = (τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)) (im : 0 < (σ:ℝ) * z.im) (re : -(‖z‖/4) < z.re) :
    ∃ m : ℤ, 0 < (σ:ℝ) * (am P o k - am P o j) - m ∧ (σ:ℝ) * (am P o k - am P o j) - m < 5/8 := by
  have z0 : z ≠ 0 := fun h => by rw [h] at im; simp at im
  have nz : 0 < ‖z‖ := norm_pos_iff.2 z0
  set θ : ℝ := Complex.arg z / π with hθ
  have pp := pi_pos
  have narrow : |Complex.arg z| < 5*π/8 := by
    by_contra c
    push_neg at c
    have a : Real.cos |Complex.arg z| ≤ Real.cos (5*π/8) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi z) c
    have b : Real.cos (5*π/8) = -Real.sin (π/8) := by
      rw [show 5*π/8 = π/8 + π/2 by ring, Real.cos_add_pi_div_two]
    have d : 2/π * (π/8) ≤ Real.sin (π/8) := Real.mul_le_sin (by positivity) (by linarith)
    have e : 2/π * (π/8) = 1/4 := by field_simp; ring
    rw [Real.cos_abs, Complex.cos_arg z0, b] at a
    have : z.re / ‖z‖ ≤ -(1/4) := by linarith
    rw [div_le_iff₀ nz] at this
    linarith
  have sgn : 0 < (σ:ℝ) * Complex.arg z ∧ (σ:ℝ) * Complex.arg z = |Complex.arg z| := by
    have key : 0 < (σ:ℝ) * Complex.arg z := by
      rcases hσ with h | h <;> rw [h] at im ⊢ <;> push_cast at im ⊢
      · rw [one_mul] at im ⊢
        have a := Complex.arg_nonneg_iff.2 im.le
        refine lt_of_le_of_ne a fun e => ?_
        have := (Complex.arg_eq_zero_iff.1 e.symm).2
        linarith
      · have a : z.im < 0 := by linarith
        have := Complex.arg_neg_iff.2 a
        linarith
    refine ⟨key, ?_⟩
    rcases hσ with h | h <;> rw [h] at key ⊢ <;> push_cast at key ⊢
    · rw [one_mul] at key ⊢; rw [abs_of_pos key]
    · rw [abs_of_neg (by linarith)]; ring
  have D0 : ∀ q, 0 < ‖Dv P o q‖ := fun q => norm_pos_iff.2 (Dv_ne P o small q)
  have dA : ∀ q, dir (am P o q) = Dv P o q / (‖Dv P o q‖ : ℂ) := fun q =>
    dir_al_step P o small q (dir_al P o small (q-1))
  have dθ : dir θ = z / (‖z‖ : ℂ) := by
    have p := Complex.norm_mul_exp_arg_mul_I z
    rw [eq_div_iff (by exact_mod_cast nz.ne'), mul_comm]
    have : dir θ = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      unfold dir; rw [hθ]; congr 1; push_cast; field_simp
    rw [this]; exact p
  have τn : ‖z‖ = ‖Dv P o k‖ * ‖Dv P o j‖ := by
    rw [hz, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real]
    rcases hτ with h | h <;> rw [h] <;> simp
  set x : ℝ := am P o k - am P o j - θ with hx
  have dx : dir x = (τ:ℂ) := by
    have e : dir (am P o k) = dir x * dir θ * dir (am P o j) := by
      rw [← dir_add', ← dir_add']; congr 1; rw [hx]; ring
    rw [dA, dA, dθ, τn, hz] at e
    have nk : (‖Dv P o k‖ : ℂ) ≠ 0 := by exact_mod_cast (D0 k).ne'
    have nj : (‖Dv P o j‖ : ℂ) ≠ 0 := by exact_mod_cast (D0 j).ne'
    have dk : Dv P o k ≠ 0 := Dv_ne P o small k
    have sq : Dv P o j * (starRingEnd ℂ) (Dv P o j) = (‖Dv P o j‖ : ℂ) * (‖Dv P o j‖ : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have one : dir x * (τ:ℂ) = 1 := by
      have : Dv P o k / (‖Dv P o k‖ : ℂ) = (dir x * (τ:ℂ)) * (Dv P o k / (‖Dv P o k‖ : ℂ)) := by
        conv_lhs => rw [e]
        push_cast
        field_simp
        linear_combination (dir x * (τ:ℂ)) * sq
      have ne : Dv P o k / (‖Dv P o k‖ : ℂ) ≠ 0 := div_ne_zero dk nk
      exact (mul_right_cancel₀ ne (by rw [one_mul]; exact this)).symm
    have ττ : (τ:ℂ) * (τ:ℂ) = 1 := by rcases hτ with h | h <;> rw [h] <;> simp
    linear_combination (τ:ℂ) * one - dir x * ττ
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x = m := by
    have two : dir (x + x) = 1 := by
      rw [dir_add', dx]
      rcases hτ with h | h <;> rw [h] <;> simp
    unfold dir at two
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 two
    refine ⟨m, ?_⟩
    have := congrArg Complex.im hm
    simp at this
    exact mul_left_cancel₀ pp.ne' (by linear_combination this/2)
  refine ⟨σ * m, ?_⟩
  have val : (σ:ℝ) * (am P o k - am P o j) - ((σ * m : ℤ) : ℝ) = (σ:ℝ) * θ := by
    push_cast; rw [← hm, hx]; ring
  have v : (σ:ℝ) * θ = |Complex.arg z| / π := by rw [hθ, ← sgn.2]; ring
  rw [val, v]
  refine ⟨?_, ?_⟩
  · rw [← sgn.2]; exact div_pos sgn.1 pp
  · rw [div_lt_iff₀ pp]; linarith

include small in
/-- the dot product of two chords is that of the chords without offsets, up to a little -/
theorem dot_near (j k : ℤ) : |dt (Dv P o j) (Dv P o k)
    - dt ((u (cout P (p P j)) - u (cin P (p P j)))/2) ((u (cout P (p P k)) - u (cin P (p P k)))/2)| ≤ 1/20 := by
  set N := (u (cout P (p P j)) - u (cin P (p P j)))/2 with hN
  set M := (u (cout P (p P k)) - u (cin P (p P k)))/2 with hM
  set e := Dv P o j - N with he
  set e' := Dv P o k - M with he'
  have a : ‖e‖ ≤ 1/50 := Dv_near P o small j
  have b : ‖e'‖ ≤ 1/50 := Dv_near P o small k
  have nN : ‖N‖ ≤ 1 := (axis_facts _ _ (cin_hor P _) (cout_hor P _) (piece_dirs P j)).2
  have nM : ‖M‖ ≤ 1 := (axis_facts _ _ (cin_hor P _) (cout_hor P _) (piece_dirs P k)).2
  have val : dt (Dv P o j) (Dv P o k) - dt N M = dt N e' + dt e M + dt e e' := by
    have x : Dv P o j = N + e := by rw [he]; ring
    have y : Dv P o k = M + e' := by rw [he']; ring
    rw [x, y]; unfold dt; simp only [Complex.add_re, Complex.add_im]; ring
  rw [val]
  have h1 := (dot_le N e').trans (mul_le_mul nN b (norm_nonneg _) zero_le_one)
  have h2 := (dot_le e M).trans (mul_le_mul a nM (norm_nonneg _) (by norm_num))
  have h3 := (dot_le e e').trans (mul_le_mul a b (norm_nonneg _) (by norm_num))
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_right (abs_add_le _ _) _).trans ?_
  linarith

include small in
theorem Dv_norm (j : ℤ) : 17/25 ≤ ‖Dv P o j‖ := by
  set N := (u (cout P (p P j)) - u (cin P (p P j)))/2 with hN
  have a : ‖Dv P o j - N‖ ≤ 1/50 := Dv_near P o small j
  have b : 7/10 ≤ ‖N‖ := by
    have key : ∀ e s : Step, e.val < 4 → s.val < 4 → e ≠ s →
        2 ≤ ((hv s).1 - (hv e).1)^2 + ((hv s).2 - (hv e).2)^2 := by decide
    have h := key _ _ (cin_hor P (p P j)) (cout_hor P (p P j)) (piece_dirs P j)
    have h' : (2:ℝ) ≤ (((hv (cout P (p P j))).1 : ℝ) - (hv (cin P (p P j))).1)^2
        + (((hv (cout P (p P j))).2 : ℝ) - (hv (cin P (p P j))).2)^2 := by exact_mod_cast h
    have sq : 1/2 ≤ ‖N‖^2 := by
      have e : ‖N‖^2 = ((((hv (cout P (p P j))).1 : ℝ) - (hv (cin P (p P j))).1)^2
          + (((hv (cout P (p P j))).2 : ℝ) - (hv (cin P (p P j))).2)^2) / 4 := by
        rw [← Complex.normSq_eq_norm_sq, hN]
        unfold u Complex.normSq
        simp [Complex.div_re, Complex.div_im]
        ring
      rw [e]; linarith
    nlinarith [norm_nonneg N]
  have := norm_sub_norm_le N (Dv P o j)
  rw [norm_sub_rev] at this
  linarith

end angles

/-! ### The heights at a double point -/

section phase
variable (i : ℕ) (t : ℕ → ℝ) (f : Free P t) (δ : ℝ) (δ0 : 0 < δ) (δ4 : δ ≤ 1/200)

/-- the offsets for the constant number `i` -/
noncomputable def oo : ℤ → ℝ := off P ((i:ℤ)+1) t

include f in
theorem oo_small : ∀ j, |oo P i t j| ≤ 1/100 := off_small P _ f
theorem oo_per : Function.Periodic (oo P i t) (N P) := off_per P _ t

noncomputable def Fr : Front (N P) :=
  front P (oo P i t) δ (oo_small P i t f) δ0 (δ4.trans (by norm_num)) (oo_per P i t) i

/-- the height of the piece `j` at a double point, in the structure `σ` -/
noncomputable def ht (σ : ℤ) (j : ℤ) : ℝ := (Hn P σ ((i:ℤ)+1) (cell P (p P j)) : ℝ)/4
  + (σ:ℝ) * (am P (oo P i t) j - (nq P (oo P i t) j : ℝ)/4)

include f in
theorem nq_val (j : ℤ) : ∃ k : ℤ, nq P (oo P i t) j = P.dirq (cell P (p P j)) + 8 * k
    ∧ |am P (oo P i t) j - (nq P (oo P i t) j : ℝ)/4| < 1/16 := by
  obtain ⟨k, h⟩ := am_near P (oo P i t) (oo_small P i t f) j
  have e : nq P (oo P i t) j = P.dirq (cell P (p P j)) + 8 * k := by
    unfold nq
    rw [round_eq, Int.floor_eq_iff]
    have := abs_lt.1 h
    push_cast; constructor <;> linarith [this.1, this.2]
  refine ⟨k, e, ?_⟩
  have h' : |4 * am P (oo P i t) j - (nq P (oo P i t) j : ℝ)| < 1/4 := by rw [e]; push_cast; exact h
  have := abs_lt.1 h'
  rw [abs_lt]; constructor <;> linarith [this.1, this.2]

include f in
/-- the two lifts in the middle of a piece -/
theorem lifts_mid (j : ℤ) {s : ℝ} (s0 : δ ≤ s) (s1 : s ≤ 1 - δ) :
    (Fr P i t f δ δ0 δ4).hR (2*j+s) = ht P i t 1 j ∧ (Fr P i t f δ δ0 δ4).hL (2*j+s) = ht P i t (-1) j
      ∧ (Fr P i t f δ δ0 δ4).height0 (2*j+s) = (Mc P (p P j) : ℝ)/2
      ∧ (Fr P i t f δ δ0 δ4).c (2*j+s) = g P (oo P i t) δ j s := by
  set F := Fr P i t f δ δ0 δ4 with hF
  set o := oo P i t with ho
  have small : ∀ j, |o j| ≤ 1/100 := oo_small P i t f
  have mem : 2*(j:ℝ)+s ∈ Icc (2*(j:ℝ)) (2*j+1) := ⟨by linarith, by linarith⟩
  have es : 2*(j:ℝ)+s - 2*j = s := by ring
  -- in the middle the direction is that of the chord
  have mid : a P o δ j s = am P o j := by
    have g1 : g' P o δ j s = Dv P o j * ((beta δ s / Ib δ : ℝ) : ℂ) := by
      unfold g' G'
      rw [Ab'_zero_ge δ0 s0, Ab'_zero_ge δ0 (y := 1-s) (by linarith)]; unfold Dv; simp
    have b0 : 0 < beta δ s / Ib δ :=
      div_pos (beta_pos δ0 (by linarith) (by linarith)) (Ib_pos δ0 (δ4.trans (by norm_num)))
    have D0 := Dv_ne P o small j
    have z : turn (Dv P o j) (Dv P o j) = 0 := by
      unfold turn
      rw [Complex.mul_conj, Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg _), zero_div]
    unfold a
    rw [g1, turn_scale_right b0, z, add_zero]
  have eR : F.hR (2*j+s) = 1 * (a P o δ j s + (F.kR j : ℝ)) := by
    unfold Front.hR Front.lift
    rw [zig_even (F.l_h1 1 F.kR) (F.l_h2 1 F.kR) j mem, es]; rfl
  have eL : F.hL (2*j+s) = (-1) * (a P o δ j s + (F.kL j : ℝ)) := by
    unfold Front.hL Front.lift
    rw [zig_even (F.l_h1 (-1) F.kL) (F.l_h2 (-1) F.kL) j mem, es]; rfl
  have ez : F.height0 (2*j+s) = (Mc P (p P j) : ℝ)/2 := by
    unfold Front.height0
    rw [zig_even F.z_h1 F.z_h2 j mem, es]; rfl
  have ec : F.c (2*j+s) = g P o δ j s := by
    unfold Front.c
    rw [zig_even F.g_h1 F.g_h2 j mem, es]; rfl
  refine ⟨?_, ?_, ez, ec⟩
  all_goals
    obtain ⟨k, hk, -⟩ := nq_val P i t f j
    rw [← ho] at hk
    have c1 : (((i:ℤ)+1 : ℤ) : ℝ) - 1 < 4 * cc i := by unfold cc; push_cast; linarith
    have c2 : 4 * cc i ≤ (((i:ℤ)+1 : ℤ) : ℝ) := by unfold cc; push_cast; linarith
  · have h := height_eq 1 (Mc P (p P j)) (P.dirq (cell P (p P j))) (cc i) _ c1 c2
    have kR : F.kR j = ⌈cc i + (Mc P (p P j) : ℝ)/4 - (P.dirq (cell P (p P j)) : ℝ)/4⌉ - 2 * k := by
      change ⌈cc i + (Mc P (p P j) : ℝ) / 4 - (nq P o j : ℝ) / 4⌉ = _
      rw [← Int.ceil_sub_intCast, hk]; congr 1; push_cast; ring
    have e : cc i + (Mc P (p P j) : ℝ)/2/2 - ((1:ℤ):ℝ) * (((P.dirq (cell P (p P j)) : ℤ) : ℝ)/4)
        = cc i + (Mc P (p P j) : ℝ)/4 - (P.dirq (cell P (p P j)) : ℝ)/4 := by push_cast; ring
    unfold height at h
    rw [e] at h
    rw [eR, mid, kR]
    unfold ht Hn
    rw [← ho]
    change _ = ((Mc P (p P j) + ((i:ℤ)+1) + (1 * (P.dirq (cell P (p P j)) : ℤ) - Mc P (p P j) - ((i:ℤ)+1)) % 4 : ℤ) : ℝ)/4
      + _
    rw [← h, hk]; push_cast; ring
  · have h := height_eq (-1) (Mc P (p P j)) (P.dirq (cell P (p P j))) (cc i) _ c1 c2
    have kL : F.kL j = -(⌈cc i + (Mc P (p P j) : ℝ)/4 + (P.dirq (cell P (p P j)) : ℝ)/4⌉ + 2 * k) := by
      change -⌈cc i + (Mc P (p P j) : ℝ) / 4 + (nq P o j : ℝ) / 4⌉ = _
      rw [← Int.ceil_add_intCast, hk]; congr 2; push_cast; ring
    have e : cc i + (Mc P (p P j) : ℝ)/2/2 - ((-1:ℤ):ℝ) * (((P.dirq (cell P (p P j)) : ℤ) : ℝ)/4)
        = cc i + (Mc P (p P j) : ℝ)/4 + (P.dirq (cell P (p P j)) : ℝ)/4 := by push_cast; ring
    unfold height at h
    rw [e] at h
    rw [eL, mid, kL]
    unfold ht Hn
    rw [← ho]
    change _ = ((Mc P (p P j) + ((i:ℤ)+1) + ((-1) * (P.dirq (cell P (p P j)) : ℤ) - Mc P (p P j) - ((i:ℤ)+1)) % 4
      : ℤ) : ℝ)/4 + _
    rw [← h, hk]; push_cast; ring

include f in
/-- the facts about the order of two heights -/
theorem ht_facts (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (j k : ℤ)
    (M2 : P.M (cell P (p P j)) + 2 ≤ P.M (cell P (p P k))) :
    (-(3/8) < ht P i t σ k - ht P i t σ j) ∧
    (Hn P σ ((i:ℤ)+1) (cell P (p P j)) < Hn P σ ((i:ℤ)+1) (cell P (p P k)) → ht P i t σ j < ht P i t σ k) ∧
    (P.M (cell P (p P j)) + 4 ≤ P.M (cell P (p P k)) → ht P i t σ j < ht P i t σ k) ∧
    (∀ m : ℤ, 0 < (σ:ℝ) * (am P (oo P i t) k - am P (oo P i t) j) - m →
      (σ:ℝ) * (am P (oo P i t) k - am P (oo P i t) j) - m < 5/8 → ht P i t σ j < ht P i t σ k) := by
  obtain ⟨a, ha, ea⟩ := nq_val P i t f j
  obtain ⟨b, hb, eb⟩ := nq_val P i t f k
  have small : ∀ x : ℝ, |x| < 1/16 → |(σ:ℝ) * x| < 1/16 := fun x h => by
    rcases hσ with s | s <;> rw [s] <;> simpa using h
  have e1 := abs_lt.1 (small _ ea)
  have e2 := abs_lt.1 (small _ eb)
  set H0 := Hn P σ ((i:ℤ)+1) (cell P (p P j)) with h0
  set H1 := Hn P σ ((i:ℤ)+1) (cell P (p P k)) with h1
  have lb : H1 - H0 ≥ -1 := by
    rw [h0, h1]; unfold Hn; omega
  have lb' : (-1:ℝ) ≤ (H1:ℝ) - H0 := by exact_mod_cast lb
  have gt : -(3/8) < ht P i t σ k - ht P i t σ j := by
    unfold ht; rw [← h0, ← h1]; linarith
  have up : H0 < H1 → ht P i t σ j < ht P i t σ k := fun h => by
    have : (H0:ℝ) + 1 ≤ H1 := by exact_mod_cast (show H0 + 1 ≤ H1 by omega)
    unfold ht; rw [← h0, ← h1]; linarith
  refine ⟨gt, up, fun h => up (by rw [h0, h1]; unfold Hn; omega), fun m m0 m1 => ?_⟩
  -- the difference of the heights is the angle plus an integer
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ht P i t σ k - ht P i t σ j
      = ((σ:ℝ) * (am P (oo P i t) k - am P (oo P i t) j) - m) + z := by
    have q : ∀ (c : P.Cell') (q : ℤ), (4:ℤ) ∣ Hn P σ ((i:ℤ)+1) c - σ * P.dirq c := fun c _ => by
      unfold Hn; omega
    obtain ⟨x, hx⟩ := q (cell P (p P j)) 0
    obtain ⟨y, hy⟩ := q (cell P (p P k)) 0
    rw [← h0] at hx
    rw [← h1] at hy
    have X : (H0:ℝ) = (σ:ℝ) * P.dirq (cell P (p P j)) + 4 * x := by
      exact_mod_cast (show H0 = σ * P.dirq (cell P (p P j)) + 4 * x by omega)
    have Y : (H1:ℝ) = (σ:ℝ) * P.dirq (cell P (p P k)) + 4 * y := by
      exact_mod_cast (show H1 = σ * P.dirq (cell P (p P k)) + 4 * y by omega)
    have A : (nq P (oo P i t) j : ℝ) = P.dirq (cell P (p P j)) + 8 * a := by rw [ha]; push_cast; ring
    have B : (nq P (oo P i t) k : ℝ) = P.dirq (cell P (p P k)) + 8 * b := by rw [hb]; push_cast; ring
    refine ⟨y - x - σ * (2*b - 2*a) + m, ?_⟩
    unfold ht; rw [← h0, ← h1, X, Y, A, B]; push_cast; ring
  have z0 : 0 ≤ z := by
    by_contra c
    have : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith
  have : (0:ℝ) ≤ z := by exact_mod_cast z0
  linarith

/-- two points on opposite sides of a line: the two turning signs differ -/
theorem opposite (a b : ℤ) (u v c : ℝ) (c0 : 0 < c) (c1 : c < 1) (m : (1-c)*u + c*v = 0) (h1 : 0 < (a:ℝ)*u)
    (h2 : 0 < (b:ℝ)*v) : a * b < 0 := by
  have uv : u * v ≤ 0 := by
    have e : c * (u * v) = -((1-c) * (u*u)) := by linear_combination u * m
    have : c * (u*v) ≤ 0 := by
      rw [e]; exact neg_nonpos.2 (mul_nonneg (by linarith) (mul_self_nonneg _))
    exact nonpos_of_mul_nonpos_right this c0
  have p : 0 < ((a:ℝ) * b) * (u*v) := by
    have := mul_pos h1 h2
    rwa [show (a:ℝ)*u*(b*v) = ((a:ℝ)*b)*(u*v) by ring] at this
  have : (a:ℝ) * b < 0 := by
    by_contra h
    exact absurd p (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h) uv))
  exact_mod_cast this

/-! ### The repaired points -/

/-- `w` is the point of the upper strand where the chain `x` crosses -/
def IsCr (x : P.State) (w : ℤ × ℝ) : Prop :=
  0 ≤ w.1 ∧ w.1 < N P ∧ cell P (p P w.1) = (P.st x (istar P ((i:ℤ)+1) x)).2.1 ∧ 0 < w.2 ∧ w.2 < 1 ∧
    ∃ (k : ℤ) (r : ℝ), cell P (p P k) = (P.st x (istar P ((i:ℤ)+1) x)).1 ∧ 0 < r ∧ r < 1 ∧
      g P (oo P i t) δ w.1 w.2 = g P (oo P i t) δ k r

/-- the chains that may need a repair in the structure `σ` -/
noncomputable def Xs (σ : ℤ) : Finset P.State := P.fulls.filter fun x =>
  s1 P x = -σ ∧ s0 P x ≠ s1 P x ∧ ∀ k < P.size x, Wn P σ ((i:ℤ)+1) (P.st x k)

open Classical in
noncomputable def pt1 (x : P.State) : Finset (ℤ × ℝ) :=
  if h : ∃ w, IsCr P i t δ x w then {h.choose} else ∅

noncomputable def Ws (σ : ℤ) : Finset (ℤ × ℝ) := (Xs P i σ).biUnion (pt1 P i t δ)

theorem mem_Ws {σ : ℤ} {w : ℤ × ℝ} (h : w ∈ Ws P i t δ σ) : ∃ x ∈ Xs P i σ, IsCr P i t δ x w := by
  classical
  obtain ⟨x, hx, hw⟩ := Finset.mem_biUnion.1 h
  refine ⟨x, hx, ?_⟩
  unfold pt1 at hw
  split at hw
  next e => rw [Finset.mem_singleton.1 hw]; exact e.choose_spec
  next => exact absurd hw (Finset.notMem_empty _)

theorem card_Ws (σ : ℤ) : (Ws P i t δ σ).card ≤ (Xs P i σ).card := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  have : ∀ x ∈ Xs P i σ, (pt1 P i t δ x).card ≤ 1 := fun x _ => by
    unfold pt1; split <;> simp
  exact (Finset.sum_le_sum this).trans (by simp)

variable (tf : TripleFree P (oo P i t)) (clear : Clear P (oo P i t) δ)

include f in
theorem oo_sep : Sepd P (oo P i t) := off_sep P _ f

include f δ0 δ4 clear in
/-- a double point of two pieces is a crossing of their chords -/
theorem chords {j k : ℤ} (ne : ¬(N P : ℤ) ∣ k - j) {s r : ℝ} (s0 : 0 < s) (s1' : s < 1) (r0 : 0 < r) (r1 : r < 1)
    (e : g P (oo P i t) δ j s = g P (oo P i t) δ k r) :
    (δ ≤ s ∧ s ≤ 1 - δ) ∧ (δ ≤ r ∧ r ≤ 1 - δ) ∧ pc P (oo P i t) j (Bb δ s) = pc P (oo P i t) k (Bb δ r)
      ∧ (0 < Bb δ s ∧ Bb δ s < 1) ∧ (0 < Bb δ r ∧ Bb δ r < 1) := by
  have small := oo_small P i t f
  have per := oo_per P i t
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  have a := middle P _ small δ δ0 δ4 clear per ne s0 s1' r0 r1 e
  have ne' : ¬(N P : ℤ) ∣ j - k := fun h => ne (by rw [← neg_sub]; exact h.neg_right)
  have b := middle P _ small δ δ0 δ4 clear per ne' r0 r1 s0 s1' e.symm
  have onc : ∀ (q : ℤ) (x : ℝ), δ ≤ x → x ≤ 1 - δ → g P (oo P i t) δ q x = pc P (oo P i t) q (Bb δ x) := by
    intro q x u v
    unfold g pc Dv
    exact G_mid δ0 u v
  have pos : ∀ x : ℝ, 0 < x → x < 1 → 0 < Bb δ x ∧ Bb δ x < 1 := by
    intro x u v
    have p := Bb_strict δ0 d4 le_rfl u v.le
    have q := Bb_strict δ0 d4 u.le v le_rfl
    rw [Bb_zero] at p
    rw [Bb_one δ0 d4] at q
    exact ⟨p, q⟩
  refine ⟨a, b, ?_, pos s s0 s1', pos r r0 r1⟩
  rw [← onc j s a.1 a.2, ← onc k r b.1 b.2]; exact e

include f δ0 δ4 clear in
/-- a crossing point of a chain is determined -/
theorem cross_unique {x : P.State} {σ : ℤ} (hx : x ∈ Xs P i σ) {w w' : ℤ × ℝ}
    (h : IsCr P i t δ x w) (h' : IsCr P i t δ x w') : w = w' := by
  have small := oo_small P i t f
  have per := oo_per P i t
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  obtain ⟨a0, a1, ac, s0', s1', k, r, kc, r0, r1, e⟩ := h
  obtain ⟨b0, b1, bc, s0'', s1'', k', r', kc', r0', r1', e'⟩ := h'
  unfold Xs at hx
  rw [Finset.mem_filter] at hx
  obtain ⟨full, -, ne01, -⟩ := hx
  have full' : P.Full x := (Finset.mem_filter.1 full).2
  set m := (i:ℤ)+1 with hm
  set k0 := istar P m x with hk0
  have klt : k0 < P.size x := istar_lt P m x
  set y := P.st x k0 with hy
  have ab : P.IsAbove y := (P.good_of_lt full'.1 klt).1
  obtain ⟨nc, nd⟩ := above_nr P ab
  -- the two pieces
  have jj : w.1 = w'.1 := by
    have d := p_cell P (ac.trans bc.symm)
    have : w'.1 - w.1 = 0 := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; omega)
    omega
  have dk : (N P : ℤ) ∣ w.1 - pj P y.2.1 := p_cell P ((pj_spec P nd).trans ac.symm)
  have dj : (N P : ℤ) ∣ k - pj P y.1 := p_cell P ((pj_spec P nc).trans kc.symm)
  have dj' : (N P : ℤ) ∣ k' - pj P y.1 := p_cell P ((pj_spec P nc).trans kc'.symm)
  have ne : ¬(N P : ℤ) ∣ k - w.1 := fun h => by
    have c := cell_p_mod P h
    rw [ac, kc] at c
    have := ab.2.1
    rw [c] at this; omega
  have ne' : ¬(N P : ℤ) ∣ k' - w'.1 := fun h => by
    have c := cell_p_mod P h
    rw [bc, kc'] at c
    have := ab.2.1
    rw [c] at this; omega
  obtain ⟨-, -, E, B, C⟩ := chords P i t f δ δ0 δ4 clear ne s0' s1' r0 r1 e
  obtain ⟨-, -, E', B', C'⟩ := chords P i t f δ δ0 δ4 clear ne' s0'' s1'' r0' r1' e'
  have pgk : ∀ (a b : ℤ), (N P : ℤ) ∣ b - a → pc P (oo P i t) b = pc P (oo P i t) a := fun a b h =>
    pc_per P _ per h
  rw [← jj] at E'
  rw [pgk _ _ dk, pgk _ _ dj] at E
  rw [pgk _ _ dk, pgk _ _ dj'] at E'
  -- the two chords are not parallel, by the sides
  have sides := sides_of P (oo P i t) small m f (by rfl) full'.1 klt
  rw [← hy] at sides
  have opp : lin P (oo P i t) y * lout P (oo P i t) y < 0 := by
    have l0 := lam_cases P m x k0 full'.1
    have l1 := lam_cases P m x (k0+1) full'.1
    have v0 : lam P m x k0 = s0 P x := by unfold lam; rw [← hk0, if_pos le_rfl]
    have v1 : lam P m x (k0+1) = s1 P x := by unfold lam; rw [← hk0, if_neg (by omega)]
    obtain ⟨p, q⟩ := sides
    rw [v0] at p l0
    rw [v1] at q l1
    have : s0 P x = -s1 P x := by omega
    rw [this] at p
    push_cast at p
    rcases l1 with h | h <;> rw [h] at p q <;> push_cast at p q
    · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have nz : cr (Dv P (oo P i t) (pj P y.1)) (Dv P (oo P i t) (pj P y.2.1)) ≠ 0 := by
    intro c
    have key : lout P (oo P i t) y - lin P (oo P i t) y
        = (if y.2.2 then 1 else -1) * cr (Dv P (oo P i t) (pj P y.1)) (Dv P (oo P i t) (pj P y.2.1)) := by
      unfold lout lin Cin Eout cr Dv
      split <;> simp only [Complex.sub_re, Complex.sub_im] <;> ring
    rw [c, mul_zero] at key
    have : lout P (oo P i t) y = lin P (oo P i t) y := by linarith
    rw [this] at opp
    exact absurd opp (not_lt.2 (mul_self_nonneg _))
  have bb : Bb δ w.2 = Bb δ w'.2 := by
    set A := Bb δ w.2
    set A' := Bb δ w'.2
    have E2 : Dv P (oo P i t) (pj P y.2.1) * ((A - A' : ℝ) : ℂ)
        = Dv P (oo P i t) (pj P y.1) * ((Bb δ r - Bb δ r' : ℝ) : ℂ) := by
      unfold pc at E E'
      push_cast
      linear_combination E - E'
    have rr := congrArg Complex.re E2
    have ii := congrArg Complex.im E2
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      add_zero, zero_add] at rr ii
    have : (A - A') * cr (Dv P (oo P i t) (pj P y.1)) (Dv P (oo P i t) (pj P y.2.1)) = 0 := by
      unfold cr
      linear_combination (Dv P (oo P i t) (pj P y.1)).re * ii - (Dv P (oo P i t) (pj P y.1)).im * rr
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h nz
  have ss : w.2 = w'.2 := by
    rcases lt_trichotomy w.2 w'.2 with h | h | h
    · exact absurd bb (Bb_strict δ0 d4 s0'.le h s1''.le).ne
    · exact h
    · exact absurd bb (Bb_strict δ0 d4 s0''.le h s1'.le).ne'
  exact Prod.ext jj ss

/-- the common point of two chords, seen from the first one -/
theorem chord_meet (o : ℤ → ℝ) (j k : ℤ) (a b : ℝ) (E : pc P o j a = pc P o k b) :
    (1 - b) * cr (Dv P o j) (Fp P o (k-1) - Fp P o (j-1)) + b * cr (Dv P o j) (Fp P o k - Fp P o (j-1)) = 0 := by
  have v : Dv P o j * ((a : ℝ) : ℂ) = ((1 - b : ℝ) : ℂ) * (Fp P o (k-1) - Fp P o (j-1))
      + ((b : ℝ) : ℂ) * (Fp P o k - Fp P o (j-1)) := by
    unfold pc at E
    unfold Dv at E ⊢
    push_cast
    linear_combination E
  have rr := congrArg Complex.re v
  have ii := congrArg Complex.im v
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at rr ii
  unfold cr
  linear_combination (Dv P o j).im * rr - (Dv P o j).re * ii

include f δ0 δ4 in
theorem main_common {j k : ℤ} (below : P.M (cell P (p P j)) + 2 ≤ P.M (cell P (p P k)))
    (same : site P (p P j) = site P (p P k)) {s r : ℝ} (s0' : 0 < s) (s1' : s < 1) (r0 : 0 < r) (r1 : r < 1)
    (e : g P (oo P i t) δ j s = g P (oo P i t) δ k r) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (f4 : ¬P.M (cell P (p P j)) + 4 ≤ P.M (cell P (p P k))) (C : 0 < Bb δ r ∧ Bb δ r < 1)
    (meet : (1 - Bb δ r) * cr (Dv P (oo P i t) j) (Fp P (oo P i t) (k-1) - Fp P (oo P i t) (j-1))
      + Bb δ r * cr (Dv P (oo P i t) j) (Fp P (oo P i t) k - Fp P (oo P i t) (j-1)) = 0)
    (common : P.fout (cell P (p P j)) = P.fout (cell P (p P k)) ∨ P.fout (cell P (p P j)) = P.fin (cell P (p P k))
      ∨ P.fin (cell P (p P j)) = P.fin (cell P (p P k)) ∨ P.fin (cell P (p P j)) = P.fout (cell P (p P k))) :
    ht P i t σ j < ht P i t σ k ∨ ∃ x ∈ Xs P i σ, IsCr P i t δ x (res P k, r) := by
  set o := oo P i t with ho
  set m := (i:ℤ)+1 with hm
  have small : ∀ j, |o j| ≤ 1/100 := oo_small P i t f
  have per : Function.Periodic o (N P) := oo_per P i t
  have ne : ¬(N P : ℤ) ∣ k - j := fun h => by
    have := cell_p_mod P h
    rw [this] at below; omega
  obtain ⟨-, up, far, turned⟩ := ht_facts P i t f σ hσ j k below
  have A : P.Above (cell P (p P j)) (cell P (p P k)) := ⟨same, by omega, by omega⟩
  set c := cell P (p P j) with hc
  set d := cell P (p P k) with hd
  obtain ⟨nc, nd⟩ := above_nr P A
  have dj : (N P : ℤ) ∣ pj P c - j := p_cell P (hc.symm.trans (pj_spec P nc).symm)
  have dk : (N P : ℤ) ∣ pj P d - k := p_cell P (hd.symm.trans (pj_spec P nd).symm)
  have Pj : pc P o (pj P c) = pc P o j := pc_per P o per dj
  have Pk : pc P o (pj P d) = pc P o k := pc_per P o per dk
  have Dj : Dv P o (pj P c) = Dv P o j := by
    obtain ⟨q, hq⟩ := dj
    have p' : Function.Periodic (Dv P o) (N P : ℤ) := Dv_per P o per
    have := p'.int_mul q j
    simp only [Int.cast_id] at this
    rwa [show j + q * (N P:ℤ) = pj P c by rw [mul_comm]; omega] at this
  have Dk : Dv P o (pj P d) = Dv P o k := by
    obtain ⟨q, hq⟩ := dk
    have p' : Function.Periodic (Dv P o) (N P : ℤ) := Dv_per P o per
    have := p'.int_mul q k
    simp only [Int.cast_id] at this
    rwa [show k + q * (N P:ℤ) = pj P d by rw [mul_comm]; omega] at this
  have nrm : 0 < ‖Dv P o j‖ := norm_pos_iff.2 (Dv_ne P o small j)
  have long : 46/100 ≤ ‖Dv P o j‖ * ‖Dv P o k‖ := by
    have := mul_le_mul (Dv_norm P o small j) (Dv_norm P o small k) (by norm_num) nrm.le
    linarith
  have znorm : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
      ‖(τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)‖ = ‖Dv P o j‖ * ‖Dv P o k‖ := fun τ h => by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real]
    rcases h with h | h <;> rw [h] <;> simp [mul_comm]
  have zre : ∀ τ : ℝ, ((τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)).re = τ * dt (Dv P o j) (Dv P o k) :=
    fun τ => by
      unfold dt
      simp [Complex.mul_re, Complex.mul_im]
      ring
  have zim : ∀ τ : ℝ, ((τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)).im = τ * cr (Dv P o j) (Dv P o k) :=
    fun τ => by
      unfold cr
      simp [Complex.mul_re, Complex.mul_im]
      ring
  have dn := abs_le.1 (dot_near P o small j k)
  have cj : cin P (p P j) = P.fin c ∧ cout P (p P j) = P.fout c := ⟨rfl, rfl⟩
  have ck : cin P (p P k) = P.fin d ∧ cout P (p P k) = P.fout d := ⟨rfl, rfl⟩
  rw [cj.1, cj.2, ck.1, ck.2] at dn
  have hfo : ∀ ε : Bool, (P.fo ε d).val < 4 := fun ε => by
    unfold Polygon.fo; split
    · exact P.hor_fout d
    · exact P.hor_fin d
  have hfi : ∀ ε : Bool, (P.fi ε d).val < 4 := fun ε => by
    unfold Polygon.fi; split
    · exact P.hor_fin d
    · exact P.hor_fout d
  obtain ⟨ε, good⟩ : ∃ ε : Bool, P.Good (c, d, ε) := by
    rcases common with h | h | h | h
    · exact ⟨true, A, Or.inl h⟩
    · exact ⟨false, A, Or.inl h⟩
    · exact ⟨true, A, Or.inr h⟩
    · exact ⟨false, A, Or.inr h⟩
  obtain ⟨x, k0, st, klt, ey⟩ := P.exists_chain (c, d, ε) good
  have ey' : P.st x k0 = (c, d, ε) := ey
  have sd := sides_of P o small m f (by rw [ho]; rfl) st klt
  rw [ey'] at sd
  set y : P.State := (c, d, ε) with hy
  set τ : ℝ := if ε then 1 else -1 with hτ
  have τ1 : τ = 1 ∨ τ = -1 := by rw [hτ]; split <;> simp
  have Fj : Fp P o (pj P c - 1) = Fp P o (j-1) := by
    have := congrFun Pj 0
    rwa [pc_zero, pc_zero] at this
  have Fk0 : Fp P o (pj P d - 1) = Fp P o (k-1) := by
    have := congrFun Pk 0
    rwa [pc_zero, pc_zero] at this
  have Fk1 : Fp P o (pj P d) = Fp P o k := by
    have := congrFun Pk 1
    rwa [pc_one, pc_one] at this
  set l0 := cr (Dv P o j) (Fp P o (k-1) - Fp P o (j-1)) with hl0
  set l1 := cr (Dv P o j) (Fp P o k - Fp P o (j-1)) with hl1
  have Lin : lin P o y = if ε then l0 else l1 := by
    unfold lin Cin
    cases ε <;> simp only [hy, Bool.false_eq_true, if_true, if_false, Dj, Fj, Fk0, Fk1, ← hl0, ← hl1]
  have Lout : lout P o y = if ε then l1 else l0 := by
    unfold lout Eout
    cases ε <;> simp only [hy, Bool.false_eq_true, if_true, if_false, Dj, Fj, Fk0, Fk1, ← hl0, ← hl1]
  have lv0 := lam_cases P m x k0 st
  have lv1 := lam_cases P m x (k0+1) st
  obtain ⟨sp, sq⟩ := sd
  -- the two signs differ
  have differ : lam P m x k0 ≠ lam P m x (k0+1) := by
    intro h
    rw [← h] at sq
    have pos : 0 < (lam P m x k0 : ℝ) * l0 ∧ 0 < (lam P m x k0 : ℝ) * l1 := by
      rw [Lin] at sp
      rw [Lout] at sq
      cases ε
      · exact ⟨by simpa using sq, by simpa using sp⟩
      · exact ⟨by simpa using sp, by simpa using sq⟩
    have := add_pos (mul_pos (show 0 < 1 - Bb δ r by linarith [C.2]) pos.1) (mul_pos C.1 pos.2)
    have z : (1 - Bb δ r) * ((lam P m x k0 : ℝ) * l0) + Bb δ r * ((lam P m x k0 : ℝ) * l1) = 0 := by
      linear_combination (lam P m x k0 : ℝ) * meet
    linarith
  have kk : k0 = istar P m x := by
    unfold lam at differ
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · rw [if_pos (by omega), if_pos (by omega)] at differ; exact differ rfl
    · rw [if_neg (by omega), if_neg (by omega)] at differ; exact differ rfl
  have v0 : lam P m x k0 = s0 P x := by unfold lam; rw [← kk, if_pos le_rfl]
  have v1 : lam P m x (k0+1) = s1 P x := by unfold lam; rw [← kk, if_neg (by omega)]
  have ne01 : s0 P x ≠ s1 P x := by rwa [v0, v1] at differ
  have full : P.Full x := by
    refine ⟨st, fun b => ?_, fun a => ?_⟩
    · refine ne01 ?_
      unfold s1 s0
      rw [if_neg (not_not.2 b)]
      by_cases a : P.Ahead (lst P x)
      · rw [if_neg (not_not.2 a), if_neg (not_not.2 a)]
      · rw [if_pos a, if_pos a]
    · refine ne01 ?_
      unfold s1
      rw [if_neg (not_not.2 (show P.Ahead (lst P x) from a))]
  have s1c : s1 P x = 1 ∨ s1 P x = -1 := by rw [← v1]; exact lv1
  -- in the structure of the crossing the order is right
  have zpos : 0 < (s1 P x : ℝ) * (τ * cr (Dv P o j) (Dv P o k)) := by
    have key : τ * cr (Dv P o j) (Dv P o k) = lout P o y - lin P o y := by
      have d01 : cr (Dv P o j) (Dv P o k) = l1 - l0 := by
        rw [hl0, hl1]; unfold cr Dv; simp only [Complex.sub_re, Complex.sub_im]; ring
      rw [Lin, Lout, hτ, d01]
      cases ε <;> simp
    rw [key]
    have v01 : s0 P x = -s1 P x := by
      have := lam_cases P m x k0 st
      rw [v0] at this
      omega
    rw [v0, v01] at sp
    rw [v1] at sq
    push_cast at sp sq
    rw [mul_sub]; linarith
  have zr : -(‖(τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)‖/4)
      < ((τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)).re := by
    rw [znorm τ τ1, zre]
    have nom : 0 ≤ τ * dt ((u (P.fout c) - u (P.fin c))/2) ((u (P.fout d) - u (P.fin d))/2) := by
      have key : ∀ e f a b : Step, e.val < 4 → f.val < 4 → a.val < 4 → b.val < 4 → e ≠ f → a ≠ b →
          (f = b ∨ e = a) → 0 ≤ ((hv f).1 - (hv e).1) * ((hv b).1 - (hv a).1)
            + ((hv f).2 - (hv e).2) * ((hv b).2 - (hv a).2) := by decide
      have cs : P.fout c = P.fo ε d ∨ P.fin c = P.fi ε d := good.2
      have ab : P.fi ε d ≠ P.fo ε d := by
        have := (P.faces_ne A).1
        unfold Polygon.fi Polygon.fo
        cases ε
        · simpa using Ne.symm this
        · simpa using this
      have k' := key _ _ _ _ (P.hor_fin c) (P.hor_fout c) (hfi ε) (hfo ε) (P.faces_ne A).2 ab cs
      have k'' : (0:ℝ) ≤ (((hv (P.fout c)).1 : ℝ) - (hv (P.fin c)).1) * (((hv (P.fo ε d)).1 : ℝ) - (hv (P.fi ε d)).1)
          + (((hv (P.fout c)).2 : ℝ) - (hv (P.fin c)).2) * (((hv (P.fo ε d)).2 : ℝ) - (hv (P.fi ε d)).2) := by
        exact_mod_cast k'
      have val : τ * dt ((u (P.fout c) - u (P.fin c))/2) ((u (P.fout d) - u (P.fin d))/2)
          = ((((hv (P.fout c)).1 : ℝ) - (hv (P.fin c)).1) * (((hv (P.fo ε d)).1 : ℝ) - (hv (P.fi ε d)).1)
            + (((hv (P.fout c)).2 : ℝ) - (hv (P.fin c)).2) * (((hv (P.fo ε d)).2 : ℝ) - (hv (P.fi ε d)).2)) / 4 := by
        rw [hτ]
        unfold dt u Polygon.fo Polygon.fi
        cases ε <;> simp [Complex.div_re, Complex.div_im] <;> ring
      rw [val]; linarith
    rcases τ1 with h | h <;> rw [h] at nom ⊢ <;> linarith [dn.1, dn.2]
  have right : ht P i t (s1 P x) j < ht P i t (s1 P x) k := by
    obtain ⟨-, -, -, turned'⟩ := ht_facts P i t f (s1 P x) s1c j k below
    obtain ⟨q, q0, q1⟩ := turn_mod P o small j k τ τ1 (s1 P x) s1c _ rfl (by rw [zim]; exact zpos) zr
    rw [← ho] at turned'
    exact turned' q q0 q1
  by_cases hs : σ = s1 P x
  · rw [hs]; exact Or.inl right
  have opp : s1 P x = -σ := by omega
  have negσ : -s1 P x = σ := by omega
  by_cases w : Wn P σ m y
  swap
  · refine Or.inl (up ?_)
    rw [Wn_iff] at w
    have := not_le.1 w
    exact this
  refine Or.inr ⟨x, ?_, ?_⟩
  · unfold Xs
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, full⟩, opp, ne01, fun q hq => ?_⟩
    have := istar_wrong P (m := m) (x := x) (by rw [negσ, ← kk, ey']; exact w) q hq
    rwa [negσ] at this
  · have rk : cell P (p P (res P k)) = d := by
      rw [hd]; exact cell_p_mod P (res_dvd P k)
    have gk : g P o δ (res P k) = g P o δ k := by
      obtain ⟨q, hq⟩ := res_dvd P k
      have p' : Function.Periodic (g P o δ) (N P : ℤ) := g_per P o δ per
      have := p'.int_mul q k
      simp only [Int.cast_id] at this
      rwa [show k + q * (N P:ℤ) = res P k by rw [mul_comm]; omega] at this
    refine ⟨Int.natCast_nonneg _, show ((res P k : ℕ) : ℤ) < N P from Int.ofNat_lt.2 (res_lt P k), ?_, r0, r1, j, s, ?_, s0', s1', ?_⟩
    · change _ = (P.st x (istar P m x)).2.1
      rw [rk, ← kk, ey']
    · change _ = (P.st x (istar P m x)).1
      rw [← kk, ey', ← hc]
    · change g P o δ (res P k) r = g P o δ j s
      rw [gk]; exact e.symm

include f δ0 δ4 in
theorem main_apart {j k : ℤ} (below : P.M (cell P (p P j)) + 2 ≤ P.M (cell P (p P k)))
    (same : site P (p P j) = site P (p P k)) {s r : ℝ} (s0' : 0 < s) (s1' : s < 1) (r0 : 0 < r) (r1 : r < 1)
    (e : g P (oo P i t) δ j s = g P (oo P i t) δ k r) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (f4 : ¬P.M (cell P (p P j)) + 4 ≤ P.M (cell P (p P k))) (C : 0 < Bb δ r ∧ Bb δ r < 1)
    (meet : (1 - Bb δ r) * cr (Dv P (oo P i t) j) (Fp P (oo P i t) (k-1) - Fp P (oo P i t) (j-1))
      + Bb δ r * cr (Dv P (oo P i t) j) (Fp P (oo P i t) k - Fp P (oo P i t) (j-1)) = 0)
    (common : ¬(P.fout (cell P (p P j)) = P.fout (cell P (p P k)) ∨ P.fout (cell P (p P j)) = P.fin (cell P (p P k))
      ∨ P.fin (cell P (p P j)) = P.fin (cell P (p P k)) ∨ P.fin (cell P (p P j)) = P.fout (cell P (p P k)))) :
    ht P i t σ j < ht P i t σ k := by
  set o := oo P i t with ho
  set m := (i:ℤ)+1 with hm
  have small : ∀ j, |o j| ≤ 1/100 := oo_small P i t f
  have per : Function.Periodic o (N P) := oo_per P i t
  have ne : ¬(N P : ℤ) ∣ k - j := fun h => by
    have := cell_p_mod P h
    rw [this] at below; omega
  obtain ⟨-, up, far, turned⟩ := ht_facts P i t f σ hσ j k below
  have A : P.Above (cell P (p P j)) (cell P (p P k)) := ⟨same, by omega, by omega⟩
  set c := cell P (p P j) with hc
  set d := cell P (p P k) with hd
  obtain ⟨nc, nd⟩ := above_nr P A
  have dj : (N P : ℤ) ∣ pj P c - j := p_cell P (hc.symm.trans (pj_spec P nc).symm)
  have dk : (N P : ℤ) ∣ pj P d - k := p_cell P (hd.symm.trans (pj_spec P nd).symm)
  have Pj : pc P o (pj P c) = pc P o j := pc_per P o per dj
  have Pk : pc P o (pj P d) = pc P o k := pc_per P o per dk
  have Dj : Dv P o (pj P c) = Dv P o j := by
    obtain ⟨q, hq⟩ := dj
    have p' : Function.Periodic (Dv P o) (N P : ℤ) := Dv_per P o per
    have := p'.int_mul q j
    simp only [Int.cast_id] at this
    rwa [show j + q * (N P:ℤ) = pj P c by rw [mul_comm]; omega] at this
  have Dk : Dv P o (pj P d) = Dv P o k := by
    obtain ⟨q, hq⟩ := dk
    have p' : Function.Periodic (Dv P o) (N P : ℤ) := Dv_per P o per
    have := p'.int_mul q k
    simp only [Int.cast_id] at this
    rwa [show k + q * (N P:ℤ) = pj P d by rw [mul_comm]; omega] at this
  have nrm : 0 < ‖Dv P o j‖ := norm_pos_iff.2 (Dv_ne P o small j)
  have long : 46/100 ≤ ‖Dv P o j‖ * ‖Dv P o k‖ := by
    have := mul_le_mul (Dv_norm P o small j) (Dv_norm P o small k) (by norm_num) nrm.le
    linarith
  have znorm : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
      ‖(τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)‖ = ‖Dv P o j‖ * ‖Dv P o k‖ := fun τ h => by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real]
    rcases h with h | h <;> rw [h] <;> simp [mul_comm]
  have zre : ∀ τ : ℝ, ((τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)).re = τ * dt (Dv P o j) (Dv P o k) :=
    fun τ => by
      unfold dt
      simp [Complex.mul_re, Complex.mul_im]
      ring
  have zim : ∀ τ : ℝ, ((τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)).im = τ * cr (Dv P o j) (Dv P o k) :=
    fun τ => by
      unfold cr
      simp [Complex.mul_re, Complex.mul_im]
      ring
  have dn := abs_le.1 (dot_near P o small j k)
  have cj : cin P (p P j) = P.fin c ∧ cout P (p P j) = P.fout c := ⟨rfl, rfl⟩
  have ck : cin P (p P k) = P.fin d ∧ cout P (p P k) = P.fout d := ⟨rfl, rfl⟩
  rw [cj.1, cj.2, ck.1, ck.2] at dn
  have hfo : ∀ ε : Bool, (P.fo ε d).val < 4 := fun ε => by
    unfold Polygon.fo; split
    · exact P.hor_fout d
    · exact P.hor_fin d
  have hfi : ∀ ε : Bool, (P.fi ε d).val < 4 := fun ε => by
    unfold Polygon.fi; split
    · exact P.hor_fin d
    · exact P.hor_fout d
  push_neg at common
  obtain ⟨n1, n2, n3, n4⟩ := common
  have s34 : P.fin d ≠ P.fout d := (P.faces_ne A).1
  have s12 : P.fin c ≠ P.fout c := (P.faces_ne A).2
  have Fj0 : Fp P o (j-1) = S P (p P j) + u (P.fin c) / 2 + (o (j-1) : ℂ) * tau (P.fin c) := Fp_start P o j
  have Fj1 : Fp P o j = S P (p P j) + u (P.fout c) / 2 + (o j : ℂ) * tau (P.fout c) := Fp_end P o j
  have SS : S P (p P k) = S P (p P j) := by unfold S; rw [same]
  have Fk0 : Fp P o (k-1) = S P (p P j) + u (P.fin d) / 2 + (o (k-1) : ℂ) * tau (P.fin d) := by
    rw [Fp_start P o k, SS]; rfl
  have Fk1 : Fp P o k = S P (p P j) + u (P.fout d) / 2 + (o k : ℂ) * tau (P.fout d) := by
    rw [Fp_end P o k, SS]; rfl
  have Dj' : Dv P o j = Fp P o j - Fp P o (j-1) := rfl
  have T1 := tri (a := P.fin c) (b := P.fout c) (c := P.fin d) (P.hor_fin c) (P.hor_fout c) (P.hor_fin d)
    s12 n3 n2 (small (j-1)) (small j) (small (k-1)) (S P (p P j))
  have T2 := tri (a := P.fin c) (b := P.fout c) (c := P.fout d) (P.hor_fin c) (P.hor_fout c) (P.hor_fout d)
    s12 n4 n1 (small (j-1)) (small j) (small k) (S P (p P j))
  rw [← Fj0, ← Fj1, ← Fk0, ← Dj'] at T1
  rw [← Fj0, ← Fj1, ← Fk1, ← Dj'] at T2
  have perp : ((hv (P.fout c)).1 - (hv (P.fin c)).1) * ((hv (P.fout d)).1 - (hv (P.fin d)).1)
      + ((hv (P.fout c)).2 - (hv (P.fin c)).2) * ((hv (P.fout d)).2 - (hv (P.fin d)).2) = 0 := by
    have key : ∀ a b c d : Step, a.val < 4 → b.val < 4 → c.val < 4 → d.val < 4 → a ≠ b → a ≠ c → a ≠ d →
        b ≠ c → b ≠ d → c ≠ d → tz a b c * tz a b d < 0 →
        ((hv b).1 - (hv a).1) * ((hv d).1 - (hv c).1) + ((hv b).2 - (hv a).2) * ((hv d).2 - (hv c).2) = 0 := by
      decide
    refine key _ _ _ _ (P.hor_fin c) (P.hor_fout c) (P.hor_fin d) (P.hor_fout d) s12 n3 n4 n2 n1 s34 ?_
    exact opposite _ _ _ _ _ C.1 C.2 meet T1 T2
  have nom : dt ((u (P.fout c) - u (P.fin c))/2) ((u (P.fout d) - u (P.fin d))/2) = 0 := by
    have k'' : (((hv (P.fout c)).1 : ℝ) - (hv (P.fin c)).1) * (((hv (P.fout d)).1 : ℝ) - (hv (P.fin d)).1)
        + (((hv (P.fout c)).2 : ℝ) - (hv (P.fin c)).2) * (((hv (P.fout d)).2 : ℝ) - (hv (P.fin d)).2) = 0 := by
      exact_mod_cast perp
    unfold dt u
    simp [Complex.div_re, Complex.div_im]
    linear_combination k'' / 4
  rw [nom] at dn
  have small_re : |dt (Dv P o j) (Dv P o k)| ≤ 1/20 := by
    rw [abs_le]; exact ⟨by linarith [dn.1], by linarith [dn.2]⟩
  have nz : cr (Dv P o j) (Dv P o k) ≠ 0 := by
    intro h
    have a := zre 1
    have b := zim 1
    rw [h, mul_zero] at b
    have c' := Complex.normSq_apply ((((1:ℝ)):ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j))
    rw [Complex.normSq_eq_norm_sq, znorm 1 (Or.inl rfl), a, b] at c'
    have := abs_le.1 small_re
    nlinarith [long]
  obtain ⟨τ, τ1, τpos⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < (σ:ℝ) * (τ * cr (Dv P o j) (Dv P o k)) := by
    have sne : (σ:ℝ) * cr (Dv P o j) (Dv P o k) ≠ 0 := by
      refine mul_ne_zero ?_ nz
      rcases hσ with h | h <;> rw [h] <;> norm_num
    rcases lt_or_gt_of_ne sne with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have zr : -(‖(τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)‖/4)
      < ((τ:ℂ) * Dv P o k * (starRingEnd ℂ) (Dv P o j)).re := by
    rw [znorm τ τ1, zre]
    have := abs_le.1 small_re
    rcases τ1 with h | h <;> rw [h] <;> linarith
  obtain ⟨q, q0, q1⟩ := turn_mod P o small j k τ τ1 σ hσ _ rfl (by rw [zim]; exact τpos) zr
  rw [← ho] at turned
  exact turned q q0 q1

include f δ0 δ4 clear in
/-- **The lower piece is below in both lifts, or the upper one is repaired.** -/
theorem main {j k : ℤ} (below : P.M (cell P (p P j)) + 2 ≤ P.M (cell P (p P k)))
    (same : site P (p P j) = site P (p P k)) {s r : ℝ} (s0' : 0 < s) (s1' : s < 1) (r0 : 0 < r) (r1 : r < 1)
    (e : g P (oo P i t) δ j s = g P (oo P i t) δ k r) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ht P i t σ j < ht P i t σ k ∨ ∃ x ∈ Xs P i σ, IsCr P i t δ x (res P k, r) := by
  have ne : ¬(N P : ℤ) ∣ k - j := fun h => by
    have := cell_p_mod P h
    rw [this] at below; omega
  obtain ⟨-, -, E, -, C⟩ := chords P i t f δ δ0 δ4 clear ne s0' s1' r0 r1 e
  by_cases f4 : P.M (cell P (p P j)) + 4 ≤ P.M (cell P (p P k))
  · exact Or.inl ((ht_facts P i t f σ hσ j k below).2.2.1 f4)
  have meet := chord_meet P (oo P i t) j k _ _ E
  by_cases common : P.fout (cell P (p P j)) = P.fout (cell P (p P k))
      ∨ P.fout (cell P (p P j)) = P.fin (cell P (p P k)) ∨ P.fin (cell P (p P j)) = P.fin (cell P (p P k))
      ∨ P.fin (cell P (p P j)) = P.fout (cell P (p P k))
  · exact main_common P i t f δ δ0 δ4 below same s0' s1' r0 r1 e σ hσ f4 C meet common
  · exact Or.inl (main_apart P i t f δ δ0 δ4 below same s0' s1' r0 r1 e σ hσ f4 C meet common)

/-! ### The clauses of `Doubles` for one constant -/

include f δ0 δ4 clear in
/-- a point of `Ws` is an upper point of a double point -/
theorem lifted {σ : ℤ} {j : ℤ} {s : ℝ} (s0' : 0 < s) (s1' : s < 1)
    (h : (Fr P i t f δ δ0 δ4).AtW (Ws P i t δ σ) (2*j+s)) :
    ∃ (k : ℤ) (r : ℝ), 0 < r ∧ r < 1 ∧ g P (oo P i t) δ j s = g P (oo P i t) δ k r
      ∧ P.M (cell P (p P k)) + 2 ≤ P.M (cell P (p P j)) := by
  obtain ⟨w, hw, q, e⟩ := h
  obtain ⟨x, hx, a0, a1, ac, b0, b1, k, r, kc, r0, r1, ge⟩ := mem_Ws P i t δ hw
  have per := oo_per P i t
  have jj : j = w.1 + q * N P ∧ s = w.2 := by
    have key : ((j - (w.1 + q * N P) : ℤ) : ℝ) * 2 = w.2 - s := by
      push_cast at e ⊢; linarith
    have h1 : ((j - (w.1 + q * N P) : ℤ) : ℝ) < ((1:ℤ):ℝ) := by push_cast at key ⊢; linarith
    have h2 : (((-1):ℤ):ℝ) < ((j - (w.1 + q * N P) : ℤ) : ℝ) := by push_cast at key ⊢; linarith
    have h1' : j - (w.1 + q * N P) < 1 := by exact_mod_cast h1
    have h2' : -1 < j - (w.1 + q * N P) := by exact_mod_cast h2
    have z : j - (w.1 + q * N P) = 0 := by omega
    rw [z] at key; push_cast at key
    exact ⟨by omega, by linarith⟩
  have pg : Function.Periodic (g P (oo P i t) δ) (N P : ℤ) := g_per P _ δ per
  have shift : ∀ z : ℤ, g P (oo P i t) δ (z + q * N P) = g P (oo P i t) δ z := fun z => by
    have := pg.int_mul q z
    simpa using this
  have cshift : ∀ z : ℤ, cell P (p P (z + q * N P)) = cell P (p P z) := fun z =>
    cell_p_mod P (j := z) (k := z + q * N P) ⟨q, by ring⟩
  refine ⟨k + q * N P, r, r0, r1, ?_, ?_⟩
  · rw [jj.1, jj.2, shift, shift]; exact ge
  · rw [jj.1, cshift, cshift, ac, kc]
    unfold Xs at hx
    rw [Finset.mem_filter] at hx
    have full : P.Full x := (Finset.mem_filter.1 hx.1).2
    exact le_sub_iff_add_le'.1 ((P.good_of_lt full.1 (istar_lt P _ x)).1).2.1

include f δ0 δ4 tf clear in
/-- **The order at a double point of two pieces**, the first one below -/
theorem ok_pair {j k : ℤ} (below : P.M (cell P (p P j)) + 2 ≤ P.M (cell P (p P k)))
    (same : site P (p P j) = site P (p P k)) {s r : ℝ} (s0' : 0 < s) (s1' : s < 1) (r0 : 0 < r) (r1 : r < 1)
    (e : g P (oo P i t) δ j s = g P (oo P i t) δ k r) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (h : ℝ → ℝ)
    (hx : h (2*j+s) = ht P i t σ j) (hy : h (2*k+r) = ht P i t σ k) :
    (Fr P i t f δ δ0 δ4).Ok (Ws P i t δ σ) h (2*j+s) (2*k+r)
      ∧ (Fr P i t f δ δ0 δ4).Ok (Ws P i t δ σ) h (2*k+r) (2*j+s) := by
  set F := Fr P i t f δ δ0 δ4 with hF
  set o := oo P i t with ho
  have small : ∀ j, |o j| ≤ 1/100 := oo_small P i t f
  have per : Function.Periodic o (N P) := oo_per P i t
  have ne : ¬(N P : ℤ) ∣ k - j := fun h => by
    have := cell_p_mod P h
    rw [this] at below; omega
  obtain ⟨sm, rm, E, B, C⟩ := chords P i t f δ δ0 δ4 clear ne s0' s1' r0 r1 e
  have zx : F.height0 (2*j+s) = (Mc P (p P j) : ℝ)/2 := (lifts_mid P i t f δ δ0 δ4 j sm.1 sm.2).2.2.1
  have zy : F.height0 (2*k+r) = (Mc P (p P k) : ℝ)/2 := (lifts_mid P i t f δ δ0 δ4 k rm.1 rm.2).2.2.1
  have zz : F.height0 (2*j+s) < F.height0 (2*k+r) := by
    rw [zx, zy]
    have : Mc P (p P j) < Mc P (p P k) := by unfold Mc; omega
    have : (Mc P (p P j) : ℝ) < Mc P (p P k) := by exact_mod_cast this
    linarith
  -- the lower point is not repaired
  have nx : ¬F.AtW (Ws P i t δ σ) (2*j+s) := by
    intro a
    obtain ⟨l, q, q0, q1, e2, below'⟩ := lifted P i t f δ δ0 δ4 clear s0' s1' a
    rw [← ho] at e2
    have lj : ¬(N P : ℤ) ∣ l - j := fun h => by
      have := cell_p_mod P h
      rw [this] at below'; omega
    have kl : ¬(N P : ℤ) ∣ l - k := fun h => by
      have := cell_p_mod P h
      rw [this] at below'; omega
    obtain ⟨-, -, E2, -, C2⟩ := chords P i t f δ δ0 δ4 clear lj s0' s1' q0 q1 e2
    exact tf j k l ne lj kl _ _ _ B.1 B.2 C.1 C.2 C2.1 C2.2 E E2
  have hb := (ht_facts P i t f σ hσ j k below).1
  have half : h (2*j+s) < h (2*k+r) + 1 := by rw [hx, hy]; linarith
  by_cases a : F.AtW (Ws P i t δ σ) (2*k+r)
  · exact ⟨Or.inr (Or.inr ⟨a, nx, zz, half⟩), Or.inr (Or.inl ⟨a, nx, zz, half⟩)⟩
  have right : ht P i t σ j < ht P i t σ k := by
    rcases main P i t f δ δ0 δ4 clear below same s0' s1' r0 r1 e σ hσ with c | ⟨x, xm, cr'⟩
    · exact c
    exfalso
    apply a
    classical
    have ex : ∃ w, IsCr P i t δ x w := ⟨_, cr'⟩
    have eq := cross_unique P i t f δ δ0 δ4 clear xm ex.choose_spec cr'
    have mem : (((res P k : ℕ) : ℤ), r) ∈ Ws P i t δ σ := by
      refine Finset.mem_biUnion.2 ⟨x, xm, ?_⟩
      unfold pt1
      rw [dif_pos ex, eq]
      exact Finset.mem_singleton_self _
    obtain ⟨q, hq⟩ := res_dvd P k
    refine ⟨_, mem, -q, ?_⟩
    have : res P k + -q * N P = k := by
      have : -q * (N P:ℤ) = -((N P:ℤ) * q) := by ring
      omega
    change (2*(k:ℝ)+r) = 2 * ((res P k + -q * N P : ℤ) : ℝ) + r
    rw [this]
  have prod : 0 < (F.height0 (2*j+s) - F.height0 (2*k+r)) * (h (2*j+s) - h (2*k+r)) :=
    mul_pos_of_neg_of_neg (by linarith) (by rw [hx, hy]; linarith)
  refine ⟨Or.inl ⟨prod, nx, a⟩, Or.inl ⟨?_, a, nx⟩⟩
  have : (F.height0 (2*k+r) - F.height0 (2*j+s)) * (h (2*k+r) - h (2*j+s))
      = (F.height0 (2*j+s) - F.height0 (2*k+r)) * (h (2*j+s) - h (2*k+r)) := by ring
  rw [this]; exact prod

/-- every parameter is in the inside of a piece or on a joint -/
theorem param (x : ℝ) : (∃ (j : ℤ) (s : ℝ), 0 < s ∧ s < 1 ∧ x = 2*j+s) ∨
    (∃ j : ℤ, x ∈ Icc (2*j+1 : ℝ) (2*j+2)) := by
  set j : ℤ := ⌊x/2⌋ with hj
  have a := Int.floor_le (x/2)
  have b := Int.lt_floor_add_one (x/2)
  rw [← hj] at a b
  rcases eq_or_lt_of_le (show 2*(j:ℝ) ≤ x by linarith) with h | h
  · refine Or.inr ⟨j-1, ?_⟩
    push_cast; constructor <;> linarith
  rcases lt_or_ge x (2*j+1) with c | c
  · exact Or.inl ⟨j, x - 2*j, by linarith, by linarith, by ring⟩
  · exact Or.inr ⟨j, c, by linarith⟩

include f δ0 δ4 in
theorem c_joint (j : ℤ) {x : ℝ} (hx : x ∈ Icc (2*j+1 : ℝ) (2*j+2)) :
    (Fr P i t f δ δ0 δ4).c x = Fp P (oo P i t) j := by
  set F := Fr P i t f δ δ0 δ4 with hF
  refine (zig_odd F.g_h1 F.g_h2 j hx).trans ?_
  show g P (oo P i t) δ j 1 = _
  exact G_one δ0 (δ4.trans (by norm_num))

include f δ0 δ4 clear in
theorem c_piece (j : ℤ) {s : ℝ} (s0' : 0 < s) (s1' : s < 1) :
    (Fr P i t f δ δ0 δ4).c (2*j+s) = g P (oo P i t) δ j s := by
  set F := Fr P i t f δ δ0 δ4 with hF
  have mem : 2*(j:ℝ)+s ∈ Icc (2*(j:ℝ)) (2*j+1) := ⟨by linarith, by linarith⟩
  unfold Front.c
  rw [zig_even F.g_h1 F.g_h2 j mem, show 2*(j:ℝ)+s - 2*j = s by ring]; rfl

include f δ0 δ4 tf clear in
/-- every double point is in the right order, or repaired -/
theorem sep_all (x y : ℝ) (e : (Fr P i t f δ δ0 δ4).c x = (Fr P i t f δ δ0 δ4).c y) :
    (Fr P i t f δ δ0 δ4).Same x y ∨
      ((Fr P i t f δ δ0 δ4).Ok (Ws P i t δ 1) (Fr P i t f δ δ0 δ4).hR x y ∧
        (Fr P i t f δ δ0 δ4).Ok (Ws P i t δ (-1)) (Fr P i t f δ δ0 δ4).hL x y) := by
  set F := Fr P i t f δ δ0 δ4 with hF
  set o := oo P i t with ho
  have small : ∀ j, |o j| ≤ 1/100 := oo_small P i t f
  have per : Function.Periodic o (N P) := oo_per P i t
  have sp : Sepd P o := oo_sep P i t f
  have d100 : δ ≤ 1/100 := δ4.trans (by norm_num)
  have mixed : ∀ (j k : ℤ) (s : ℝ), 0 < s → s < 1 → g P o δ j s ≠ Fp P o k := fun j k s a b h =>
    Fp_not_inside P o small _ k (h ▸ g_inside P o small δ δ0 d100 j a b)
  rcases param x with ⟨j, s, s0', s1', rfl⟩ | ⟨j, hx⟩ <;>
    rcases param y with ⟨k, r, r0, r1, rfl⟩ | ⟨k, hy⟩
  · rw [c_piece P i t f δ δ0 δ4 clear j s0' s1', c_piece P i t f δ δ0 δ4 clear k r0 r1, ← ho] at e
    by_cases same : (N P : ℤ) ∣ k - j
    · left
      obtain ⟨q, hq⟩ := same
      have pg : Function.Periodic (g P o δ) (N P : ℤ) := g_per P o δ per
      have gk : g P o δ k = g P o δ j := by
        have := pg.int_mul q j
        simp only [Int.cast_id] at this
        rwa [show j + q * (N P:ℤ) = k by rw [mul_comm]; omega] at this
      rw [gk] at e
      have sr : s = r := by
        rcases lt_trichotomy s r with h | h | h
        · exact absurd e (g_inj P o small δ δ0 δ4 j s0'.le h r1.le)
        · exact h
        · exact absurd e.symm (g_inj P o small δ δ0 δ4 j r0.le h s1'.le)
      refine ⟨-q, Or.inl ?_⟩
      have kk : (k:ℝ) = j + (N P : ℝ) * q := by
        exact_mod_cast (show k = j + (N P:ℤ) * q by omega)
      rw [sr, kk]; push_cast; ring
    · right
      have sites : site P (p P j) = site P (p P k) :=
        inside_site P (g_inside P o small δ δ0 d100 j s0' s1') (e ▸ g_inside P o small δ δ0 d100 k r0 r1)
      have cne : cell P (p P j) ≠ cell P (p P k) := fun h => same (p_cell P h)
      have far : P.M (cell P (p P j)) + 2 ≤ P.M (cell P (p P k))
          ∨ P.M (cell P (p P k)) + 2 ≤ P.M (cell P (p P j)) := by
        have two : ∀ c d : P.Cell', P.site c = P.site d → P.hi c < P.lo d → P.M c + 2 ≤ P.M d := by
          intro c d s h
          have := P.lemma2 c d s h
          have : (0:ℤ) ≤ P.len c.1 ∧ (0:ℤ) ≤ P.len d.1 := ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
          omega
        rcases P.disjoint_columns _ _ cne sites with h | h
        · exact Or.inl (two _ _ sites h)
        · exact Or.inr (two _ _ sites.symm h)
      obtain ⟨sm, rm, -, -, -⟩ := chords P i t f δ δ0 δ4 clear same s0' s1' r0 r1 e
      have Lx := lifts_mid P i t f δ δ0 δ4 j sm.1 sm.2
      have Ly := lifts_mid P i t f δ δ0 δ4 k rm.1 rm.2
      rcases far with far | far
      · exact ⟨(ok_pair P i t f δ δ0 δ4 tf clear far sites s0' s1' r0 r1 e 1 (Or.inl rfl) F.hR Lx.1 Ly.1).1,
          (ok_pair P i t f δ δ0 δ4 tf clear far sites s0' s1' r0 r1 e (-1) (Or.inr rfl) F.hL Lx.2.1 Ly.2.1).1⟩
      · exact ⟨(ok_pair P i t f δ δ0 δ4 tf clear far sites.symm r0 r1 s0' s1' e.symm 1 (Or.inl rfl) F.hR
            Ly.1 Lx.1).2,
          (ok_pair P i t f δ δ0 δ4 tf clear far sites.symm r0 r1 s0' s1' e.symm (-1) (Or.inr rfl) F.hL
            Ly.2.1 Lx.2.1).2⟩
  · rw [c_piece P i t f δ δ0 δ4 clear j s0' s1', c_joint P i t f δ δ0 δ4 k hy] at e
    exact absurd e (mixed _ _ _ s0' s1')
  · rw [c_piece P i t f δ δ0 δ4 clear k r0 r1, c_joint P i t f δ δ0 δ4 j hx] at e
    exact absurd e.symm (mixed _ _ _ r0 r1)
  · rw [c_joint P i t f δ δ0 δ4 j hx, c_joint P i t f δ δ0 δ4 k hy] at e
    obtain ⟨q, hq⟩ := sp j k e
    left
    refine ⟨-q, Or.inr ⟨j, hx, ?_⟩⟩
    have kk : (k:ℝ) = j + (N P : ℝ) * q := by
      exact_mod_cast (show k = j + (N P:ℤ) * q by omega)
    have v : y + ((-q : ℤ) : ℝ) * ((2 * N P : ℕ) : ℝ) = y - 2 * ((N P : ℝ) * q) := by push_cast; ring
    rw [v]
    rw [kk] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

include f δ0 δ4 tf clear in
/-- the repaired points are isolated double points -/
theorem iso {σ : ℤ} {w : ℤ × ℝ} (hw : w ∈ Ws P i t δ σ) : ∃ η > (0:ℝ), ∀ x y, |x - (2 * (w.1:ℝ) + w.2)| < η →
    (Fr P i t f δ δ0 δ4).c x = (Fr P i t f δ δ0 δ4).c y → ¬(Fr P i t f δ δ0 δ4).Same x y →
      x = 2 * (w.1:ℝ) + w.2 := by
  set F := Fr P i t f δ δ0 δ4 with hF
  set o := oo P i t with ho
  have small : ∀ j, |o j| ≤ 1/100 := oo_small P i t f
  have per : Function.Periodic o (N P) := oo_per P i t
  have sp : Sepd P o := oo_sep P i t f
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  have d100 : δ ≤ 1/100 := δ4.trans (by norm_num)
  obtain ⟨X, hX, cr'⟩ := mem_Ws P i t δ hw
  have cr'' := cr'
  obtain ⟨a0, a1, ac, b0, b1, k0, r, kc, r0, r1, ge⟩ := cr''
  set j := w.1 with hj
  set s := w.2 with hs
  rw [← ho] at ge
  have below : P.M (cell P (p P k0)) + 2 ≤ P.M (cell P (p P j)) := by
    rw [ac, kc]
    unfold Xs at hX
    rw [Finset.mem_filter] at hX
    have full : P.Full X := (Finset.mem_filter.1 hX.1).2
    exact le_sub_iff_add_le'.1 ((P.good_of_lt full.1 (istar_lt P _ X)).1).2.1
  have ne0 : ¬(N P : ℤ) ∣ k0 - j := fun h => by
    have := cell_p_mod P h
    rw [this] at below; omega
  obtain ⟨-, -, E0, B0, C0⟩ := chords P i t f δ δ0 δ4 clear ne0 b0 b1 r0 r1 ge
  -- near the point, no third chord comes
  have near : ∀ k : ℕ, ∀ᶠ z in 𝓝 s, (N P : ℤ) ∣ (k:ℤ) - j ∨ (N P : ℤ) ∣ (k:ℤ) - k0 ∨
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 → pc P o j (Bb δ z) ≠ pc P o k β := by
    intro k
    by_cases h1 : (N P : ℤ) ∣ (k:ℤ) - j
    · exact Filter.Eventually.of_forall fun _ => Or.inl h1
    by_cases h2 : (N P : ℤ) ∣ (k:ℤ) - k0
    · exact Filter.Eventually.of_forall fun _ => Or.inr (Or.inl h2)
    have off : ∀ β : ℝ, 0 ≤ β → β ≤ 1 → pc P o j (Bb δ s) ≠ pc P o k β := by
      intro β β0 β1 h
      have inner : Inside P (p P j) (pc P o j (Bb δ s)) := inside_pc P o small j B0.1 B0.2
      rcases eq_or_lt_of_le β0 with z | z
      · rw [h, ← z, pc_zero] at inner
        exact Fp_not_inside P o small _ _ inner
      rcases eq_or_lt_of_le β1 with z' | z'
      · rw [h, z', pc_one] at inner
        exact Fp_not_inside P o small _ _ inner
      have kk : ¬(N P : ℤ) ∣ (k:ℤ) - k0 := h2
      exact tf j k0 k ne0 h1 kk _ _ _ B0.1 B0.2 C0.1 C0.2 z z' E0 h
    have cont : Continuous fun β : ℝ => pc P o k β := by unfold pc; fun_prop
    have closed : IsClosed (pc P o k '' Icc (0:ℝ) 1) := (isCompact_Icc.image cont).isClosed
    have out : pc P o j (Bb δ s) ∉ pc P o k '' Icc (0:ℝ) 1 := by
      rintro ⟨β, hβ, h⟩
      exact off β hβ.1 hβ.2 h.symm
    have cont' : Continuous fun z : ℝ => pc P o j (Bb δ z) := by
      have : Continuous (Bb δ) := (Bb_smooth (δ := δ)).continuous
      unfold pc; fun_prop
    have : ∀ᶠ z in 𝓝 s, pc P o j (Bb δ z) ∉ pc P o k '' Icc (0:ℝ) 1 :=
      cont'.continuousAt.eventually_mem (closed.isOpen_compl.mem_nhds out)
    filter_upwards [this] with z hz
    exact Or.inr (Or.inr fun β β0 β1 h => hz ⟨β, ⟨β0, β1⟩, h.symm⟩)
  have all : ∀ᶠ z in 𝓝 s, 0 < z ∧ z < 1 ∧ ∀ k ∈ Finset.range (N P), (N P : ℤ) ∣ (k:ℤ) - j ∨
      (N P : ℤ) ∣ (k:ℤ) - k0 ∨ ∀ β : ℝ, 0 ≤ β → β ≤ 1 → pc P o j (Bb δ z) ≠ pc P o k β := by
    have h1 : ∀ᶠ z in 𝓝 s, 0 < z := eventually_gt_nhds b0
    have h2 : ∀ᶠ z in 𝓝 s, z < 1 := eventually_lt_nhds b1
    exact h1.and (h2.and ((Finset.eventually_all _).2 fun k _ => near k))
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.1 all
  refine ⟨η, η0, fun x y hx e ns => ?_⟩
  set z := x - 2 * (j:ℝ) with hz
  have dz : dist z s < η := by
    rw [Real.dist_eq, show z - s = x - (2 * (j:ℝ) + s) by rw [hz]; ring]; exact hx
  obtain ⟨z0, z1, hk⟩ := hη dz
  have xz : x = 2*(j:ℝ) + z := by rw [hz]; ring
  rcases param y with ⟨k, q, q0, q1, rfl⟩ | ⟨k, hy⟩
  swap
  · rw [xz, c_piece P i t f δ δ0 δ4 clear j z0 z1, c_joint P i t f δ δ0 δ4 k hy] at e
    exact absurd (e ▸ g_inside P o small δ δ0 d100 j z0 z1) (Fp_not_inside P o small _ k)
  rw [xz, c_piece P i t f δ δ0 δ4 clear j z0 z1, c_piece P i t f δ δ0 δ4 clear k q0 q1, ← ho] at e
  have kj : ¬(N P : ℤ) ∣ k - j := by
    intro h
    apply ns
    obtain ⟨w', hw'⟩ := h
    have pg : Function.Periodic (g P o δ) (N P : ℤ) := g_per P o δ per
    have gk : g P o δ k = g P o δ j := by
      have := pg.int_mul w' j
      simp only [Int.cast_id] at this
      rwa [show j + w' * (N P:ℤ) = k by rw [mul_comm]; omega] at this
    rw [gk] at e
    have zq : z = q := by
      rcases lt_trichotomy z q with h | h | h
      · exact absurd e (g_inj P o small δ δ0 δ4 j z0.le h q1.le)
      · exact h
      · exact absurd e.symm (g_inj P o small δ δ0 δ4 j q0.le h z1.le)
    refine ⟨-w', Or.inl ?_⟩
    have kk : (k:ℝ) = j + (N P : ℝ) * w' := by
      exact_mod_cast (show k = j + (N P:ℤ) * w' by omega)
    rw [xz, zq, kk]; push_cast; ring
  obtain ⟨-, -, E, B, C⟩ := chords P i t f δ δ0 δ4 clear kj z0 z1 q0 q1 e
  have rk := res_dvd P k
  have pk : pc P o (res P k) = pc P o k := pc_per P o per rk
  have kk0 : (N P : ℤ) ∣ k - k0 := by
    rcases hk (res P k) (Finset.mem_range.2 (res_lt P k)) with h | h | h
    · refine absurd ?_ kj
      have := dvd_sub h rk
      rwa [show (res P k : ℤ) - j - ((res P k : ℤ) - k) = k - j by ring] at this
    · have := dvd_sub h rk
      rwa [show (res P k : ℤ) - k0 - ((res P k : ℤ) - k) = k - k0 by ring] at this
    · exact absurd (by rw [pk]; exact E) (h _ C.1.le C.2.le)
  -- the same pair of pieces, so the same point
  have gk : g P o δ k = g P o δ k0 := by
    obtain ⟨w', hw'⟩ := kk0
    have pg : Function.Periodic (g P o δ) (N P : ℤ) := g_per P o δ per
    have := pg.int_mul w' k0
    simp only [Int.cast_id] at this
    rwa [show k0 + w' * (N P:ℤ) = k by rw [mul_comm]; omega] at this
  have cr2 : IsCr P i t δ X (j, z) := by
    refine ⟨a0, a1, ac, z0, z1, k0, q, kc, q0, q1, ?_⟩
    change g P o δ j z = g P o δ k0 q
    rw [← gk]; exact e
  have eq := cross_unique P i t f δ δ0 δ4 clear hX cr2 cr'
  have zs : z = s := congrArg Prod.snd eq
  rw [xz, zs]

end phase

/-! ### The count, and the theorem -/

/-- **The double points of the curve with all corners cut.** -/
theorem doubles_true : Doubles P := by
  have data : ∀ i : ℕ, ∃ (t : ℕ → ℝ) (δ : ℝ), Free P t ∧ TripleFree P (oo P i t) ∧ 0 < δ ∧ δ ≤ 1/200
      ∧ Clear P (oo P i t) δ := by
    intro i
    obtain ⟨t, f, tf⟩ := exists_free P ((i:ℤ)+1)
    obtain ⟨δ, d0, d1, c⟩ := exists_clear P (oo P i t) (oo_small P i t f) (off_sep P _ f) (oo_per P i t)
    exact ⟨t, δ, f, tf, d0, d1, c⟩
  choose t δ f tf d0 d1 clear using data
  refine ⟨fun i => oo P i (t i), δ, fun i => oo_small P i (t i) (f i), d0,
    fun i => (d1 i).trans (by norm_num), fun i => oo_per P i (t i),
    fun i => Ws P i (t i) (δ i) 1, fun i => Ws P i (t i) (δ i) (-1), fun i _ => ?_, ?_⟩
  · refine ⟨fun w hw => ?_, fun w hw => ?_, ?_⟩
    · obtain ⟨σ, h⟩ : ∃ σ : ℤ, w ∈ Ws P i (t i) (δ i) σ := by
        rcases Finset.mem_union.1 hw with h | h
        · exact ⟨1, h⟩
        · exact ⟨-1, h⟩
      obtain ⟨x, -, c⟩ := mem_Ws P i (t i) (δ i) h
      exact ⟨c.2.2.2.1, c.2.2.2.2.1⟩
    · obtain ⟨σ, h⟩ : ∃ σ : ℤ, w ∈ Ws P i (t i) (δ i) σ := by
        rcases Finset.mem_union.1 hw with h | h
        · exact ⟨1, h⟩
        · exact ⟨-1, h⟩
      exact iso P i (t i) (f i) (δ i) (d0 i) (d1 i) (tf i) (clear i) h
    · exact fun x y e => sep_all P i (t i) (f i) (δ i) (d0 i) (d1 i) (tf i) (clear i) x y e
  -- the count
  have one : ∀ (i : ℕ), i < 4 → ∀ (σ : ℤ) (b : Bool), σ = (if b then 1 else -1) →
      (Ws P i (t i) (δ i) σ).card ≤ (P.fulls.filter fun x => ((i:ℤ)+1) ∈ (P.toChain x).badPhases b).card := by
    intro i i4 σ b hσ
    refine (card_Ws P i (t i) (δ i) σ).trans (Finset.card_le_card fun x hx => ?_)
    unfold Xs at hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨full, -, -, all⟩ := hx
    exact ⟨full, (bad_iff P b ((i:ℤ)+1) x).2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hσ ▸ all⟩⟩
  have sum : ∀ (b : Bool), ∑ i ∈ Finset.range 4,
      (P.fulls.filter fun x => ((i:ℤ)+1) ∈ (P.toChain x).badPhases b).card
      = ∑ x ∈ P.fulls, ((P.toChain x).badPhases b).card := by
    intro b
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have sub : (P.toChain x).badPhases b ⊆ Finset.Icc (1:ℤ) 4 := by
      classical
      unfold Chain.badPhases; exact Finset.filter_subset _ _
    have four : Finset.Icc (1:ℤ) 4 = {1, 2, 3, 4} := by decide
    conv_rhs => rw [← Finset.inter_eq_right.2 sub, ← Finset.filter_mem_eq_inter, Finset.card_filter, four]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    norm_num
    ring
  have total : ∑ i ∈ Finset.range 4, ((Ws P i (t i) (δ i) 1).card + (Ws P i (t i) (δ i) (-1)).card)
      ≤ ∑ x ∈ P.fulls, (((P.toChain x).badPhases true).card + ((P.toChain x).badPhases false).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← sum true, ← sum false]
    exact add_le_add (Finset.sum_le_sum fun i hi => one i (Finset.mem_range.1 hi) 1 true rfl)
      (Finset.sum_le_sum fun i hi => one i (Finset.mem_range.1 hi) (-1) false rfl)
  have cost : ∀ x : P.State, (((P.toChain x).badPhases true).card : ℝ) + ((P.toChain x).badPhases false).card
      = 4 * (P.toChain x).cost := fun x => by
    unfold Chain.cost
    rw [volume_badSet, volume_badSet]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => (cost x).symm]
  exact_mod_cast total

/-- **The curve with all corners cut**: `OpenCurve`, with no hypothesis left. -/
theorem open_curve : OpenCurve := open_curve_of_doubles fun _ _ P => doubles_true P

/-- `34 alpha(K) <= 9 Len(K)` for every nontrivial knot type, from the two published theorems. -/
theorem thirty_four (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) (K : Link) (nontrivial : ¬IsUnknot K)
    {n : ℕ} [NeZero n] (C : Closed n) (type : K.Equiv C.link) : 34 * K.arcIndex ≤ 9 * n :=
  lattice_bound_of_doubles IE DP (fun _ _ P => doubles_true P) K nontrivial C type

/-- the weaker bound `117 alpha(K) <= 32 Len(K)` of file 10 -/
theorem one_hundred_seventeen (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) (K : Link)
    (nontrivial : ¬IsUnknot K) {n : ℕ} [NeZero n] (C : Closed n) (type : K.Equiv C.link) :
    117 * K.arcIndex ≤ 32 * n := by
  have := thirty_four IE DP K nontrivial C type
  omega

end Cut
end Lattice
