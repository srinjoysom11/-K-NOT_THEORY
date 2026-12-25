/- **The curve with all corners cut, as a `Front`.** The joint `j` crosses its face in the point `Fp j`, the midpoint
of the face moved by the offset `o j` along the face. The piece `j` runs from `Fp (j-1)` to `Fp j`. It starts in the
direction `vt (j-1)` and ends in the direction `vt j`: across the face, or along it if the two pieces of the joint
lie in the same cube. -/
import Lattice.CutCurve
import Lattice.CutData
import Lattice.SharpFront

open Ropelength Real Set
open scoped ContDiff

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cc)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### Directions on the grid -/

/-- the direction along a face that a step crosses: `+y` for a face crossed in `x`, `+x` for one crossed in `y` -/
def tau (s : Step) : ℂ := if (hv s).1 = 0 then 1 else Complex.I

theorem hor_cases : ∀ s : Step, s.val < 4 → s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide

theorem u_vals : u 0 = 1 ∧ u 1 = -1 ∧ u 2 = Complex.I ∧ u 3 = -Complex.I := by
  have h : hv 0 = (1,0) ∧ hv 1 = (-1,0) ∧ hv 2 = (0,1) ∧ hv 3 = (0,-1) := by decide
  obtain ⟨a, b, c, d⟩ := h
  unfold u; rw [a, b, c, d]; simp

theorem tau_vals : tau 0 = Complex.I ∧ tau 1 = Complex.I ∧ tau 2 = 1 ∧ tau 3 = 1 := by
  have h : (hv 0).1 ≠ 0 ∧ (hv 1).1 ≠ 0 ∧ (hv 2).1 = 0 ∧ (hv 3).1 = 0 := by decide
  obtain ⟨a, b, c, d⟩ := h
  unfold tau; rw [if_neg a, if_neg b, if_pos c, if_pos d]; simp

theorem norm_u {s : Step} (h : s.val < 4) : ‖u s‖ = 1 := by
  obtain ⟨a, b, c, d⟩ := u_vals
  rcases hor_cases s h with r | r | r | r <;> rw [r] <;> simp [a, b, c, d]

theorem norm_tau (s : Step) : ‖tau s‖ = 1 := by unfold tau; split <;> simp

theorem tau_u {s : Step} (h : s.val < 4) : tau s = Complex.I * u s ∨ tau s = -(Complex.I * u s) := by
  obtain ⟨a, b, c, d⟩ := u_vals
  obtain ⟨e, f, g, k⟩ := tau_vals
  rcases hor_cases s h with r | r | r | r <;> subst r
  · left; rw [e, a, mul_one]
  · right; rw [f, b, mul_neg_one, neg_neg]
  · right; rw [g, c, Complex.I_mul_I, neg_neg]
  · left; rw [k, d, mul_neg, Complex.I_mul_I, neg_neg]

/-- two different horizontal steps differ by a half turn or a quarter turn -/
theorem u_rel {a b : Step} (ha : a.val < 4) (hb : b.val < 4) (ne : a ≠ b) :
    ∃ w : ℂ, (w = -1 ∨ w = Complex.I ∨ w = -Complex.I) ∧ u b = u a * w := by
  obtain ⟨e0, e1, e2, e3⟩ := u_vals
  have II := Complex.I_mul_I
  rcases hor_cases a ha with r | r | r | r <;> subst r
  · rcases hor_cases b hb with s | s | s | s <;> subst s
    · exact absurd rfl ne
    · exact ⟨(-1), Or.inl rfl, by simp [e0, e1, e2, e3, II]⟩
    · exact ⟨Complex.I, Or.inr (Or.inl rfl), by simp [e0, e1, e2, e3, II]⟩
    · exact ⟨(-Complex.I), Or.inr (Or.inr rfl), by simp [e0, e1, e2, e3, II]⟩
  · rcases hor_cases b hb with s | s | s | s <;> subst s
    · exact ⟨(-1), Or.inl rfl, by simp [e0, e1, e2, e3, II]⟩
    · exact absurd rfl ne
    · exact ⟨(-Complex.I), Or.inr (Or.inr rfl), by simp [e0, e1, e2, e3, II]⟩
    · exact ⟨Complex.I, Or.inr (Or.inl rfl), by simp [e0, e1, e2, e3, II]⟩
  · rcases hor_cases b hb with s | s | s | s <;> subst s
    · exact ⟨(-Complex.I), Or.inr (Or.inr rfl), by simp [e0, e1, e2, e3, II]⟩
    · exact ⟨Complex.I, Or.inr (Or.inl rfl), by simp [e0, e1, e2, e3, II]⟩
    · exact absurd rfl ne
    · exact ⟨(-1), Or.inl rfl, by simp [e0, e1, e2, e3, II]⟩
  · rcases hor_cases b hb with s | s | s | s <;> subst s
    · exact ⟨Complex.I, Or.inr (Or.inl rfl), by simp [e0, e1, e2, e3, II]⟩
    · exact ⟨(-Complex.I), Or.inr (Or.inr rfl), by simp [e0, e1, e2, e3, II]⟩
    · exact ⟨(-1), Or.inl rfl, by simp [e0, e1, e2, e3, II]⟩
    · exact absurd rfl ne

/-! ### The points on the faces -/

variable (o : ℤ → ℝ) (δ : ℝ)

/-- the point where the joint `j` crosses its face -/
noncomputable def Fp (j : ℤ) : ℂ := mid P (p P j) + (o j : ℂ) * tau (cout P (p P j))

theorem mid_entry (j : ℤ) : mid P (p P (j-1)) = S P (p P j) + u (cin P (p P j)) / 2 := by
  have lt := p_succ_lt P (j-1)
  rw [sub_add_cancel] at lt
  have a : mid P (p P j - 1) = mid P (p P (j-1)) :=
    mid_joint P (j := j-1) (by omega) (by rw [sub_add_cancel]; omega)
  have b := mid_in P (p P j - 1)
  rw [sub_add_cancel] at b
  rw [← a, b]

theorem piece_dirs (j : ℤ) : cin P (p P j) ≠ cout P (p P j) := p_piece P j

/-- the straight direction of the piece `j` -/
noncomputable def Dv (j : ℤ) : ℂ := Fp P o j - Fp P o (j-1)

theorem Dv_eq (j : ℤ) : Dv P o j = (u (cout P (p P j)) - u (cin P (p P j))) / 2
    + ((o j : ℂ) * tau (cout P (p P j)) - (o (j-1) : ℂ) * tau (cout P (p P (j-1)))) := by
  unfold Dv Fp
  rw [mid_entry P j]; unfold mid; ring

/-- the two pieces of the joint `j` lie on the two sides of the face -/
def Across (j : ℤ) : Prop := cin P (p P (j+1)) = (cout P (p P j)).opp

/-- the face of the joint `j` is the face by which the next piece is entered -/
theorem entry_face (j : ℤ) : cin P (p P (j+1)) = (cout P (p P j)).opp ∨ cin P (p P (j+1)) = cout P (p P j) := by
  have m := mid_entry P (j+1)
  rw [add_sub_cancel_right] at m
  unfold mid S at m
  rcases faces (cout_hor P _) (cin_hor P _) m with ⟨-, t⟩ | ⟨-, t⟩
  · exact Or.inr t
  · exact Or.inl t

/-- the slope, against the face of the joint `j`, of the segment from its point to `z` -/
noncomputable def mu (j : ℤ) (z : ℂ) : ℝ :=
  ((z - Fp P o j) * (starRingEnd ℂ) (tau (cout P (p P j)))).re
    / ((z - Fp P o j) * (starRingEnd ℂ) (-u (cout P (p P j)))).re

open Classical in
/-- for two pieces in one cube: the sense of the common direction, so that they do not cross at the face -/
noncomputable def sense (j : ℤ) : ℝ := if mu P o j (Fp P o (j-1)) ≤ mu P o j (Fp P o (j+1)) then 1 else -1

open Classical in
/-- the direction of the curve at the joint `j` -/
noncomputable def vt (j : ℤ) : ℂ :=
  if Across P j then u (cout P (p P j)) else (sense P o j : ℂ) * tau (cout P (p P j))

theorem sense_cases (j : ℤ) : sense P o j = 1 ∨ sense P o j = -1 := by unfold sense; split <;> simp

theorem norm_vt (j : ℤ) : ‖vt P o j‖ = 1 := by
  unfold vt; split
  · exact norm_u (cout_hor P _)
  · rcases sense_cases P o j with h | h <;> rw [h] <;> simp [norm_tau]

/-! ### The offsets are small -/

variable (small : ∀ j, |o j| ≤ 1/100)

include small in
theorem offset_small (j : ℤ) (s : Step) : ‖(o j : ℂ) * tau s‖ ≤ 1/100 := by
  rw [norm_mul, norm_tau, mul_one, Complex.norm_real]; exact small j

include small in
theorem Dv_near (j : ℤ) : ‖Dv P o j - (u (cout P (p P j)) - u (cin P (p P j))) / 2‖ ≤ 1/50 := by
  rw [Dv_eq, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ?_
  linarith [offset_small o small j (cout P (p P j)), offset_small o small (j-1) (cout P (p P (j-1)))]

include small in
theorem Dv_long (j : ℤ) : 1/10 ≤ ‖Dv P o j‖ := by
  obtain ⟨w, hw, e⟩ := u_rel (cin_hor P (p P j)) (cout_hor P (p P j)) (piece_dirs P j)
  have big : 1/2 ≤ ‖(u (cout P (p P j)) - u (cin P (p P j))) / 2‖ := by
    have r : (w - 1).re ≤ -1 := by
      rcases hw with h | h | h <;> rw [h] <;> norm_num
    have n1 : 1 ≤ ‖w - 1‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [abs_of_nonpos (by linarith)]; linarith
    rw [e, show u (cin P (p P j)) * w - u (cin P (p P j)) = u (cin P (p P j)) * (w-1) by ring, norm_div,
      norm_mul, norm_u (cin_hor P _), one_mul]
    simp only [Complex.norm_ofNat]
    linarith
  have := norm_sub_norm_le ((u (cout P (p P j)) - u (cin P (p P j))) / 2) (Dv P o j)
  rw [norm_sub_rev] at this
  linarith [Dv_near P o small j]

/-- a number close to one that is far from the negative real axis is not on it -/
theorem slit_near {z N : ℂ} (h : 1/2 ≤ N.re ∨ 1/2 ≤ |N.im|) (d : ‖z - N‖ ≤ 1/50) : z ∈ Complex.slitPlane := by
  have a := (Complex.abs_re_le_norm (z - N)).trans d
  have b := (Complex.abs_im_le_norm (z - N)).trans d
  rw [Complex.sub_re] at a
  rw [Complex.sub_im] at b
  rw [Complex.mem_slitPlane_iff]
  rcases h with h | h
  · left; linarith [(abs_le.1 a).1]
  · right
    intro c
    rw [c, zero_sub, abs_neg] at b
    linarith

theorem notOpp_near {D N v : ℂ} (h : 1/2 ≤ (N * (starRingEnd ℂ) v).re ∨ 1/2 ≤ |(N * (starRingEnd ℂ) v).im|)
    (nv : ‖v‖ = 1) (d : ‖D - N‖ ≤ 1/50) : NotOpp v D := by
  refine slit_near (N := v * (starRingEnd ℂ) N) ?_ ?_
  · have e : v * (starRingEnd ℂ) N = (starRingEnd ℂ) (N * (starRingEnd ℂ) v) := by
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [e, Complex.conj_re, Complex.conj_im, abs_neg]; exact h
  · rw [← mul_sub, ← map_sub, norm_mul, Complex.norm_conj, nv, one_mul]; exact d

include small in
/-- the direction at a joint is not opposite to the straight direction of a piece next to it -/
theorem vt_notOpp (j : ℤ) : NotOpp (vt P o (j-1)) (Dv P o j) ∧ NotOpp (vt P o j) (Dv P o j) := by
  set a := cin P (p P j) with ha
  set b := cout P (p P j) with hb
  have ah : a.val < 4 := cin_hor P _
  have bh : b.val < 4 := cout_hor P _
  obtain ⟨w, hw, e⟩ := u_rel ah bh (piece_dirs P j)
  have ua : u a * (starRingEnd ℂ) (u a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_u ah]; simp
  have d : ‖Dv P o j - (u b - u a) / 2‖ ≤ 1/50 := Dv_near P o small j
  have II := Complex.I_mul_I
  constructor
  · refine notOpp_near ?_ (norm_vt P o (j-1)) d
    -- the face by which the piece is entered
    have face : vt P o (j-1) = -u a ∨ vt P o (j-1) = Complex.I * u a ∨ vt P o (j-1) = -(Complex.I * u a) := by
      have f := entry_face P (j-1)
      rw [sub_add_cancel, ← ha] at f
      by_cases c : Across P (j-1)
      · left
        unfold Across at c
        rw [sub_add_cancel, ← ha] at c
        unfold vt
        rw [if_pos (by unfold Across; rw [sub_add_cancel, ← ha]; exact c), c, u_opp, neg_neg]
      · have c' : a = cout P (p P (j-1)) := by
          rcases f with f | f
          · exact absurd (show Across P (j-1) by unfold Across; rw [sub_add_cancel, ← ha]; exact f) c
          · exact f
        right
        unfold vt
        rw [if_neg c, ← c']
        rcases sense_cases P o (j-1) with s | s <;> rw [s] <;> rcases tau_u ah with t | t <;> rw [t] <;> simp
    have key : (u b - u a) / 2 = u a * (w - 1) / 2 := by rw [e]; ring
    rw [key]
    rcases face with f | f | f <;> rw [f]
    · have : u a * (w - 1) / 2 * (starRingEnd ℂ) (-u a) = (1 - w) / 2 := by
        rw [map_neg]; linear_combination ((1 - w) / 2) * ua
      rw [this]; left
      rcases hw with h | h | h <;> rw [h] <;> norm_num
    · have : u a * (w - 1) / 2 * (starRingEnd ℂ) (Complex.I * u a) = (w - 1) * (-Complex.I) / 2 := by
        rw [map_mul, Complex.conj_I]; linear_combination (-(w - 1) * Complex.I / 2) * ua
      rw [this]; right
      rcases hw with h | h | h <;> rw [h] <;> norm_num [Complex.div_im, Complex.normSq]
    · have : u a * (w - 1) / 2 * (starRingEnd ℂ) (-(Complex.I * u a)) = (w - 1) * Complex.I / 2 := by
        rw [map_neg, map_mul, Complex.conj_I]; linear_combination ((w - 1) * Complex.I / 2) * ua
      rw [this]; right
      rcases hw with h | h | h <;> rw [h] <;> norm_num [Complex.div_im, Complex.normSq]
  · refine notOpp_near ?_ (norm_vt P o j) d
    have face : vt P o j = u b ∨ vt P o j = Complex.I * u b ∨ vt P o j = -(Complex.I * u b) := by
      unfold vt
      rw [← hb]
      split
      · exact Or.inl rfl
      · right
        rcases sense_cases P o j with s | s <;> rw [s] <;> rcases tau_u bh with t | t <;> rw [t] <;> simp
    have ub : u b * (starRingEnd ℂ) (u b) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_u bh]; simp
    have wc : w * (starRingEnd ℂ) w = 1 := by
      rcases hw with h | h | h <;> rw [h] <;> simp
    have key : (u b - u a) / 2 = u b * (1 - (starRingEnd ℂ) w) / 2 := by
      rw [e]; linear_combination (u a / 2) * wc
    rw [key]
    rcases face with f | f | f <;> rw [f]
    · have : u b * (1 - (starRingEnd ℂ) w) / 2 * (starRingEnd ℂ) (u b) = (1 - (starRingEnd ℂ) w) / 2 := by
        linear_combination ((1 - (starRingEnd ℂ) w) / 2) * ub
      rw [this]; left
      rcases hw with h | h | h <;> rw [h] <;> norm_num
    · have : u b * (1 - (starRingEnd ℂ) w) / 2 * (starRingEnd ℂ) (Complex.I * u b)
          = (1 - (starRingEnd ℂ) w) * (-Complex.I) / 2 := by
        rw [map_mul, Complex.conj_I]; linear_combination (-(1 - (starRingEnd ℂ) w) * Complex.I / 2) * ub
      rw [this]; right
      rcases hw with h | h | h <;> rw [h] <;> norm_num [Complex.div_im, Complex.normSq]
    · have : u b * (1 - (starRingEnd ℂ) w) / 2 * (starRingEnd ℂ) (-(Complex.I * u b))
          = (1 - (starRingEnd ℂ) w) * Complex.I / 2 := by
        rw [map_neg, map_mul, Complex.conj_I]; linear_combination ((1 - (starRingEnd ℂ) w) * Complex.I / 2) * ub
      rw [this]; right
      rcases hw with h | h | h <;> rw [h] <;> norm_num [Complex.div_im, Complex.normSq]

/-! ### The pieces -/

/-- the piece `j` -/
noncomputable def g (j : ℤ) : ℝ → ℂ := G δ (Fp P o (j-1)) (Fp P o j) (vt P o (j-1)) (vt P o j)
noncomputable def g' (j : ℤ) : ℝ → ℂ := G' δ (Fp P o (j-1)) (Fp P o j) (vt P o (j-1)) (vt P o j)

variable (δ0 : 0 < δ) (δ4 : δ ≤ 1/4)

include small δ0 δ4 in
theorem g'_slit (j : ℤ) (x : ℝ) : NotOpp (g' P o δ j x) (Dv P o j) := by
  obtain ⟨h0, h1⟩ := vt_notOpp P o small j
  have inside : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → NotOpp (g' P o δ j x) (Dv P o j) := fun x a b =>
    G'_slit δ0 δ4 h0 h1 (norm_vt P o _) (norm_vt P o _) (Dv_long P o small j) a b
  -- outside `[0,1]` the direction does not change
  have far : ∀ y : ℝ, δ < y → Ab' δ y = 0 := fun y h => by
    unfold Ab'; rw [psi_deriv_large ((one_lt_div δ0).2 h), mul_zero]
  have near : ∀ y : ℝ, y ≤ 0 → Ab' δ y = eps := fun y h => by
    unfold Ab'
    rw [psi_deriv_small (by rw [div_lt_iff₀ δ0]; linarith), mul_one]
  have b0 : ∀ y : ℝ, y ≤ 0 ∨ 1 ≤ y → beta δ y = 0 := fun y h => by
    unfold beta
    rcases h with h | h
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) δ0.le), zero_mul]
    · rw [smoothTransition.zero_of_nonpos (x := 4 * (1-y) / δ)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) δ0.le), mul_zero]
  rcases lt_or_ge x 0 with a | a
  · have e : g' P o δ j x = g' P o δ j 0 := by
      unfold g' G'
      rw [b0 x (Or.inl a.le), b0 0 (Or.inl le_rfl), near x a.le, near 0 le_rfl,
        far (1-x) (by linarith), far (1-0) (by linarith)]
    rw [e]; exact inside 0 le_rfl zero_le_one
  rcases le_or_gt x 1 with b | b
  · exact inside x a b
  · have e : g' P o δ j x = g' P o δ j 1 := by
      unfold g' G'
      rw [b0 x (Or.inr b.le), b0 1 (Or.inr le_rfl), far x (by linarith), far 1 (by linarith),
        near (1-x) (by linarith), near (1-1) (by linarith)]
    rw [e]; exact inside 1 zero_le_one le_rfl

include small δ0 δ4 in
theorem g'_ne (j : ℤ) (x : ℝ) : g' P o δ j x ≠ 0 := by
  intro h
  have := g'_slit P o δ small δ0 δ4 j x
  unfold NotOpp at this
  rw [h, zero_mul] at this
  exact Complex.zero_notMem_slitPlane this

/-! ### The directions -/

/-- the turn of the joint-to-joint step along the piece `j` -/
noncomputable def tn (j : ℤ) : ℝ := turn (vt P o (j-1)) (Dv P o j) + turn (Dv P o j) (vt P o j)

/-- the continuous direction at the joint `j`, in half-turns -/
noncomputable def al (j : ℤ) : ℝ :=
  Complex.arg (vt P o 0) / π + ∑ i ∈ Finset.Ioc 0 j, tn P o i - ∑ i ∈ Finset.Ioc j 0, tn P o i

theorem al_succ (j : ℤ) : al P o j = al P o (j-1) + tn P o j := by
  unfold al
  rcases le_or_gt j 0 with h | h
  · have a : Finset.Ioc 0 j = ∅ := Finset.Ioc_eq_empty (by omega)
    have b : Finset.Ioc 0 (j-1) = ∅ := Finset.Ioc_eq_empty (by omega)
    have c : Finset.Ioc (j-1) 0 = insert j (Finset.Ioc j 0) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [a, b, c, Finset.sum_insert (by simp)]; ring
  · have a : Finset.Ioc j 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    have b : Finset.Ioc (j-1) 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    have c : Finset.Ioc 0 j = insert j (Finset.Ioc 0 (j-1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [a, b, c, Finset.sum_insert (by simp)]; ring

/-- the direction of the straight middle of the piece `j` -/
noncomputable def am (j : ℤ) : ℝ := al P o (j-1) + turn (vt P o (j-1)) (Dv P o j)

/-- the direction along the piece `j` -/
noncomputable def a (j : ℤ) (x : ℝ) : ℝ := am P o j + turn (Dv P o j) (g' P o δ j x)

theorem dir_add' (x y : ℝ) : dir (x + y) = dir x * dir y := by
  unfold dir
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem turn_scale {D z : ℂ} {r : ℝ} (r0 : 0 < r) : turn ((r:ℂ) * D) z = turn D z := by
  unfold turn
  have e : z * (starRingEnd ℂ) ((r:ℂ) * D) = (r:ℂ) * (z * (starRingEnd ℂ) D) := by
    rw [map_mul, Complex.conj_ofReal]; ring
  rw [e, Complex.arg_real_mul _ r0]

theorem turn_scale_right {D z : ℂ} {r : ℝ} (r0 : 0 < r) : turn D (z * (r:ℂ)) = turn D z := by
  unfold turn
  rw [show z * (r:ℂ) * (starRingEnd ℂ) D = (r:ℂ) * (z * (starRingEnd ℂ) D) by ring, Complex.arg_real_mul _ r0]

/-- turning from `D` to `z` and back -/
theorem turn_back {D z : ℂ} (h : NotOpp z D) : turn z D = -turn D z := by
  unfold turn
  have e : D * (starRingEnd ℂ) z = (starRingEnd ℂ) (z * (starRingEnd ℂ) D) := by
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [e, Complex.arg_conj, if_neg (Complex.slitPlane_arg_ne_pi h), neg_div]

include small in
theorem dir_al_step (j : ℤ) (h : dir (al P o (j-1)) = vt P o (j-1)) :
    dir (am P o j) = Dv P o j / (‖Dv P o j‖ : ℂ) := by
  have D0 : Dv P o j ≠ 0 := by
    intro c
    have := Dv_long P o small j
    rw [c, norm_zero] at this; norm_num at this
  unfold am
  rw [dir_add', h, mul_comm, dir_turn (norm_vt P o _) D0]

include small in
theorem turn_dir (j : ℤ) {z : ℂ} (h : dir (al P o (j-1)) = vt P o (j-1)) (z0 : z ≠ 0) :
    dir (am P o j + turn (Dv P o j) z) = z / (‖z‖ : ℂ) := by
  have L : 0 < ‖Dv P o j‖ := lt_of_lt_of_le (by norm_num) (Dv_long P o small j)
  have unit : ‖Dv P o j / (‖Dv P o j‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self L.ne']
  have e : turn (Dv P o j) z = turn (Dv P o j / (‖Dv P o j‖ : ℂ)) z := by
    rw [div_eq_inv_mul, ← Complex.ofReal_inv, turn_scale (inv_pos.2 L)]
  rw [dir_add', dir_al_step P o small j h, e, mul_comm, dir_turn unit z0]

include small in
/-- `al` is a direction of `vt` -/
theorem dir_al (j : ℤ) : dir (al P o j) = vt P o j := by
  have step : ∀ j, dir (al P o (j-1)) = vt P o (j-1) → dir (al P o j) = vt P o j := by
    intro j h
    have v0 : vt P o j ≠ 0 := by
      intro c
      have := norm_vt P o j
      rw [c, norm_zero] at this; norm_num at this
    rw [al_succ, tn, ← add_assoc, ← am, turn_dir P o small j h v0, norm_vt]; simp
  have zero : dir (al P o 0) = vt P o 0 := by
    have e : al P o 0 = Complex.arg (vt P o 0) / π := by
      unfold al; simp
    rw [e]
    unfold dir
    have := Complex.norm_mul_exp_arg_mul_I (vt P o 0)
    rw [norm_vt, Complex.ofReal_one, one_mul] at this
    conv_rhs => rw [← this]
    congr 1; push_cast; field_simp
  induction j using Int.induction_on with
  | zero => exact zero
  | succ i ih => exact step _ (by rwa [add_sub_cancel_right])
  | pred i ih =>
    have v : ∀ j, dir (al P o j) = vt P o j → dir (al P o (j-1)) = vt P o (j-1) := by
      intro j h
      have v0 : vt P o j ≠ 0 := by
        intro c
        have := norm_vt P o j
        rw [c, norm_zero] at this; norm_num at this
      -- going back is turning by the opposite angles
      obtain ⟨h0, h1⟩ := vt_notOpp P o small j
      have D0 : Dv P o j ≠ 0 := by
        intro c
        have := Dv_long P o small j
        rw [c, norm_zero] at this; norm_num at this
      have L : 0 < ‖Dv P o j‖ := lt_of_lt_of_le (by norm_num) (Dv_long P o small j)
      have unit : ‖Dv P o j / (‖Dv P o j‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, norm_norm, div_self L.ne']
      have e : al P o (j-1) = al P o j + turn (vt P o j) (Dv P o j) + turn (Dv P o j) (vt P o (j-1)) := by
        rw [al_succ P o j, tn, turn_back h1, turn_back h0]; ring
      rw [e, dir_add', dir_add', h, mul_comm (vt P o j), dir_turn (norm_vt P o j) D0]
      have s : turn (Dv P o j) (vt P o (j-1)) = turn (Dv P o j / (‖Dv P o j‖ : ℂ)) (vt P o (j-1)) := by
        rw [div_eq_inv_mul, ← Complex.ofReal_inv, turn_scale (inv_pos.2 L)]
      rw [s, mul_comm, dir_turn unit (by
        intro c
        have := norm_vt P o (j-1)
        rw [c, norm_zero] at this; norm_num at this), norm_vt]
      simp
    exact v _ ih

/-! ### Periods -/

variable (per : Function.Periodic o (N P : ℤ))

theorem mid_per (q : ℤ) : mid P (q + K P) = mid P q := by
  unfold mid S site cout; rw [cell_per]
theorem cout_per (q : ℤ) : cout P (q + K P) = cout P q := by unfold cout; rw [cell_per]
theorem cin_per (q : ℤ) : cin P (q + K P) = cin P q := by unfold cin; rw [cell_per]
theorem Mc_per (q : ℤ) : Mc P (q + K P) = Mc P q := by unfold Mc; rw [cell_per]

include per in
theorem Fp_per (j : ℤ) : Fp P o (j + N P) = Fp P o j := by
  unfold Fp; rw [p_per, mid_per, cout_per, per]

theorem shift_sub (j : ℤ) : j + (N P:ℤ) - 1 = (j - 1) + N P := by ring
theorem shift_add (j : ℤ) : j + (N P:ℤ) + 1 = (j + 1) + N P := by ring

include per in
theorem vt_per (j : ℤ) : vt P o (j + N P) = vt P o j := by
  have c : Across P (j + N P) ↔ Across P j := by
    unfold Across; rw [shift_add, p_per, p_per, cin_per, cout_per]
  have m : ∀ z, mu P o (j + N P) z = mu P o j z := fun z => by
    unfold mu; rw [Fp_per P o per, p_per, cout_per]
  have s : sense P o (j + N P) = sense P o j := by
    unfold sense
    rw [shift_sub, shift_add, Fp_per P o per, Fp_per P o per, m, m]
  unfold vt
  by_cases h : Across P j
  · rw [if_pos (c.2 h), if_pos h, p_per, cout_per]
  · rw [if_neg (fun x => h (c.1 x)), if_neg h, s, p_per, cout_per]

include per in
theorem Dv_per (j : ℤ) : Dv P o (j + N P) = Dv P o j := by
  unfold Dv; rw [shift_sub, Fp_per P o per, Fp_per P o per]

include per in
theorem g_per (j : ℤ) : g P o δ (j + N P) = g P o δ j := by
  unfold g; rw [shift_sub, Fp_per P o per, Fp_per P o per, vt_per P o per, vt_per P o per]

include per in
theorem g'_per (j : ℤ) : g' P o δ (j + N P) = g' P o δ j := by
  unfold g'; rw [shift_sub, Fp_per P o per, Fp_per P o per, vt_per P o per, vt_per P o per]

include per in
theorem tn_per (j : ℤ) : tn P o (j + N P) = tn P o j := by
  unfold tn; rw [shift_sub, vt_per P o per, vt_per P o per, Dv_per P o per]

include small per in
theorem winding : ∃ w : ℤ, ∀ j, al P o (j + N P) = al P o j + 2 * w := by
  have const : ∀ j, al P o (j + N P) - al P o j = al P o (N P) - al P o 0 := by
    have step : ∀ j, al P o (j + N P) - al P o j = al P o ((j-1) + N P) - al P o (j-1) := by
      intro j
      rw [al_succ P o (j + N P), al_succ P o j, shift_sub, tn_per P o per]; ring
    intro j
    induction j using Int.induction_on with
    | zero => rw [zero_add]
    | succ i ih => rw [step, add_sub_cancel_right, ih]
    | pred i ih => rw [← step, ih]
  have one : dir (al P o (N P) - al P o 0) = 1 := by
    have a : dir (al P o (N P)) = dir (al P o 0) := by
      rw [dir_al P o small, dir_al P o small]
      have := vt_per P o per 0
      rwa [zero_add] at this
    have z : dir (al P o 0) ≠ 0 := by unfold dir; exact Complex.exp_ne_zero _
    have e : dir (al P o (N P) - al P o 0) * dir (al P o 0) = 1 * dir (al P o 0) := by
      rw [← dir_add', sub_add_cancel, one_mul, a]
    exact mul_right_cancel₀ z e
  obtain ⟨w, hw⟩ : ∃ w : ℤ, al P o (N P) - al P o 0 = 2 * w := by
    unfold dir at one
    obtain ⟨w, hw⟩ := Complex.exp_eq_one_iff.1 one
    refine ⟨w, ?_⟩
    have := congrArg Complex.im hw
    simp at this
    have p0 := Real.pi_pos
    exact mul_left_cancel₀ p0.ne' (by rw [this]; ring)
  exact ⟨w, fun j => by have := const j; linarith⟩

/-! ### The front -/

/-- the direction of the middle of a piece, in quarters of a half-turn -/
noncomputable def nq (j : ℤ) : ℤ := round (4 * am P o j)

noncomputable def wn (w0 : ∃ w : ℤ, ∀ j, al P o (j + N P) = al P o j + 2 * w) : ℤ := Classical.choose w0

include small δ0 δ4 per in
theorem a_smooth (j : ℤ) : ContDiff ℝ ∞ (a P o δ j) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  unfold a
  exact contDiffAt_const.add (turn_slit_smooth (G'_smooth _ _ _ _ _).contDiffAt (g'_slit P o δ small δ0 δ4 j x))

/-- the front, for the value `cc i` of `c` -/
noncomputable def front (i : ℕ) : Front (N P) where
  g := g P o δ
  a := a P o δ
  z j _ := (Mc P (p P j) : ℝ) / 2
  kR j := ⌈cc i + (Mc P (p P j) : ℝ) / 4 - (nq P o j : ℝ) / 4⌉
  kL j := -⌈cc i + (Mc P (p P j) : ℝ) / 4 + (nq P o j : ℝ) / 4⌉
  w := wn P o (winding P o small per)
  N_pos := N_pos P
  smooth_g j := G_smooth _ _ _ _ _
  smooth_a j := a_smooth P o δ small δ0 δ4 per j
  smooth_z j := contDiff_const
  tangent j x _ := by
    have z0 := g'_ne P o δ small δ0 δ4 j x
    refine ⟨‖g' P o δ j x‖, norm_pos_iff.2 z0, ?_⟩
    have d : deriv (g P o δ j) x = g' P o δ j x := (G_deriv δ0 x).deriv
    have e := turn_dir P o small j (dir_al P o small (j-1)) z0
    have n0 : (‖g' P o δ j x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 z0).ne'
    rw [d, a, e, mul_div_cancel₀ _ n0]
  per_g j := g_per P o δ per j
  per_a j x := by
    have w := Classical.choose_spec (winding P o small per) (j-1)
    unfold a am wn
    rw [shift_sub, w, vt_per P o per, Dv_per P o per, g'_per P o δ per]; ring
  per_z j := by funext x; rw [p_per, Mc_per]
  per_kR j := by
    have w := Classical.choose_spec (winding P o small per) (j-1)
    have q : nq P o (j + N P) = nq P o j + 8 * wn P o (winding P o small per) := by
      unfold nq am wn
      rw [shift_sub, w, vt_per P o per, Dv_per P o per]
      rw [← round_add_intCast]
      congr 1; push_cast; ring
    have e : cc i + (Mc P (p P j) : ℝ) / 4 - ((nq P o j + 8 * wn P o (winding P o small per) : ℤ) : ℝ) / 4
        = cc i + (Mc P (p P j) : ℝ) / 4 - (nq P o j : ℝ) / 4
          - ((2 * wn P o (winding P o small per) : ℤ) : ℝ) := by push_cast; ring
    rw [p_per, Mc_per, q, e, Int.ceil_sub_intCast]
  per_kL j := by
    have w := Classical.choose_spec (winding P o small per) (j-1)
    have q : nq P o (j + N P) = nq P o j + 8 * wn P o (winding P o small per) := by
      unfold nq am wn
      rw [shift_sub, w, vt_per P o per, Dv_per P o per]
      rw [← round_add_intCast]
      congr 1; push_cast; ring
    have e : cc i + (Mc P (p P j) : ℝ) / 4 + ((nq P o j + 8 * wn P o (winding P o small per) : ℤ) : ℝ) / 4
        = cc i + (Mc P (p P j) : ℝ) / 4 + (nq P o j : ℝ) / 4
          + ((2 * wn P o (winding P o small per) : ℤ) : ℝ) := by push_cast; ring
    rw [p_per, Mc_per, q, e, Int.ceil_add_intCast]
    ring
  join_g j := by
    change g P o δ j 1 = g P o δ (j+1) 0
    unfold g
    rw [G_one δ0 δ4, add_sub_cancel_right, G_zero δ0 δ4]
  join_a j := by
    have e1 : a P o δ j 1 = al P o j := by
      have h : g' P o δ j 1 = vt P o j * (eps : ℂ) := G'_one δ0 δ4
      unfold a am
      rw [h, turn_scale_right eps_pos, al_succ P o j, tn]; ring
    have e2 : a P o δ (j+1) 0 = al P o j := by
      have h : g' P o δ (j+1) 0 = vt P o j * (eps : ℂ) := by
        unfold g'; rw [G'_zero δ0 δ4, add_sub_cancel_right]
      obtain ⟨h0, -⟩ := vt_notOpp P o small (j+1)
      rw [add_sub_cancel_right] at h0
      unfold a am
      rw [h, turn_scale_right eps_pos, add_sub_cancel_right, turn_back h0]; ring
    rw [e1, e2]

end Cut
end Lattice
