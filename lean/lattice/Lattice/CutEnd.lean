/- **The end of the argument for the curve with all corners cut**, without the double points.

`Doubles P` says what the double points of the curve must satisfy (it is not a published result). `Shape P` says that the curve has the knot type of the polygon. From the two, `open_curve_of` gives
`OpenCurve`: the mean cost of the joints of the curve is computed here. -/
import Lattice.CutFront
import Lattice.Lift
import Lattice.Target
import Lattice.ChainThm

open Ropelength Real Set

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cc sum_cells quarter_sum two_abs)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### Angles -/

/-- the argument of a number in the right half-plane, in half-turns -/
noncomputable def ang1 (w : ℂ) : ℝ := Complex.arg w / π

theorem ang1_arctan {w : ℂ} (h : 0 < w.re) : ang1 w = arctan (w.im / w.re) / π := by
  have a : |w.arg| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  unfold ang1
  rw [← Complex.tan_arg, arctan_tan (abs_lt.1 a).1 (abs_lt.1 a).2]

theorem ang1_bound {w : ℂ} {c : ℝ} (h : 0 < w.re) (b : |w.im| ≤ c * w.re) : |ang1 w| ≤ c / π := by
  have a : |w.arg| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  have le : |w.arg| ≤ |tan w.arg| := by
    rcases le_total 0 w.arg with s | s
    · have := le_tan s (abs_lt.1 a).2
      rw [abs_of_nonneg s, abs_of_nonneg (s.trans this)]; exact this
    · have := le_tan (x := -w.arg) (neg_nonneg.2 s) (by linarith [(abs_lt.1 a).1])
      rw [tan_neg] at this
      rw [abs_of_nonpos s, abs_of_nonpos (by linarith : tan w.arg ≤ 0)]; exact this
  unfold ang1
  rw [abs_div, abs_of_pos pi_pos]
  refine div_le_div_of_nonneg_right (le.trans ?_) pi_pos.le
  rw [Complex.tan_arg, abs_div, abs_of_pos h, div_le_iff₀ h]; exact b

/-- the argument of `e^{i a π} w`, if it stays in the range -/
theorem turn_of_polar {z : ℂ} {r t : ℝ} (r0 : 0 < r) (t0 : -1 < t) (t1 : t ≤ 1)
    (e : z = (r:ℂ) * Complex.exp (((t * π : ℝ) : ℂ) * Complex.I)) : Complex.arg z / π = t := by
  have p := pi_pos
  have h : t * π ∈ Ioc (-π) π := ⟨by nlinarith, by nlinarith⟩
  rw [e, Complex.arg_real_mul _ r0, Complex.arg_exp_mul_I, (toIocMod_eq_self two_pi_pos).2,
    mul_div_cancel_right₀ _ p.ne']
  rw [show -π + 2 * π = π by ring]; exact h

theorem polar (w : ℂ) : w = (‖w‖ : ℂ) * Complex.exp (((ang1 w * π : ℝ) : ℂ) * Complex.I) := by
  unfold ang1
  rw [div_mul_cancel₀ _ pi_pos.ne']
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

theorem quarter_I (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Complex.exp (((s/2 * π : ℝ) : ℂ) * Complex.I) = (s:ℂ) * Complex.I := by
  rcases hs with h | h <;> subst h
  · rw [show ((1/2 * π : ℝ) : ℂ) = (π:ℂ)/2 by push_cast; ring, Complex.exp_pi_div_two_mul_I]; simp
  · rw [show ((-1/2 * π : ℝ) : ℂ) * Complex.I = -((π:ℂ)/2 * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]; simp

/-! ### The chords seen from their faces -/

/-- what is known of a chord: nominally `(1 - b)/2` with `b` one of `-1, i, -i`, up to `1/50` -/
theorem chord_cone {w N : ℂ} (hN : N = 1 ∨ N = (1 + Complex.I)/2 ∨ N = (1 - Complex.I)/2)
    (d : ‖w - N‖ ≤ 1/50) : 12/25 ≤ w.re ∧ |w.im| ≤ (6/5) * w.re := by
  have re := (abs_le.1 ((Complex.abs_re_le_norm _).trans d))
  have im := (abs_le.1 ((Complex.abs_im_le_norm _).trans d))
  rw [Complex.sub_re] at re
  rw [Complex.sub_im] at im
  have a : 1/2 ≤ N.re ∧ |N.im| ≤ N.re := by
    rcases hN with h | h | h <;> subst h <;> norm_num [abs_of_nonneg, abs_of_nonpos]
  have b := abs_le.1 a.2
  have l : 12/25 ≤ w.re := by linarith [re.1, a.1]
  exact ⟨l, abs_le.2 ⟨by linarith [re.2, im.1, b.1], by linarith [re.1, im.2, b.2]⟩⟩

theorem chord_ang {w N : ℂ} (hN : N = 1 ∨ N = (1 + Complex.I)/2 ∨ N = (1 - Complex.I)/2)
    (d : ‖w - N‖ ≤ 1/50) : 0 < w.re ∧ |ang1 w| < 2/5 := by
  obtain ⟨a, b⟩ := chord_cone hN d
  have r : 0 < w.re := by linarith
  refine ⟨r, (ang1_bound r b).trans_lt ?_⟩
  rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_three]

theorem nominal_cases {s e : Step} (hs : s.val < 4) (he : e.val < 4) (ne : e ≠ s) :
    (1 - u e * (starRingEnd ℂ) (u s))/2 = 1 ∨ (1 - u e * (starRingEnd ℂ) (u s))/2 = (1 + Complex.I)/2
      ∨ (1 - u e * (starRingEnd ℂ) (u s))/2 = (1 - Complex.I)/2 := by
  obtain ⟨a, b, c, d⟩ := u_vals
  rcases hor_cases s hs with h | h | h | h <;> rcases hor_cases e he with k | k | k | k <;> subst h k <;>
    first
      | exact absurd rfl ne
      | (simp [a, b, c, d, Complex.conj_I] <;> norm_num)

theorem u_conj {s : Step} (hs : s.val < 4) : u s * (starRingEnd ℂ) (u s) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_u hs]; simp

theorem tau_sign {s : Step} (hs : s.val < 4) : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ tau s = (t:ℂ) * Complex.I * u s := by
  rcases tau_u hs with h | h
  · exact ⟨1, Or.inl rfl, by rw [h]; push_cast; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [h]; push_cast; ring⟩

/-! ### The turn at a joint -/

section

variable (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100)
include small

/-- **At a joint the curve turns by at most a half-turn.** -/
theorem turn_joint (j : ℤ) : |turn (Dv P o j) (vt P o j) + turn (vt P o j) (Dv P o (j+1))| ≤ 1 := by
  set s := cout P (p P j) with hs
  set e := cin P (p P j) with he
  set s2 := cout P (p P (j+1)) with hs2
  set e2 := cin P (p P (j+1)) with he2
  have sh : s.val < 4 := cout_hor P _
  have eh : e.val < 4 := cin_hor P _
  have s2h : s2.val < 4 := cout_hor P _
  have e2h : e2.val < 4 := cin_hor P _
  have es : e ≠ s := piece_dirs P j
  have es2 : e2 ≠ s2 := piece_dirs P (j+1)
  set U := u s with hU
  have UU : U * (starRingEnd ℂ) U = 1 := u_conj sh
  have nU : ‖(starRingEnd ℂ) U‖ = 1 := by rw [Complex.norm_conj]; exact norm_u sh
  set w1 := Dv P o j * (starRingEnd ℂ) U with hw1
  set w2 := Dv P o (j+1) * (starRingEnd ℂ) U with hw2
  have D1 : Dv P o j = w1 * U := by rw [hw1, mul_assoc, mul_comm ((starRingEnd ℂ) U), UU, mul_one]
  have D2 : Dv P o (j+1) = w2 * U := by rw [hw2, mul_assoc, mul_comm ((starRingEnd ℂ) U), UU, mul_one]
  have close : ∀ (D N : ℂ), ‖D - N‖ ≤ 1/50 → ‖D * (starRingEnd ℂ) U - N * (starRingEnd ℂ) U‖ ≤ 1/50 := by
    intro D N h
    rw [← sub_mul, norm_mul, nU, mul_one]; exact h
  have n1 := close _ _ (Dv_near P o small j)
  rw [← hs, ← he, ← hU, ← hw1, show (U - u e)/2 * (starRingEnd ℂ) U = (1 - u e * (starRingEnd ℂ) U)/2 by
    rw [← UU]; ring] at n1
  obtain ⟨r1, a1⟩ := chord_ang (nominal_cases sh eh es) n1
  have n2 := close _ _ (Dv_near P o small (j+1))
  rw [← hs2, ← he2, ← hw2] at n2
  -- the angle of `D · conj (t U)` against `v`
  have turns : ∀ z w : ℂ, turn (w * U) (z * U) = turn w z := by
    intro z w
    unfold turn
    rw [map_mul, show z * U * ((starRingEnd ℂ) w * (starRingEnd ℂ) U) = z * (starRingEnd ℂ) w * (U * (starRingEnd ℂ) U) by
      ring, UU, mul_one]
  have pos1 : 0 < ‖w1‖ := norm_pos_iff.2 fun h => by rw [h, Complex.zero_re] at r1; exact lt_irrefl _ r1
  by_cases c : Across P j
  · have c' : e2 = s.opp := c
    have v : vt P o j = 1 * U := by
      unfold vt; rw [if_pos c, one_mul]
    have N2 : (u s2 - u e2)/2 * (starRingEnd ℂ) U = (1 - u s2.opp * (starRingEnd ℂ) U)/2 := by
      rw [c', u_opp, u_opp, ← hU, ← UU]; ring
    rw [N2] at n2
    have ne : s2.opp ≠ s := by
      intro h
      refine es2 ?_
      rw [c', ← h]
      exact (by decide : ∀ t : Step, t.opp.opp = t) s2
    have oh : s2.opp.val < 4 := by
      have : ∀ t : Step, t.val < 4 → t.opp.val < 4 := by decide
      exact this s2 s2h
    obtain ⟨r2, a2⟩ := chord_ang (nominal_cases sh oh ne) n2
    have pos2 : 0 < ‖w2‖ := norm_pos_iff.2 fun h => by rw [h, Complex.zero_re] at r2; exact lt_irrefl _ r2
    have t1 : turn (Dv P o j) (vt P o j) = -ang1 w1 := by
      rw [v, D1, turns]
      unfold turn
      refine turn_of_polar pos1 (by linarith [(abs_lt.1 a1).2]) (by linarith [(abs_lt.1 a1).1]) ?_
      rw [one_mul]
      conv_lhs => rw [polar w1]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring_nf
    have t2 : turn (vt P o j) (Dv P o (j+1)) = ang1 w2 := by
      rw [v, D2, turns]
      unfold turn ang1
      rw [map_one, mul_one]
    rw [t1, t2, abs_le]
    have x := abs_lt.1 a1
    have y := abs_lt.1 a2
    constructor <;> linarith [x.1, x.2, y.1, y.2]
  · have c' : e2 = s := (entry_face P j).resolve_left c
    have v : vt P o j = ((sense P o j : ℂ) * tau s) := by unfold vt; rw [if_neg c]
    obtain ⟨t, th, tt⟩ := tau_sign sh
    rw [← hU] at tt
    have N2 : (u s2 - u e2)/2 * (starRingEnd ℂ) U = -((1 - u s2 * (starRingEnd ℂ) U)/2) := by
      rw [c', ← hU, ← UU]; ring
    rw [N2] at n2
    have n2' : ‖-w2 - (1 - u s2 * (starRingEnd ℂ) U)/2‖ ≤ 1/50 := by
      rw [← norm_neg]; rwa [show -(-w2 - (1 - u s2 * (starRingEnd ℂ) U)/2)
        = w2 - -((1 - u s2 * (starRingEnd ℂ) U)/2) by ring]
    have ne : s2 ≠ s := fun h => es2 (c'.trans h.symm)
    obtain ⟨r2, a2⟩ := chord_ang (nominal_cases sh s2h ne) n2'
    have pos2 : 0 < ‖-w2‖ := norm_pos_iff.2 fun h => by rw [h, Complex.zero_re] at r2; exact lt_irrefl _ r2
    set σ : ℝ := sense P o j * t with hσ
    have σh : σ = 1 ∨ σ = -1 := by
      rcases sense_cases P o j with a | a <;> rcases th with b | b <;> rw [hσ, a, b] <;> norm_num
    have v' : vt P o j = ((σ:ℂ) * Complex.I) * U := by rw [v, tt, hσ]; push_cast; ring
    set x := ang1 w1 with hx
    set y := ang1 (-w2) with hy
    have xb := abs_lt.1 a1
    have yb := abs_lt.1 a2
    have t1 : turn (Dv P o j) (vt P o j) = σ/2 - x := by
      rw [v', D1, turns]
      unfold turn
      refine turn_of_polar pos1 ?_ ?_ ?_
      · rcases σh with a | a <;> rw [a] <;> linarith [xb.1, xb.2]
      · rcases σh with a | a <;> rw [a] <;> linarith [xb.1, xb.2]
      · rw [← quarter_I σ σh]
        conv_lhs => rw [polar w1]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          mul_left_comm, ← Complex.exp_add, ← hx]
        congr 2; push_cast; ring
    have t2 : turn (vt P o j) (Dv P o (j+1)) = σ/2 + y := by
      rw [v', D2, turns]
      unfold turn
      refine turn_of_polar pos2 ?_ ?_ ?_
      · rcases σh with a | a <;> rw [a] <;> linarith [yb.1, yb.2]
      · rcases σh with a | a <;> rw [a] <;> linarith [yb.1, yb.2]
      · have m : w2 * (starRingEnd ℂ) ((σ:ℂ) * Complex.I) = -w2 * ((σ:ℂ) * Complex.I) := by
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
        rw [m, ← quarter_I σ σh]
        conv_lhs => rw [polar (-w2)]
        rw [mul_assoc, ← Complex.exp_add, ← hy]
        congr 2; push_cast; ring
    rw [t1, t2]
    -- the two chords, seen from the joint
    have A : Fp P o (j-1) - Fp P o j = -(w1 * U) := by rw [← D1]; unfold Dv; ring
    have B : Fp P o (j+1) - Fp P o j = w2 * U := by
      rw [← D2]; unfold Dv; rw [add_sub_cancel_right]
    have mval : ∀ z : ℂ, ∀ w : ℂ, ∀ k : ℝ, k ≠ 0 → z - Fp P o j = (k:ℂ) * (w * U) → 
        mu P o j z = -(t * (w.im / w.re)) := by
      intro z w k k0 h
      unfold mu
      rw [h, ← hs, ← hU, tt]
      have a : (k:ℂ) * (w * U) * (starRingEnd ℂ) ((t:ℂ) * Complex.I * U) = ((k * t : ℝ) : ℂ) * (w * -Complex.I) := by
        rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast
        linear_combination (-(k:ℂ) * w * t * Complex.I) * UU
      have b : (k:ℂ) * (w * U) * (starRingEnd ℂ) (-U) = ((-k : ℝ) : ℂ) * w := by
        rw [map_neg]; push_cast; linear_combination (-(k:ℂ) * w) * UU
      rw [a, b, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have c : (w * -Complex.I).re = w.im := by simp
      rw [c]
      by_cases z : w.re = 0
      · simp [z]
      · field_simp
    have m1 : mu P o j (Fp P o (j-1)) = -(t * (w1.im / w1.re)) :=
      mval _ w1 (-1) (by norm_num) (by rw [A]; push_cast; ring)
    have m2 : mu P o j (Fp P o (j+1)) = -(t * ((-w2).im / (-w2).re)) :=
      mval _ (-w2) (-1) (by norm_num) (by rw [B]; push_cast; ring)
    have X : x = arctan (w1.im / w1.re) / π := ang1_arctan r1
    have Y : y = arctan ((-w2).im / (-w2).re) / π := ang1_arctan r2
    have mono : ∀ p q : ℝ, p ≤ q → arctan p / π ≤ arctan q / π := fun p q h =>
      div_le_div_of_nonneg_right (arctan_strictMono.monotone h) pi_pos.le
    have key : σ * (y - x) ≤ 0 := by
      unfold sense at hσ
      rw [m1, m2] at hσ
      split at hσ
      next le =>
        rcases th with b | b <;> rw [b] at le hσ
        · have := mono ((-w2).im / (-w2).re) (w1.im / w1.re) (by linarith)
          rw [← X, ← Y] at this
          rw [hσ]; linarith
        · have := mono (w1.im / w1.re) ((-w2).im / (-w2).re) (by linarith)
          rw [← X, ← Y] at this
          rw [hσ]; linarith
      next gt =>
        rcases th with b | b <;> rw [b] at gt hσ
        · have := mono (w1.im / w1.re) ((-w2).im / (-w2).re) (by linarith)
          rw [← X, ← Y] at this
          rw [hσ]; linarith
        · have := mono ((-w2).im / (-w2).re) (w1.im / w1.re) (by linarith)
          rw [← X, ← Y] at this
          rw [hσ]; linarith
    rw [abs_le]
    rcases σh with a | a <;> rw [a] at key ⊢ <;> constructor <;> linarith [xb.1, xb.2, yb.1, yb.2]

/-! ### The direction of a piece, rounded -/

omit small in
/-- the chord of a piece without offsets has the direction `qdir / 4` -/
theorem nominal_dir {a s : Step} (ha : a.val < 4) (hs : s.val < 4) (ne : s ≠ a.opp) :
    ∃ r : ℝ, 0 < r ∧ (u s - u a.opp)/2 = (r:ℂ) * dir ((qdir a s : ℝ)/4) := by
  have sq : (0:ℝ) < √2 := by positivity
  have s2 : (√2:ℂ) * (√2:ℂ) = 2 := by exact_mod_cast Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have d : ∀ k : ℕ, dir ((k:ℝ)/4) = Complex.exp (((π/4 : ℝ) : ℂ) * Complex.I) ^ k := fun k => by
    unfold dir; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have z : Complex.exp (((π/4 : ℝ) : ℂ) * Complex.I) = (√2:ℂ)/2 * (1 + Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi_div_four, sin_pi_div_four]
    push_cast; ring
  set z8 := Complex.exp (((π/4 : ℝ) : ℂ) * Complex.I) with hz
  have z2 : z8^2 = Complex.I := by
    rw [z]; linear_combination ((1 + Complex.I)^2/4) * s2 + (1/2) * Complex.I_sq
  have p0 : z8^0 = 1 := pow_zero _
  have p1 : z8^1 = (√2:ℂ)/2 * (1 + Complex.I) := by rw [pow_one]; exact z
  have p3 : z8^3 = (√2:ℂ)/2 * (-1 + Complex.I) := by
    rw [pow_succ, z2, z]; linear_combination ((√2:ℂ)/2) * Complex.I_sq
  have p4 : z8^4 = -1 := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, z2, Complex.I_sq]
  have p5 : z8^5 = (√2:ℂ)/2 * (-1 - Complex.I) := by rw [show (5:ℕ) = 4+1 from rfl, pow_add, p4, p1]; ring
  have p6 : z8^6 = -Complex.I := by rw [show (6:ℕ) = 4+2 from rfl, pow_add, p4, z2]; ring
  have p7 : z8^7 = (√2:ℂ)/2 * (1 - Complex.I) := by rw [show (7:ℕ) = 4+3 from rfl, pow_add, p4, p3]; ring
  have h : qdir 0 0 = 0 ∧ qdir 0 2 = 1 ∧ qdir 0 3 = 7 ∧ qdir 1 1 = 4 ∧ qdir 1 2 = 3 ∧ qdir 1 3 = 5 ∧
      qdir 2 0 = 1 ∧ qdir 2 1 = 3 ∧ qdir 2 2 = 2 ∧ qdir 3 0 = 7 ∧ qdir 3 1 = 5 ∧ qdir 3 3 = 6 := by decide
  obtain ⟨h00, h02, h03, h11, h12, h13, h20, h21, h22, h30, h31, h33⟩ := h
  have o : (0:Step).opp = 1 ∧ (1:Step).opp = 0 ∧ (2:Step).opp = 3 ∧ (3:Step).opp = 2 := by decide
  obtain ⟨o0, o1, o2, o3⟩ := o
  obtain ⟨v0, v1, v2, v3⟩ := u_vals
  have axis : ∀ (w : ℂ) (k : ℕ), w = z8^k → ∃ r : ℝ, 0 < r ∧ w = (r:ℂ) * dir ((k:ℝ)/4) :=
    fun w k h => ⟨1, one_pos, by rw [d, h]; simp⟩
  have diag : ∀ (w : ℂ) (k : ℕ), w * (√2:ℂ) = z8^k →
      ∃ r : ℝ, 0 < r ∧ w = (r:ℂ) * dir ((k:ℝ)/4) := by
    intro w k h
    refine ⟨√2/2, by positivity, ?_⟩
    rw [d]
    push_cast
    linear_combination ((√2:ℂ)/2) * h - (w/2) * s2
  rcases hor_cases a ha with x | x | x | x <;> rcases hor_cases s hs with y | y | y | y <;> subst x y
  all_goals simp only [o0, o1, o2, o3] at ne ⊢
  all_goals first
    | exact absurd rfl ne
    | simp only [h00, h02, h03, h11, h12, h13, h20, h21, h22, h30, h31, h33]
  all_goals simp only [v0, v1, v2, v3]
  · exact axis _ _ (by rw [p0]; ring)
  · refine diag _ _ ?_; rw [p1]; ring
  · refine diag _ _ ?_; rw [p7]; ring
  · exact axis _ _ (by rw [p4]; ring)
  · refine diag _ _ ?_; rw [p3]; ring
  · refine diag _ _ ?_; rw [p5]; ring
  · refine diag _ _ ?_; rw [p1]; ring
  · refine diag _ _ ?_; rw [p3]; ring
  · exact axis _ _ (by rw [z2]; ring)
  · refine diag _ _ ?_; rw [p7]; ring
  · refine diag _ _ ?_; rw [p5]; ring
  · exact axis _ _ (by rw [p6]; ring)

omit small in
theorem cin_w (q : ℤ) : cin P q = (P.w (cell P q).1).opp := rfl

/-- `4 am` is within `1/4` of `dirq` modulo `8` -/
theorem am_near (j : ℤ) : ∃ k : ℤ, |4 * am P o j - (P.dirq (cell P (p P j)) + 8 * k)| < 1/4 := by
  set c := cell P (p P j) with hc
  set a := P.w c.1 with ha
  set s := P.fout c with hs
  have sh : s.val < 4 := P.hor_fout _
  have eh : (P.fin c).val < 4 := P.hor_fin _
  have ah : a.val < 4 := by
    have : ∀ t : Step, t.opp.val < 4 → t.val < 4 := by decide
    exact this a eh
  have e : P.fin c = a.opp := rfl
  have es : P.fin c ≠ s := piece_dirs P j
  obtain ⟨r, r0, nom⟩ := nominal_dir ah sh (by rw [← e]; exact es.symm)
  set q := P.dirq c with hq
  have q' : qdir a s = q := rfl
  rw [q'] at nom
  -- the chord against the nominal chord
  have near := Dv_near P o small j
  have ci : cin P (p P j) = a.opp := e
  have co : cout P (p P j) = s := rfl
  rw [co, ci, nom] at near
  set D := Dv P o j with hD
  have dn : ‖dir ((q:ℝ)/4)‖ = 1 := by unfold dir; exact Complex.norm_exp_ofReal_mul_I _
  have dd : dir ((q:ℝ)/4) * (starRingEnd ℂ) (dir ((q:ℝ)/4)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, dn]; simp
  set w := D * (starRingEnd ℂ) (dir ((q:ℝ)/4)) with hw
  have wn : ‖w - (r:ℂ)‖ ≤ 1/50 := by
    have : w - (r:ℂ) = (D - (r:ℂ) * dir ((q:ℝ)/4)) * (starRingEnd ℂ) (dir ((q:ℝ)/4)) := by
      rw [hw]; linear_combination (r:ℂ) * dd
    rw [this, norm_mul, Complex.norm_conj, dn, mul_one]; exact near
  have rl : 1/2 ≤ r := by
    have a1 : r = ‖(r:ℂ) * dir ((q:ℝ)/4)‖ := by
      rw [norm_mul, dn, mul_one, Complex.norm_real, Real.norm_of_nonneg r0.le]
    rw [← nom] at a1
    have : ∀ s t : Step, s.val < 4 → t.val < 4 → s ≠ t → 1/2 ≤ ‖(u s - u t)/2‖ := by
      intro s t hs ht ne
      obtain ⟨v0, v1, v2, v3⟩ := u_vals
      have big : ∀ z : ℂ, 1/2 ≤ |z.re| ∨ 1/2 ≤ |z.im| → 1/2 ≤ ‖z‖ := fun z h =>
        h.elim (fun h => h.trans (Complex.abs_re_le_norm _)) (fun h => h.trans (Complex.abs_im_le_norm _))
      refine big _ ?_
      rcases hor_cases s hs with x | x | x | x <;> rcases hor_cases t ht with y | y | y | y <;> subst x y <;>
        first
          | exact absurd rfl ne
          | (simp only [v0, v1, v2, v3]; norm_num [abs_of_nonneg, abs_of_nonpos])
    have h := this s a.opp sh (e ▸ eh) (fun h => es (e.trans h.symm))
    linarith
  have wre := abs_le.1 ((Complex.abs_re_le_norm _).trans wn)
  have wim := (Complex.abs_im_le_norm _).trans wn
  rw [Complex.sub_re, Complex.ofReal_re] at wre
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at wim
  have wpos : 0 < w.re := by linarith [wre.1]
  have sm : |ang1 w| < 1/16 := by
    refine (ang1_bound (c := 1/20) wpos (wim.trans (by linarith [wre.1]))).trans_lt ?_
    rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_three]
  -- the two expressions of the direction of `D`
  have D0 : D ≠ 0 := by
    intro h
    rw [hw, h, zero_mul, Complex.zero_re] at wpos; exact lt_irrefl _ wpos
  have da := dir_al_step P o small j (dir_al P o small (j-1))
  rw [← hD] at da
  have Dw : D = w * dir ((q:ℝ)/4) := by rw [hw]; linear_combination (-D) * dd
  have nw : ‖D‖ = ‖w‖ := by rw [Dw, norm_mul, dn, mul_one]
  have pw : (‖w‖:ℂ) ≠ 0 := by
    have : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at wpos; exact lt_irrefl _ wpos
    exact_mod_cast (norm_pos_iff.2 this).ne'
  have other : D / (‖D‖:ℂ) = dir (ang1 w + (q:ℝ)/4) := by
    have p := polar w
    have dw : dir (ang1 w) = Complex.exp (((ang1 w * π : ℝ) : ℂ) * Complex.I) := by
      unfold dir; congr 1; push_cast; ring
    rw [← dw] at p
    rw [dir_add', nw, div_eq_iff pw]
    linear_combination Dw + dir ((q:ℝ)/4) * p
  rw [other] at da
  unfold dir at da
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 da
  have hk' : am P o j = ang1 w + (q:ℝ)/4 + 2 * k := by
    have h := congrArg Complex.im hk
    simp at h
    have : π * am P o j = π * (ang1 w + (q:ℝ)/4 + 2 * k) := by linear_combination h
    exact mul_left_cancel₀ pi_pos.ne' this
  refine ⟨k, ?_⟩
  rw [hk']
  have e : 4 * (ang1 w + (q:ℝ)/4 + 2 * k) - ((q:ℝ) + 8 * k) = 4 * ang1 w := by ring
  rw [e, abs_mul]; norm_num; linarith

/-- the turn between the rounded directions -/
theorem nq_step (j : ℤ) : |nq P o (j+1) - nq P o j| ≤ 4 ∧
    (8:ℤ) ∣ (nq P o (j+1) - nq P o j) - ((P.dirq (cell P (p P (j+1))) : ℤ) - P.dirq (cell P (p P j))) := by
  have val : ∀ j, ∃ k : ℤ, nq P o j = P.dirq (cell P (p P j)) + 8 * k ∧ |4 * am P o j - (nq P o j : ℝ)| < 1/4 := by
    intro j
    obtain ⟨k, h⟩ := am_near P o small j
    have e : nq P o j = P.dirq (cell P (p P j)) + 8 * k := by
      unfold nq
      rw [round_eq, Int.floor_eq_iff]
      have := abs_lt.1 h
      push_cast; constructor <;> linarith [this.1, this.2]
    exact ⟨k, e, by rw [e]; push_cast; exact h⟩
  obtain ⟨k, a, b⟩ := val j
  obtain ⟨l, c, d⟩ := val (j+1)
  refine ⟨?_, ?_⟩
  swap
  · exact ⟨l - k, by rw [a, c]; ring⟩
  have step : am P o (j+1) - am P o j
      = turn (Dv P o j) (vt P o j) + turn (vt P o j) (Dv P o (j+1)) := by
    unfold am
    rw [add_sub_cancel_right, al_succ, tn]; ring
  have t := abs_le.1 (turn_joint P o small j)
  rw [← step] at t
  have x := abs_lt.1 b
  have y := abs_lt.1 d
  have u : ((nq P o (j+1) - nq P o j : ℤ) : ℝ) < 5 := by
    push_cast; linarith [t.2, x.1, y.2]
  have v : (-5 : ℝ) < ((nq P o (j+1) - nq P o j : ℤ) : ℝ) := by
    push_cast; linarith [t.1, x.2, y.1]
  have u' : nq P o (j+1) - nq P o j < 5 := by exact_mod_cast u
  have v' : -5 < nq P o (j+1) - nq P o j := by exact_mod_cast v
  exact abs_le.2 ⟨by omega, by omega⟩

/-! ### The joints of the curve are the joints of the polygon -/

omit o small in
theorem next_pow_cell (q : ℤ) (m : ℕ) : (P.next ^ m) (cell P q) = cell P (q + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, ← cell_succ]
    congr 1; push_cast; ring

omit o small in
theorem gap_piece (j : ℤ) : (P.gap (cell P (p P j)) : ℤ) = p P (j+1) - p P j
    ∧ P.nextPiece (cell P (p P j)) = cell P (p P (j+1)) := by
  set c := cell P (p P j) with hc
  have nr : ¬P.IsRev c := p_piece P j
  have lt := p_succ_lt P j
  set m := (p P (j+1) - p P j).toNat with hm
  have mm : p P j + (m:ℤ) = p P (j+1) := by omega
  have g : P.gap c = m := by
    unfold Polygon.gap
    rw [dif_pos nr]
    refine (Nat.find_eq_iff _).2 ⟨⟨by omega, ?_⟩, fun k hk h => h.2 ?_⟩
    · rw [hc, next_pow_cell, mm]; exact p_piece P (j+1)
    · rw [hc, next_pow_cell]
      exact between P (j := j) (by omega) (by omega)
  refine ⟨by rw [g]; omega, ?_⟩
  unfold Polygon.nextPiece
  rw [g, hc, next_pow_cell, mm]

omit o small in
theorem sum_pieces (f : P.Cell' → ℝ) (rev : ∀ c, P.IsRev c → f c = 0) :
    ∑ j ∈ Finset.range (N P), f (cell P (p P j)) = ∑ c, f c := by
  have N0 : (0:ℤ) < N P := by exact_mod_cast N_pos P
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun c => ¬P.IsRev c) (f := f)
    fun c _ h r => h (rev c r)]
  refine Finset.sum_bij (fun j _ => cell P (p P j)) (fun j _ => ?_) (fun a ha b hb e => ?_) (fun c hc => ?_)
    fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p_piece P j⟩
  · rw [Finset.mem_range] at ha hb
    obtain ⟨t, ht⟩ := p_cell P e
    have a0 : t = 0 := by
      have x : (N P : ℤ) * t < (N P : ℤ) * 1 := by omega
      have y : (N P : ℤ) * (-1) < (N P : ℤ) * t := by omega
      have x' := lt_of_mul_lt_mul_left x N0.le
      have y' := lt_of_mul_lt_mul_left y N0.le
      omega
    rw [a0, mul_zero] at ht; omega
  · have nr := (Finset.mem_filter.1 hc).2
    obtain ⟨q, -, -, hq⟩ := Sharp.cell_surj P c
    have : ¬IsR P q := by rw [isR_iff, hq]; exact nr
    obtain ⟨j, hj⟩ := p_surj P this
    have m0 := Int.emod_nonneg j N0.ne'
    have m1 := Int.emod_lt_of_pos j N0
    have d := Int.emod_add_mul_ediv j (N P)
    have per : Function.Periodic (fun i => cell P (p P i)) (N P : ℤ) := fun i => by
      simp only; rw [p_per, cell_per]
    refine ⟨(j % (N P:ℤ)).toNat, Finset.mem_range.2 (by omega), ?_⟩
    have e := per.int_mul (j / (N P:ℤ)) (j % (N P:ℤ))
    simp only [Int.cast_id] at e
    rw [mul_comm, d, hj, hq] at e
    show cell P (p P ((j % (N P:ℤ)).toNat : ℤ)) = c
    rw [Int.toNat_of_nonneg m0]; exact e.symm

/-! ### The average over the four constants -/

variable (δ : ℝ) (δ0 : 0 < δ) (δ4 : δ ≤ 1/4) (per : Function.Periodic o (N P))

/-- the four constants together: the jumps of the lifts at the joint `j` cost at most `jointCost` -/
theorem jumps (j : ℤ) : ∑ i ∈ Finset.range 4,
    (|((front P o δ small δ0 δ4 per i).kR (j+1) : ℝ) - (front P o δ small δ0 δ4 per i).kR j|
      + |((front P o δ small δ0 δ4 per i).kL (j+1) : ℝ) - (front P o δ small δ0 δ4 per i).kL j|)
    ≤ 8 * P.jointCost (cell P (p P j)) := by
  set M0 := Mc P (p P j) with hM0
  set M1 := Mc P (p P (j+1)) with hM1
  set n0 := nq P o j with hn0
  set n1 := nq P o (j+1) with hn1
  have R : ∀ (i : ℕ) (k : ℤ), ((front P o δ small δ0 δ4 per i).kR k : ℝ)
      = (⌈cc i + ((Mc P (p P k) - nq P o k : ℤ) : ℝ) / 4⌉ : ℝ) := fun i k => by
    show ((⌈cc i + (Mc P (p P k) : ℝ) / 4 - (nq P o k : ℝ) / 4⌉ : ℤ) : ℝ) = _
    congr 2; push_cast; ring
  have Lf : ∀ (i : ℕ) (k : ℤ), ((front P o δ small δ0 δ4 per i).kL k : ℝ)
      = -(⌈cc i + ((Mc P (p P k) + nq P o k : ℤ) : ℝ) / 4⌉ : ℝ) := fun i k => by
    show ((-⌈cc i + (Mc P (p P k) : ℝ) / 4 + (nq P o k : ℝ) / 4⌉ : ℤ) : ℝ) = _
    rw [Int.cast_neg]; congr 3; push_cast; ring
  simp only [R, Lf, neg_sub_neg]
  rw [Finset.sum_add_distrib, quarter_sum,
    Finset.sum_congr rfl fun i _ => abs_sub_comm (⌈cc i + ((Mc P (p P j) + nq P o j : ℤ) : ℝ) / 4⌉ : ℝ) _,
    quarter_sum]
  rw [← hM0, ← hM1, ← hn0, ← hn1]
  have e1 : ((M1 - n1 : ℤ) : ℝ) - ((M0 - n0 : ℤ) : ℝ) = ((M1:ℝ) - M0) - 2 * (((n1:ℝ) - n0)/2) := by
    push_cast; ring
  have e2 : ((M1 + n1 : ℤ) : ℝ) - ((M0 + n0 : ℤ) : ℝ) = ((M1:ℝ) - M0) + 2 * (((n1:ℝ) - n0)/2) := by
    push_cast; ring
  rw [e1, e2, two_abs]
  have t : 2 * |((n1:ℝ) - n0)/2| = |(n1:ℝ) - n0| := by
    rw [abs_div, abs_two]; ring
  rw [t]
  set c := cell P (p P j) with hc
  have nr : ¬P.IsRev c := p_piece P j
  obtain ⟨gp, nx⟩ := gap_piece P j
  rw [← hc] at gp nx
  have mc : (P.M (P.nextPiece c) : ℝ) - P.M c = (M1:ℝ) - M0 := by rw [nx, hM0, hM1]; rfl
  unfold Polygon.jointCost
  rw [if_neg nr, mc]
  obtain ⟨small4, dvd⟩ := nq_step P o small j
  rw [← hn0, ← hn1, ← hc] at dvd
  rw [← hn0, ← hn1] at small4
  have s4 : |(n1:ℝ) - n0| ≤ 4 := by exact_mod_cast small4
  set T : ℝ := if P.gap c = 1 then (turnAbs (P.dirq c) (P.dirq (P.next c)) : ℝ) / 4 else 0 with hT
  have le : |(n1:ℝ) - n0| / 4 ≤ max (|(M1:ℝ) - M0| / 4) T := by
    by_cases g : P.gap c = 1
    · refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [hT, if_pos g]
      have e : p P (j+1) = p P j + 1 := by omega
      have nxt : P.next c = cell P (p P (j+1)) := by rw [e, cell_succ]
      rw [nxt]
      have lt8 : ∀ q, P.dirq (cell P q) < 8 := fun q =>
        qdir_lt _ _ (by
          have : ∀ t : Step, t.opp.val < 4 → t.val < 4 := by decide
          exact this _ (P.hor_fin (cell P q))) (P.hor_fout _)
      have a := lt8 (p P j)
      have b := lt8 (p P (j+1))
      rw [← hc] at a
      have eq : (turnAbs (P.dirq c) (P.dirq (cell P (p P (j+1)))) : ℤ) = |n1 - n0| := by
        have h := abs_le.1 small4
        unfold turnAbs turnMod
        rcases abs_cases (n1 - n0) with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [x] <;> split <;> omega
      have eq' : (turnAbs (P.dirq c) (P.dirq (cell P (p P (j+1)))) : ℝ) = |(n1:ℝ) - n0| := by
        exact_mod_cast eq
      rw [eq']
    · refine le_trans ?_ (le_max_left _ _)
      have long : p P j + 2 ≤ p P (j+1) := by
        have := p_succ_lt P j
        omega
      have l := long_joint P j long
      have l' : (4:ℝ) ≤ |(M1:ℝ) - M0| := by exact_mod_cast l
      linarith
  have m : max |(M1:ℝ) - M0| |(n1:ℝ) - n0| ≤ 4 * max (|(M1:ℝ) - M0| / 4) T := by
    refine max_le ?_ ?_
    · have := le_max_left (|(M1:ℝ) - M0| / 4) T; linarith
    · linarith
  linarith

end

/-! ### The joint term does not depend on the offsets -/

/-- across a face, between neighbouring cells, the rounded directions do not differ by a half turn -/
theorem dirq_adj (j : ℤ) (h : p P (j+1) = p P j + 1) :
    ¬(8:ℤ) ∣ (P.dirq (cell P (p P (j+1))) : ℤ) - P.dirq (cell P (p P j)) - 4 := by
  have key : ∀ a s t : Step, a.val < 4 → s.val < 4 → t.val < 4 → s ≠ a.opp → t ≠ s.opp →
      ¬(8:ℤ) ∣ (qdir s t : ℤ) - qdir a s - 4 := by decide
  have o : ∀ t : Step, t.opp.val < 4 → t.val < 4 := by decide
  have hw : ∀ q, (P.w (cell P q).1).val < 4 := fun q => o _ (P.hor_fin (cell P q))
  have w1 : P.w (cell P (p P (j+1))).1 = cout P (p P j) := by rw [h, cell_succ]; rfl
  have ne : ∀ q, ¬IsR P q → cout P q ≠ (P.w (cell P q).1).opp := fun q n e => n e.symm
  have d1 : P.dirq (cell P (p P (j+1))) = qdir (cout P (p P j)) (cout P (p P (j+1))) := by
    rw [← w1]; rfl
  have d0 : P.dirq (cell P (p P j)) = qdir (P.w (cell P (p P j)).1) (cout P (p P j)) := rfl
  rw [d1, d0]
  refine key _ _ _ (hw _) (cout_hor P _) (cout_hor P _) (ne _ (p_piece P j)) ?_
  have := ne _ (p_piece P (j+1))
  rwa [w1] at this

/-- The jumps of the two lifts at a joint, in the phase `i`, are the same for all small offsets. The offsets only
matter at a U-turn, where the turn is `+1` or `-1` (half-turns); there the levels of the two pieces differ by at
least 2, and the two jumps have opposite signs. -/
theorem joint_term (o o' : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100) (small' : ∀ j, |o' j| ≤ 1/100)
    (δ δ' : ℝ) (δ0 : 0 < δ) (δ0' : 0 < δ') (δ4 : δ ≤ 1/4) (δ4' : δ' ≤ 1/4)
    (per : Function.Periodic o (N P)) (per' : Function.Periodic o' (N P)) (i : ℕ) (j : ℤ) :
    |((front P o δ small δ0 δ4 per i).kR (j+1) : ℝ) - (front P o δ small δ0 δ4 per i).kR j|
      + |((front P o δ small δ0 δ4 per i).kL (j+1) : ℝ) - (front P o δ small δ0 δ4 per i).kL j|
    = |((front P o' δ' small' δ0' δ4' per' i).kR (j+1) : ℝ) - (front P o' δ' small' δ0' δ4' per' i).kR j|
      + |((front P o' δ' small' δ0' δ4' per' i).kL (j+1) : ℝ) - (front P o' δ' small' δ0' δ4' per' i).kL j| := by
  set x : ℤ → ℝ := fun k => cc i + (Mc P (p P k) : ℝ) / 4 with hx
  -- the integers of the front, as integers
  have key : ∀ n0 n1 m0 m1 : ℤ, (8:ℤ) ∣ n0 - m0 → (n1 - n0 = m1 - m0 ∨
        (n1 - n0 = 4 ∧ m1 - m0 = -4 ∨ n1 - n0 = -4 ∧ m1 - m0 = 4) ∧ 4 ≤ |Mc P (p P (j+1)) - Mc P (p P j)|) →
      |⌈x (j+1) - (n1:ℝ)/4⌉ - ⌈x j - (n0:ℝ)/4⌉| + |-⌈x (j+1) + (n1:ℝ)/4⌉ - -⌈x j + (n0:ℝ)/4⌉|
        = |⌈x (j+1) - (m1:ℝ)/4⌉ - ⌈x j - (m0:ℝ)/4⌉| + |-⌈x (j+1) + (m1:ℝ)/4⌉ - -⌈x j + (m0:ℝ)/4⌉| := by
    intro n0 n1 m0 m1 h0 h1
    obtain ⟨t, ht⟩ := h0
    have shift : ∀ (z : ℝ) (k l d : ℤ), l = k + 4 * d → ⌈z + (l:ℝ)/4⌉ = ⌈z + (k:ℝ)/4⌉ + d := by
      intro z k l d e
      rw [← Int.ceil_add_intCast]; congr 1; rw [e]; push_cast; ring
    have shift' : ∀ (z : ℝ) (k l d : ℤ), l = k + 4 * d → ⌈z - (l:ℝ)/4⌉ = ⌈z - (k:ℝ)/4⌉ - d := by
      intro z k l d e
      rw [← Int.ceil_sub_intCast]; congr 1; rw [e]; push_cast; ring
    have a0 := shift' (x j) m0 n0 (2*t) (by omega)
    have b0 := shift (x j) m0 n0 (2*t) (by omega)
    rcases h1 with h1 | ⟨h1, far⟩
    · have a1 := shift' (x (j+1)) m1 n1 (2*t) (by omega)
      have b1 := shift (x (j+1)) m1 n1 (2*t) (by omega)
      rw [a0, b0, a1, b1]; congr 2 <;> ring
    · -- a U-turn
      have mono : ∀ (a b : ℝ) (d : ℤ), a + d ≤ b → ⌈a⌉ + d ≤ ⌈b⌉ := fun a b d h => by
        rw [← Int.ceil_add_intCast]; exact Int.ceil_le_ceil h
      have D : ∀ k : ℤ, (k:ℝ) = (Mc P (p P (j+1)) : ℝ) - Mc P (p P j) → x (j+1) = x j + (k:ℝ)/4 := by
        intro k e; simp only [hx]; rw [e]; ring
      have xx := D (Mc P (p P (j+1)) - Mc P (p P j)) (by push_cast; ring)
      set d := Mc P (p P (j+1)) - Mc P (p P j) with hd
      have cs : 4 ≤ d ∨ d ≤ -4 := by
        rcases le_total 0 d with s | s
        · rw [abs_of_nonneg s] at far; exact Or.inl far
        · rw [abs_of_nonpos s] at far; exact Or.inr (by omega)
      rcases h1 with ⟨u, v⟩ | ⟨u, v⟩
      · have a1 := shift' (x (j+1)) m1 n1 (2*t+2) (by omega)
        have b1 := shift (x (j+1)) m1 n1 (2*t+2) (by omega)
        rw [a0, b0, a1, b1]
        set r := ⌈x (j+1) - (m1:ℝ)/4⌉ with hr
        set l := ⌈x (j+1) + (m1:ℝ)/4⌉ with hl
        set r0 := ⌈x j - (m0:ℝ)/4⌉ with hr0
        set l0 := ⌈x j + (m0:ℝ)/4⌉ with hl0
        have vr : (m1:ℝ) = m0 - 4 := by exact_mod_cast (show m1 = m0 - 4 by omega)
        rcases cs with c | c
        · have c' : (4:ℝ) ≤ d := by exact_mod_cast c
          have p1 : r0 + 2 ≤ r := mono _ _ 2 (by rw [xx, vr]; push_cast; linarith)
          have p2 : l0 + 0 ≤ l := mono _ _ 0 (by rw [xx, vr]; push_cast; linarith)
          rw [abs_of_nonneg (by omega : 0 ≤ r - (2*t+2) - (r0 - 2*t)),
            abs_of_nonpos (by omega : -(l + (2*t+2)) - -(l0 + 2*t) ≤ 0),
            abs_of_nonneg (by omega : 0 ≤ r - r0), abs_of_nonpos (by omega : -l - -l0 ≤ 0)]
          ring
        · have c' : (d:ℝ) ≤ -4 := by exact_mod_cast c
          have p1 : r + 0 ≤ r0 := mono _ _ 0 (by rw [xx, vr]; push_cast; linarith)
          have p2 : l + 2 ≤ l0 := mono _ _ 2 (by rw [xx, vr]; push_cast; linarith)
          rw [abs_of_nonpos (by omega : r - (2*t+2) - (r0 - 2*t) ≤ 0),
            abs_of_nonneg (by omega : 0 ≤ -(l + (2*t+2)) - -(l0 + 2*t)),
            abs_of_nonpos (by omega : r - r0 ≤ 0), abs_of_nonneg (by omega : 0 ≤ -l - -l0)]
          ring
      · have a1 := shift' (x (j+1)) m1 n1 (2*t-2) (by omega)
        have b1 := shift (x (j+1)) m1 n1 (2*t-2) (by omega)
        rw [a0, b0, a1, b1]
        set r := ⌈x (j+1) - (m1:ℝ)/4⌉ with hr
        set l := ⌈x (j+1) + (m1:ℝ)/4⌉ with hl
        set r0 := ⌈x j - (m0:ℝ)/4⌉ with hr0
        set l0 := ⌈x j + (m0:ℝ)/4⌉ with hl0
        have vr : (m1:ℝ) = m0 + 4 := by exact_mod_cast (show m1 = m0 + 4 by omega)
        rcases cs with c | c
        · have c' : (4:ℝ) ≤ d := by exact_mod_cast c
          have p1 : r0 + 0 ≤ r := mono _ _ 0 (by rw [xx, vr]; push_cast; linarith)
          have p2 : l0 + 2 ≤ l := mono _ _ 2 (by rw [xx, vr]; push_cast; linarith)
          rw [abs_of_nonneg (by omega : 0 ≤ r - (2*t-2) - (r0 - 2*t)),
            abs_of_nonpos (by omega : -(l + (2*t-2)) - -(l0 + 2*t) ≤ 0),
            abs_of_nonneg (by omega : 0 ≤ r - r0), abs_of_nonpos (by omega : -l - -l0 ≤ 0)]
          ring
        · have c' : (d:ℝ) ≤ -4 := by exact_mod_cast c
          have p1 : r + 2 ≤ r0 := mono _ _ 2 (by rw [xx, vr]; push_cast; linarith)
          have p2 : l + 0 ≤ l0 := mono _ _ 0 (by rw [xx, vr]; push_cast; linarith)
          rw [abs_of_nonpos (by omega : r - (2*t-2) - (r0 - 2*t) ≤ 0),
            abs_of_nonneg (by omega : 0 ≤ -(l + (2*t-2)) - -(l0 + 2*t)),
            abs_of_nonpos (by omega : r - r0 ≤ 0), abs_of_nonneg (by omega : 0 ≤ -l - -l0)]
          ring
  have val : ∀ (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100) (k : ℤ),
      (8:ℤ) ∣ nq P o k - P.dirq (cell P (p P k)) := by
    intro o small k
    obtain ⟨m, h⟩ := am_near P o small k
    refine ⟨m, ?_⟩
    have e : nq P o k = P.dirq (cell P (p P k)) + 8 * m := by
      unfold nq
      rw [round_eq, Int.floor_eq_iff]
      have := abs_lt.1 h
      push_cast; constructor <;> linarith [this.1, this.2]
    omega
  have h0 : (8:ℤ) ∣ nq P o j - nq P o' j := by
    have a := val o small j
    have b := val o' small' j
    omega
  obtain ⟨s4, sd⟩ := nq_step P o small j
  obtain ⟨s4', sd'⟩ := nq_step P o' small' j
  have h1 : nq P o (j+1) - nq P o j = nq P o' (j+1) - nq P o' j ∨
      (nq P o (j+1) - nq P o j = 4 ∧ nq P o' (j+1) - nq P o' j = -4 ∨
        nq P o (j+1) - nq P o j = -4 ∧ nq P o' (j+1) - nq P o' j = 4) ∧
        4 ≤ |Mc P (p P (j+1)) - Mc P (p P j)| := by
    have a := abs_le.1 s4
    have b := abs_le.1 s4'
    by_cases e : nq P o (j+1) - nq P o j = nq P o' (j+1) - nq P o' j
    · exact Or.inl e
    refine Or.inr ⟨by omega, long_joint P j ?_⟩
    have lt := p_succ_lt P j
    by_contra g
    exact dirq_adj P j (by omega) (by omega)
  have := key _ _ _ _ h0 h1
  simp only [hx] at this
  change |((⌈cc i + (Mc P (p P (j+1)) : ℝ)/4 - (nq P o (j+1) : ℝ)/4⌉ : ℤ) : ℝ)
        - ((⌈cc i + (Mc P (p P j) : ℝ)/4 - (nq P o j : ℝ)/4⌉ : ℤ) : ℝ)|
      + |((-⌈cc i + (Mc P (p P (j+1)) : ℝ)/4 + (nq P o (j+1) : ℝ)/4⌉ : ℤ) : ℝ)
        - ((-⌈cc i + (Mc P (p P j) : ℝ)/4 + (nq P o j : ℝ)/4⌉ : ℤ) : ℝ)|
    = |((⌈cc i + (Mc P (p P (j+1)) : ℝ)/4 - (nq P o' (j+1) : ℝ)/4⌉ : ℤ) : ℝ)
        - ((⌈cc i + (Mc P (p P j) : ℝ)/4 - (nq P o' j : ℝ)/4⌉ : ℤ) : ℝ)|
      + |((-⌈cc i + (Mc P (p P (j+1)) : ℝ)/4 + (nq P o' (j+1) : ℝ)/4⌉ : ℤ) : ℝ)
        - ((-⌈cc i + (Mc P (p P j) : ℝ)/4 + (nq P o' j : ℝ)/4⌉ : ℤ) : ℝ)|
  exact_mod_cast this

/-! ### The two remaining statements -/

/-- **What the double points must satisfy**, for the four constants `cc i` separately. For each `i` there are offsets
of the joints and a size of the turns at the ends, and two sets of double points to be repaired, one for each
structure, so that every other double point has the right order. All four phases together have at most four times as
many repaired points as the chains cost. The offsets may depend on `i`, as in file 10, Section 4; with one choice of
offsets for all `i` the statement is false (`tests/common_offset.py`). -/
def Doubles : Prop :=
  ∃ (o : ℕ → ℤ → ℝ) (δ : ℕ → ℝ) (small : ∀ i j, |o i j| ≤ 1/100) (δ0 : ∀ i, 0 < δ i) (δ4 : ∀ i, δ i ≤ 1/100)
    (per : ∀ i, Function.Periodic (o i) (N P)) (WR WL : ℕ → Finset (ℤ × ℝ)),
    (∀ i < 4,
      let F := front P (o i) (δ i) (small i) (δ0 i) ((δ4 i).trans (by norm_num)) (per i) i
      (∀ w ∈ WR i ∪ WL i, 0 < w.2 ∧ w.2 < 1) ∧
      (∀ w ∈ WR i ∪ WL i, ∃ η > (0:ℝ), ∀ x y, |x - (2 * (w.1:ℝ) + w.2)| < η → F.c x = F.c y →
        ¬F.Same x y → x = 2 * (w.1:ℝ) + w.2) ∧
      (∀ x y, F.c x = F.c y → F.Same x y ∨ (F.Ok (WR i) F.hR x y ∧ F.Ok (WL i) F.hL x y))) ∧
    ∑ i ∈ Finset.range 4, (((WR i).card : ℝ) + (WL i).card) ≤ 4 * ∑ x ∈ P.fulls, (P.toChain x).cost

/-- **The curve has the knot type of the polygon** (file 10, Lemma 1), for every choice of small offsets and turns. -/
def Shape : Prop :=
  ∀ (n : ℕ) [NeZero n] (P : Polygon n) (e1 e2 v : E3), Frame e1 e2 v → ∀ C : Closed n,
    (∀ i : ZMod n, toE (vertex C.w i) = pt e1 e2 v ⟨(P.xy i).1, (P.xy i).2⟩ (P.z i)) →
    ∀ (o : ℤ → ℝ) (δ : ℝ) (small : ∀ j, |o j| ≤ 1/100) (δ0 : 0 < δ) (δ4 : δ ≤ 1/100)
      (per : Function.Periodic o (N P)),
      IsotopyExtensionThm →
      HasType C.link (fun _ : Fin 1 => ((2 * N P : ℕ) : ℝ))
        fun _ => (front P o δ small δ0 (δ4.trans (by norm_num)) per 0).curve e1 e2 v

/-- the bound along one axis, from the two statements -/
theorem bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) {e1 e2 v : E3} (Fr : Frame e1 e2 v)
    (C : Closed n) (hv : ∀ i : ZMod n, toE (vertex C.w i) = pt e1 e2 v ⟨(P.xy i).1, (P.xy i).2⟩ (P.z i))
    (shape : Shape) (doubles : Doubles P) :
    (C.link.arcIndex : ℝ) ≤ ∑ c, P.jointCost c + ∑ x ∈ P.fulls, (P.toChain x).cost := by
  obtain ⟨o, δ, small, δ0, δ4, per, WR, WL, h, count⟩ := doubles
  have d4 : ∀ i, δ i ≤ 1/4 := fun i => (δ4 i).trans (by norm_num)
  set F := fun i => front P (o i) (δ i) (small i) (δ0 i) (d4 i) (per i) i with hF
  have one : ∀ i ∈ Finset.range 4, (C.link.arcIndex : ℝ) ≤ (1/2) * ∑ j ∈ Finset.range (N P),
      (|((F i).kR (j+1) : ℝ) - (F i).kR j| + |((F i).kL (j+1) : ℝ) - (F i).kL j|)
      + (((WR i).card : ℝ) + (WL i).card) := by
    intro i hi
    obtain ⟨inner, iso, sep⟩ := h i (Finset.mem_range.1 hi)
    have type := shape n P e1 e2 v Fr C hv (o i) (δ i) (small i) (δ0 i) (δ4 i) (per i) IE
    have := (F i).front_bound_lift IE DP Fr C.link type (WR i) (WL i) inner iso sep
    linarith
  have s := Finset.sum_le_sum one
  rw [Finset.sum_const, Finset.card_range, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at s
  have each : ∑ j ∈ Finset.range (N P), ∑ i ∈ Finset.range 4,
      (|((F i).kR (j+1) : ℝ) - (F i).kR j| + |((F i).kL (j+1) : ℝ) - (F i).kL j|)
      ≤ 8 * ∑ c, P.jointCost c := by
    rw [← sum_pieces P P.jointCost fun c r => by unfold Polygon.jointCost; rw [if_pos r], Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    -- in each phase the joint term is the one of the offsets of the phase `0`
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (jumps P (o 0) (small 0) (δ 0) (δ0 0) (d4 0) (per 0) j)
    exact joint_term P (o i) (o 0) (small i) (small 0) (δ i) (δ 0) (δ0 i) (δ0 0) (d4 i) (d4 0) (per i) (per 0) i j
  rw [nsmul_eq_mul] at s
  push_cast at s
  linarith

/-- `OpenCurve` from the two statements about the curve. -/
theorem open_curve_of (shape : Shape)
    (doubles : ∀ (n : ℕ) [NeZero n] (P : Polygon n), Doubles P) : OpenCurve := by
  intro IE DP n _ P _ A
  obtain ⟨e1, e2, v, Fr, hv⟩ := Sharp.view_frame P A
  exact bound (P.rot A) IE DP Fr P.closed hv shape (doubles n (P.rot A))

end Cut
end Lattice
