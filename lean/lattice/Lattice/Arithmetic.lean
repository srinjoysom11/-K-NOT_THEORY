/- The last step of each of the three bounds. `α` is the arc index, `L` the length, `C` the number of corners,
`T` the turning excess and `F` the payments. The hypotheses are the inequalities of the written proofs;
the geometric ones are NOT proved here. -/
import Lattice.WordSums
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

namespace Lattice

/-- end of the proof of `34 α ≤ 9 L` (`11_CELL_PAYMENTS_34_9.md`, Section 4) -/
theorem arith_34_9 (α L C T F : ℝ) (h3 : 3 * α ≤ L / 2 + T + F) (h6 : 6 * α ≤ L + C)
    (l6 : 120 * T + 120 * F + 8 * C ≤ 40 * L) : 34 * α ≤ 9 * L := by linarith

/-- end of the proof of `117 α ≤ 32 L` (`10_CORRIDORS_AND_117_32.md`, Section 5) -/
theorem arith_117_32 (α L C T F : ℝ) (h3 : 3 * α ≤ L / 2 + T + F) (h6 : 6 * α ≤ L + C)
    (l6 : 116 * T + 116 * F + 20 * C ≤ 50 * L) : 117 * α ≤ 32 * L := by linarith

/-- end of the proof of `thm:better`, `29 α ≤ 9 L`; `Ts` is `T*`, `h` is `h*` -/
theorem arith_29_9 (α L C Ts h : ℝ) (hstar : 72 * α ≤ 12 * Ts + 12 * (L - C) + 3 * h) (h6 : 6 * α ≤ L + C)
    (words : 12 * Ts + 5 * C + 3 * h ≤ 25 * L) : 29 * α ≤ 9 * L := by linarith

variable {n : ℕ} [NeZero n] (w : ZMod n → Step)

/-- `34 α ≤ 9 L` for a closed word, from the two geometric inequalities that are still to be proved:
`h3` (curve, turning and payments: Sections 2 to 4) and `h6` (`thm:main`, `6 α ≤ L + C`). -/
theorem bound_34_9_of (h : LocallyAllowed w) (α : ℝ)
    (h3 : 3 * α ≤ n / 2 + (turning4 w : ℝ) / 4 + (pay120 w : ℝ) / 120) (h6 : 6 * α ≤ n + corners w) :
    34 * α ≤ 9 * n := by
  refine arith_34_9 α n (corners w) ((turning4 w : ℝ) / 4) ((pay120 w : ℝ) / 120) h3 h6 ?_
  have k : (30 * turning4 w + pay120 w + 8 * corners w : ℝ) ≤ 40 * n := by exact_mod_cast lemma6' w h
  linarith

/-- the same for `117 α ≤ 32 L` -/
theorem bound_117_32_of (h : LocallyAllowed w) (α : ℝ)
    (h3 : 3 * α ≤ n / 2 + (turning4 w : ℝ) / 4 + (pay116 w : ℝ) / 116) (h6 : 6 * α ≤ n + corners w) :
    117 * α ≤ 32 * n := by
  refine arith_117_32 α n (corners w) ((turning4 w : ℝ) / 4) ((pay116 w : ℝ) / 116) h3 h6 ?_
  have k : (29 * turning4 w + pay116 w + 20 * corners w : ℝ) ≤ 50 * n := by exact_mod_cast lemma6 w h
  linarith

end Lattice
