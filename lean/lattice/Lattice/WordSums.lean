/- The three finite computations, stated for closed words of any length.

A closed (cyclic) word of length `n` is a function `w : ZMod n → Step`. Its windows are read cyclically.
No closing condition on the steps is needed: the potential argument uses only that the word is cyclic. -/
import Lattice.CornersAll
import Lattice.CellsAll
import Lattice.WordsAll
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace Lattice

variable {n : ℕ} [NeZero n] (w : ZMod n → Step)

/-- every window of 7 steps satisfies the conditions of `check_corners.py` -/
def LocallyAllowed : Prop :=
  ∀ i, Allowed [w i, w (i+1), w (i+2), w (i+3), w (i+4), w (i+5), w (i+6)]

/-- every window of 6 steps satisfies the conditions of `check_words.py` -/
def LocallyEmbedded : Prop :=
  ∀ i, Embedded [w i, w (i+1), w (i+2), w (i+3), w (i+4), w (i+5)]

/-- the number of corners -/
def corners : ℕ := ∑ i, corner (w (i+3)) (w (i+4))

/-- four times the total turning excess -/
def turning4 : ℤ := ∑ i, T4 (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) (w (i+5))

/-- 116 times the payments of `10_CORRIDORS_AND_117_32.md` -/
def pay116 : ℕ := ∑ i, F116 (w i) (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) (w (i+5)) (w (i+6))

/-- 120 times the payments of `11_CELL_PAYMENTS_34_9.md` -/
def pay120 : ℕ := ∑ i, Cells.F120 (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) (w (i+5))

/-- the potential argument: if `f i ≤ g (i+1) - g i` for all `i`, then the sum of `f` is not positive -/
theorem sum_nonpos_of_potential (f g : ZMod n → ℤ) (h : ∀ i, g i + f i ≤ g (i+1)) : ∑ i, f i ≤ 0 := by
  have s : ∑ i, g (i+1) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) g
  have t : ∑ i, (g i + f i) ≤ ∑ i, g (i+1) := Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_add_distrib, s] at t
  omega

omit [NeZero n] in
theorem shift_eq (i : ZMod n) : i+1+1 = i+2 ∧ i+1+2 = i+3 ∧ i+1+3 = i+4 ∧ i+1+4 = i+5 ∧ i+1+5 = i+6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **Lemma 6** of `10_CORRIDORS_AND_117_32.md`: `116 T + 116 F + 20 C ≤ 50 L`, with `T = turning4 / 4`. -/
theorem lemma6 (h : LocallyAllowed w) : 29 * turning4 w + pay116 w + 20 * corners w ≤ 50 * (n : ℤ) := by
  have key := sum_nonpos_of_potential (n := n)
    (fun i => weight (w i) (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) (w (i+5)) (w (i+6)))
    (fun i => (Corners.pot (w i) (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) (w (i+5)) : ℤ)) (fun i => by
      obtain ⟨a, b, c, d, e⟩ := shift_eq i
      simp only [a, b, c, d, e]
      exact Corners.arc_of_check (Corners.check_all _ _) (h i))
  simp only [weight, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, ZMod.card] at key
  simp only [turning4, pay116, corners, Nat.cast_sum]
  simp only [nsmul_eq_mul] at key
  omega

/-- **Lemma 6'** of `11_CELL_PAYMENTS_34_9.md`: `120 T + 120 F + 8 C ≤ 40 L`, with `T = turning4 / 4`. -/
theorem lemma6' (h : LocallyAllowed w) : 30 * turning4 w + pay120 w + 8 * corners w ≤ 40 * (n : ℤ) := by
  have key := sum_nonpos_of_potential (n := n)
    (fun i => Cells.weight (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) (w (i+5)))
    (fun i => (Cells.pot (w i) (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) (w (i+5)) : ℤ)) (fun i => by
      obtain ⟨a, b, c, d, e⟩ := shift_eq i
      simp only [a, b, c, d, e]
      exact Cells.arc_of_check (Cells.check_all _ _) (h i))
  simp only [Cells.weight, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, ZMod.card] at key
  simp only [turning4, pay120, corners, Nat.cast_sum]
  simp only [nsmul_eq_mul] at key
  omega

/-- **Lemma `lem:words`** of `arc_index_bound.tex`: `12 T* + 5 C + 3 h* ≤ 25 L`, where `12 T*` is three times
the sum of the step costs of `check_words.py`. -/
theorem lemma_words (h : LocallyEmbedded w) :
    3 * (∑ i, (Words.stepCost (w i) (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) (w (i+5)) : ℤ))
      + 5 * (∑ i, (Words.corner (w (i+2)) (w (i+3)) : ℤ))
      + 3 * (∑ i, (Words.hook (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) : ℤ)) ≤ 25 * (n : ℤ) := by
  have key := sum_nonpos_of_potential (n := n)
    (fun i => Words.weight (w i) (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) (w (i+5)))
    (fun i => (Words.pot (w i) (w (i+1)) (w (i+2)) (w (i+3)) (w (i+4)) : ℤ)) (fun i => by
      obtain ⟨a, b, c, d, _⟩ := shift_eq i
      simp only [a, b, c, d]
      exact Words.arc_of_check (Words.check_all _) (h i))
  simp only [Words.weight, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, ZMod.card] at key
  simp only [nsmul_eq_mul] at key
  omega

/-- sanity check that the hypotheses can be met: the 2 x 2 square `eennwwss` -/
example : LocallyAllowed (n := 8) (![0,0,2,2,1,1,3,3] : Fin 8 → Step) := by
  have key : ∀ i : Fin 8, let w : Fin 8 → Step := ![0,0,2,2,1,1,3,3]
      let l := [w i, w (i+1), w (i+2), w (i+3), w (i+4), w (i+5), w (i+6)]
      (∀ a : Step, ¬[a, a.opp] <:+: l) ∧ (∀ a b : Step, ¬[a, b, a.opp] <:+: l) ∧ (positions (0,0,0) l).Nodup ∧
      (∀ a b c : Step, a.axis ≠ b.axis → c.axis ≠ a.axis → c.axis ≠ b.axis → ¬[a, b, c, a.opp, b.opp] <:+: l) := by
    decide
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := key i
  exact ⟨⟨h1, h2, h3⟩, h4⟩

end Lattice
