/-
  Lean42.Local -- the local layer of the fan (ideation/FAN_PLAN.md): from simple facts about one fan triangle
  (where the end points of each edge are drawn, which sides it may cross) to the strand hypotheses `hstr` of the case
  lemmas.  The tool is the classification of a segment against a triangle (SideCount.lean).
-/
import Lean42.SideCount

set_option autoImplicit false

namespace Lean42

section strands
variable {α β : ℚ} {a b c tA tB tC : Pt}

theorem isSome_false_none {x : Option Xing} (h : x.isSome = false) : x = none := by
  cases x <;> simp_all

/-- **A strand with both ends drawn outside the triangle** that does not cross the side `L = (a, c)` is passive or
    misses the triangle (classification: it crosses no side or exactly two). -/
theorem strand_out (hO : Odet α β a b c ≠ 0) (e : Edge)
    (hu : ∃ k : Fin 3, cd α β a b c k e.1 < 0) (hv : ∃ k : Fin 3, cd α β a b c k e.2 < 0)
    (hc : NoCorner α β a b c e.1 e.2) (hL : (xing α β e (a, c)).isSome = false)
    (hnB : nonAdj e (a, b) = true) (hnR : nonAdj e (c, b) = true) (hfr : Free α β tA tB tC e.1 e.2) :
    ev1 α β e (a, c) = none ∧
      ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e) := by
  obtain ⟨u, v⟩ := e
  refine ⟨ev1_none_of_xing α β _ _ (isSome_false_none hL), ?_⟩
  rcases two_sides hO u v hu hv hc with h0 | ⟨i, j, hij, hi, hj, -⟩
  · left
    have hB : xing α β (u, v) (a, b) = none := by
      have := h0 2; simp only [sideE] at this; exact Option.not_isSome_iff_eq_none.1 this
    have hR : xing α β (u, v) (c, b) = none := by
      have := h0 0; simp only [sideE] at this; exact Option.not_isSome_iff_eq_none.1 this
    exact ⟨ev1_none_of_xing α β _ _ hB, ev1_none_of_xing α β _ _ hR⟩
  · right
    have hL' : ∀ k : Fin 3, (xing α β (u, v) (sideE a b c k)).isSome = true → k ≠ 1 := by
      rintro k hk rfl; simp only [sideE] at hk; rw [hk] at hL; exact absurd hL (by simp)
    have hi1 := hL' i hi
    have hj1 := hL' j hj
    have hB : (xing α β (u, v) (a, b)).isSome = true := by
      fin_cases i <;> fin_cases j <;> simp_all [sideE]
    have hR : (xing α β (u, v) (c, b)).isSome = true := by
      fin_cases i <;> fin_cases j <;> simp_all [sideE]
    exact ⟨hnB, hnR, hB, hR, hfr⟩

end strands

end Lean42
