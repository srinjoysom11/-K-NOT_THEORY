/-
  Lean42.DiagramSpec -- what a successful `Len52.diagram` says.  Step M2c-ii of TOPHYP_PLAN.md.

  From `diagram D w = some cs` we need: every crossing has positive denominators (`PosDen`), and no two passages
  are at the same position of the walk (`DistinctPos`); then `codeOf cs` is a Gauss code to which `FoxBridge`
  applies.  This file proves the first part; the second needs the crossing point as a rational point.
-/
import Lean42.DiagramLoops

namespace Lean42
open Len52

/-- the data of a crossing returned by `examine` -/
theorem examine_crossing {i j : ℕ} {p1 p2 q1 q2 : P2} {h1 h2 g1 g2 : Int} {c : Crossing}
    (h : examine i j p1 p2 q1 q2 h1 h2 g1 g2 = PairRes.crossing c) :
    ∃ tn un den : ℤ, 0 < den ∧ 0 < tn ∧ tn < den ∧ 0 < un ∧ un < den ∧
      (tn : ℚ) / den = (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1)) ∧
      (un : ℚ) / den = (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1)) ∧
      c.X = p1.a * den + tn * (sub2 p2 p1).a ∧ c.Y = p1.b * den + tn * (sub2 p2 p1).b ∧ c.den = den ∧
      ((c.under = ⟨i, tn, den⟩ ∧ c.over = ⟨j, un, den⟩) ∨ (c.under = ⟨j, un, den⟩ ∧ c.over = ⟨i, tn, den⟩)) := by
  unfold examine at h
  simp only at h
  split_ifs at h with h0 hs hbad1 hbad2 hbad3 hlt <;> simp only [PairRes.crossing.injEq] at h
  all_goals
    subst h
    generalize cross2 (sub2 q1 p1) (sub2 q2 q1) = A at *
    generalize cross2 (sub2 q1 p1) (sub2 p2 p1) = B at *
    generalize hC : cross2 (sub2 p2 p1) (sub2 q2 q1) = C at *
    have hC0 : (C : ℚ) ≠ 0 := by exact_mod_cast h0
    first
      | refine ⟨A * 1, B * 1, C * 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
      | refine ⟨A * -1, B * -1, C * -1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
    all_goals first
      | omega
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩
      | (push_cast; field_simp)

/-- a successful diagram comes from a successful scan -/
theorem scan_of_diagram {D : V3} {w : List Nat} {cs : List Crossing} (h : diagram D w = some cs) :
    scan (edgeData D w) (nonAdjPairs (edgeData D w).length) [] = some cs := by
  rw [diagram_eq] at h
  by_cases h1 : D.x = 0 ∨ D.y = 0 ∨ D.z = 0
  · rw [if_pos h1] at h; simp at h
  · rw [if_neg h1] at h
    by_cases h2 : ∃ a ∈ List.range (edgeData D w).length, adjBad (edgeData D w) a
    · rw [if_pos h2] at h; simp at h
    · rw [if_neg h2] at h; exact h

theorem posDen_of_scan {ed : List (P2 × P2 × Int × Int)} {pairs : List (ℕ × ℕ)} {cs : List Crossing}
    (h : scan ed pairs [] = some cs) : PosDen cs := by
  intro c hc
  obtain ⟨_, h2, _, _, _⟩ := scan_spec ed pairs [] cs h
  rcases h2 c hc with h | ⟨a, _, ha⟩
  · simp at h
  · obtain ⟨tn, un, den, hden, _, _, _, _, _, _, _, _, _, hc'⟩ := examine_crossing (c := c) ha
    rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> exact ⟨hden, hden⟩

theorem posDen_of_diagram {D : V3} {w : List Nat} {cs : List Crossing} (h : diagram D w = some cs) :
    PosDen cs := posDen_of_scan (scan_of_diagram h)

end Lean42
