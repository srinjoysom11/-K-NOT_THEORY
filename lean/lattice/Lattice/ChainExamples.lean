/- Sanity tests: the model is not empty, and there are chains with a positive cost. -/
import Lattice.ChainThm

namespace Lattice

/-- `s = eee` straight, `t = ses` bent: the smallest tight chain, payments 30 = 1/4 -/
def chain2 : Chain where
  xs := 2
  xt := 0
  ps := 0
  pt := 3
  ks := 0
  kt := 1
  cells := [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 3⟩]
  ys := 2
  yt := 0

/-- `s = nedesseuen`, `t = eeedssueee`: 7 cells, with a step down and a step up -/
def chain7 : Chain where
  xs := 2
  xt := 0
  ps := 2
  pt := 0
  ks := 0
  kt := 1
  cells := [⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, -1, 3, 3⟩, ⟨0, 0, 3, 3⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩]
  ys := 2
  yt := 0

theorem chain2_valid : chain2.Valid where
  long := by decide
  diverge := by decide
  horS := by simp [chain2]
  horT := by simp [chain2]
  shape := by simp [chain2, Shape]
  columns := by simp [chain2, Columns]
  backS := by unfold NoBacktrack; decide
  backT := by unfold NoBacktrack; decide
  uturnS := by unfold NoUTurn; decide
  uturnT := by unfold NoUTurn; decide

theorem chain7_valid : chain7.Valid where
  long := by decide
  diverge := by decide
  horS := by simp [chain7]
  horT := by simp [chain7]
  shape := by simp [chain7, Shape]
  columns := by simp [chain7, Columns]
  backS := by unfold NoBacktrack; decide
  backT := by unfold NoBacktrack; decide
  uturnS := by unfold NoUTurn; decide
  uturnT := by unfold NoUTurn; decide

theorem chain2_wrong : WrongAll (sgnR true) (1/8) chain2.ks chain2.kt chain2.ps chain2.pt chain2.cells := by
  refine (wrongAll_iff 1 (1/8) 1 (by norm_num) (by norm_num) _ _ _ _ _).2 ?_
  simp only [chain2, WrongAllInt, WrongInt]; decide +kernel

theorem chain7_wrong : WrongAll (sgnR true) (3/8) chain7.ks chain7.kt chain7.ps chain7.pt chain7.cells := by
  refine (wrongAll_iff 1 (3/8) 2 (by norm_num) (by norm_num) _ _ _ _ _).2 ?_
  simp only [chain7, WrongAllInt, WrongInt]; decide +kernel

theorem chain2_payments : chain2.payments = 30 := by decide +kernel

end Lattice
