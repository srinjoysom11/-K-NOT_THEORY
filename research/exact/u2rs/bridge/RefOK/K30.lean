import RefOK.K30.D0
import RefOK.K30.D1
import RefOK.K30.D2
import RefOK.K30.D3
import RefOK.K30.D4
import RefOK.K30.D5

/-! 8_10: its reference polygon passes the quandle check (`U2rsBridge.RefOK`, unfolded). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
open Lean42 Lean42.Spec Lean42.MathPath L42 L42.Col

theorem cells_30 : ∀ d, d < 6 → ∀ j, j < 6 → cell 30 d (8 * j) = true := by
  intro d hd j hj
  match d, j, hd, hj with
  | 0, 0, _, _ => exact c_30_0_0
  | 0, 1, _, _ => exact c_30_0_1
  | 0, 2, _, _ => exact c_30_0_2
  | 0, 3, _, _ => exact c_30_0_3
  | 0, 4, _, _ => exact c_30_0_4
  | 0, 5, _, _ => exact c_30_0_5
  | 1, 0, _, _ => exact c_30_1_0
  | 1, 1, _, _ => exact c_30_1_1
  | 1, 2, _, _ => exact c_30_1_2
  | 1, 3, _, _ => exact c_30_1_3
  | 1, 4, _, _ => exact c_30_1_4
  | 1, 5, _, _ => exact c_30_1_5
  | 2, 0, _, _ => exact c_30_2_0
  | 2, 1, _, _ => exact c_30_2_1
  | 2, 2, _, _ => exact c_30_2_2
  | 2, 3, _, _ => exact c_30_2_3
  | 2, 4, _, _ => exact c_30_2_4
  | 2, 5, _, _ => exact c_30_2_5
  | 3, 0, _, _ => exact c_30_3_0
  | 3, 1, _, _ => exact c_30_3_1
  | 3, 2, _, _ => exact c_30_3_2
  | 3, 3, _, _ => exact c_30_3_3
  | 3, 4, _, _ => exact c_30_3_4
  | 3, 5, _, _ => exact c_30_3_5
  | 4, 0, _, _ => exact c_30_4_0
  | 4, 1, _, _ => exact c_30_4_1
  | 4, 2, _, _ => exact c_30_4_2
  | 4, 3, _, _ => exact c_30_4_3
  | 4, 4, _, _ => exact c_30_4_4
  | 4, 5, _, _ => exact c_30_4_5
  | 5, 0, _, _ => exact c_30_5_0
  | 5, 1, _, _ => exact c_30_5_1
  | 5, 2, _, _ => exact c_30_5_2
  | 5, 3, _, _ => exact c_30_5_3
  | 5, 4, _, _ => exact c_30_5_4
  | 5, 5, _, _ => exact c_30_5_5

theorem valid_30_0 : LQValid ⟨3, 1, [[2]]⟩ ∧ ∀ v ∈ [9], 3 ^ 1 < v :=
  ⟨⟨by decide, ![![(2 : ZMod 3)]], by decide⟩, by decide⟩

theorem valid_30_1 : LQValid ⟨7, 3, [[3, 1, 0], [0, 3, 1], [0, 0, 3]]⟩ ∧ ∀ v ∈ [117649], 7 ^ 3 < v :=
  ⟨⟨by decide, ![![(5 : ZMod 7), (3 : ZMod 7), (6 : ZMod 7)], ![(0 : ZMod 7), (5 : ZMod 7), (3 : ZMod 7)], ![(0 : ZMod 7), (0 : ZMod 7), (5 : ZMod 7)]], by decide⟩, by decide⟩

theorem ref_30 : ∀ qa ∈ (knot 30).qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 (word 30) = true ∧
    ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v := by
  intro qa hqa
  have hc := refCheck_of_cells 30 cells_30 qa hqa
  have e : (knot 30).qs = [(⟨3, 1, [[2]]⟩, [9]), (⟨7, 3, [[3, 1, 0], [0, 3, 1], [0, 0, 3]]⟩, [117649])] := rfl
  rw [e] at hqa
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl
  · exact ⟨valid_30_0.1, hc, valid_30_0.2⟩
  · exact ⟨valid_30_1.1, hc, valid_30_1.2⟩

#print axioms ref_30

end RefOK
