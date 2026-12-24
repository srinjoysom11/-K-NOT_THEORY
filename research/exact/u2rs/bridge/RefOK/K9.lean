import RefOK.K9.D0
import RefOK.K9.D1
import RefOK.K9.D2
import RefOK.K9.D3
import RefOK.K9.D4
import RefOK.K9.D5

/-! 8_19: its reference polygon passes the quandle check (`U2rsBridge.RefOK`, unfolded). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
open Lean42 Lean42.Spec Lean42.MathPath L42 L42.Col

theorem cells_9 : ∀ d, d < 6 → ∀ j, j < 6 → cell 9 d (8 * j) = true := by
  intro d hd j hj
  match d, j, hd, hj with
  | 0, 0, _, _ => exact c_9_0_0
  | 0, 1, _, _ => exact c_9_0_1
  | 0, 2, _, _ => exact c_9_0_2
  | 0, 3, _, _ => exact c_9_0_3
  | 0, 4, _, _ => exact c_9_0_4
  | 0, 5, _, _ => exact c_9_0_5
  | 1, 0, _, _ => exact c_9_1_0
  | 1, 1, _, _ => exact c_9_1_1
  | 1, 2, _, _ => exact c_9_1_2
  | 1, 3, _, _ => exact c_9_1_3
  | 1, 4, _, _ => exact c_9_1_4
  | 1, 5, _, _ => exact c_9_1_5
  | 2, 0, _, _ => exact c_9_2_0
  | 2, 1, _, _ => exact c_9_2_1
  | 2, 2, _, _ => exact c_9_2_2
  | 2, 3, _, _ => exact c_9_2_3
  | 2, 4, _, _ => exact c_9_2_4
  | 2, 5, _, _ => exact c_9_2_5
  | 3, 0, _, _ => exact c_9_3_0
  | 3, 1, _, _ => exact c_9_3_1
  | 3, 2, _, _ => exact c_9_3_2
  | 3, 3, _, _ => exact c_9_3_3
  | 3, 4, _, _ => exact c_9_3_4
  | 3, 5, _, _ => exact c_9_3_5
  | 4, 0, _, _ => exact c_9_4_0
  | 4, 1, _, _ => exact c_9_4_1
  | 4, 2, _, _ => exact c_9_4_2
  | 4, 3, _, _ => exact c_9_4_3
  | 4, 4, _, _ => exact c_9_4_4
  | 4, 5, _, _ => exact c_9_4_5
  | 5, 0, _, _ => exact c_9_5_0
  | 5, 1, _, _ => exact c_9_5_1
  | 5, 2, _, _ => exact c_9_5_2
  | 5, 3, _, _ => exact c_9_5_3
  | 5, 4, _, _ => exact c_9_5_4
  | 5, 5, _, _ => exact c_9_5_5

theorem valid_9_0 : LQValid ⟨13, 1, [[6]]⟩ ∧ ∀ v ∈ [169], 13 ^ 1 < v :=
  ⟨⟨by decide, ![![(11 : ZMod 13)]], by decide⟩, by decide⟩

theorem valid_9_1 : LQValid ⟨13, 1, [[11]]⟩ ∧ ∀ v ∈ [169], 13 ^ 1 < v :=
  ⟨⟨by decide, ![![(6 : ZMod 13)]], by decide⟩, by decide⟩

theorem ref_9 : ∀ qa ∈ (knot 9).qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 (word 9) = true ∧
    ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v := by
  intro qa hqa
  have hc := refCheck_of_cells 9 cells_9 qa hqa
  have e : (knot 9).qs = [(⟨13, 1, [[6]]⟩, [169]), (⟨13, 1, [[11]]⟩, [169])] := rfl
  rw [e] at hqa
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl
  · exact ⟨valid_9_0.1, hc, valid_9_0.2⟩
  · exact ⟨valid_9_1.1, hc, valid_9_1.2⟩

#print axioms ref_9

end RefOK
