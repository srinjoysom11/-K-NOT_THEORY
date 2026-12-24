import RefOK.K26.D0
import RefOK.K26.D1
import RefOK.K26.D2
import RefOK.K26.D3
import RefOK.K26.D4
import RefOK.K26.D5

/-! 8_5: its reference polygon passes the quandle check (`U2rsBridge.RefOK`, unfolded). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
open Lean42 Lean42.Spec Lean42.MathPath L42 L42.Col

theorem cells_26 : ∀ d, d < 6 → ∀ j, j < 6 → cell 26 d (8 * j) = true := by
  intro d hd j hj
  match d, j, hd, hj with
  | 0, 0, _, _ => exact c_26_0_0
  | 0, 1, _, _ => exact c_26_0_1
  | 0, 2, _, _ => exact c_26_0_2
  | 0, 3, _, _ => exact c_26_0_3
  | 0, 4, _, _ => exact c_26_0_4
  | 0, 5, _, _ => exact c_26_0_5
  | 1, 0, _, _ => exact c_26_1_0
  | 1, 1, _, _ => exact c_26_1_1
  | 1, 2, _, _ => exact c_26_1_2
  | 1, 3, _, _ => exact c_26_1_3
  | 1, 4, _, _ => exact c_26_1_4
  | 1, 5, _, _ => exact c_26_1_5
  | 2, 0, _, _ => exact c_26_2_0
  | 2, 1, _, _ => exact c_26_2_1
  | 2, 2, _, _ => exact c_26_2_2
  | 2, 3, _, _ => exact c_26_2_3
  | 2, 4, _, _ => exact c_26_2_4
  | 2, 5, _, _ => exact c_26_2_5
  | 3, 0, _, _ => exact c_26_3_0
  | 3, 1, _, _ => exact c_26_3_1
  | 3, 2, _, _ => exact c_26_3_2
  | 3, 3, _, _ => exact c_26_3_3
  | 3, 4, _, _ => exact c_26_3_4
  | 3, 5, _, _ => exact c_26_3_5
  | 4, 0, _, _ => exact c_26_4_0
  | 4, 1, _, _ => exact c_26_4_1
  | 4, 2, _, _ => exact c_26_4_2
  | 4, 3, _, _ => exact c_26_4_3
  | 4, 4, _, _ => exact c_26_4_4
  | 4, 5, _, _ => exact c_26_4_5
  | 5, 0, _, _ => exact c_26_5_0
  | 5, 1, _, _ => exact c_26_5_1
  | 5, 2, _, _ => exact c_26_5_2
  | 5, 3, _, _ => exact c_26_5_3
  | 5, 4, _, _ => exact c_26_5_4
  | 5, 5, _, _ => exact c_26_5_5

theorem valid_26_0 : LQValid ⟨7, 1, [[3]]⟩ ∧ ∀ v ∈ [49], 7 ^ 1 < v :=
  ⟨⟨by decide, ![![(5 : ZMod 7)]], by decide⟩, by decide⟩

theorem valid_26_1 : LQValid ⟨7, 1, [[6]]⟩ ∧ ∀ v ∈ [49], 7 ^ 1 < v :=
  ⟨⟨by decide, ![![(6 : ZMod 7)]], by decide⟩, by decide⟩

theorem ref_26 : ∀ qa ∈ (knot 26).qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 (word 26) = true ∧
    ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v := by
  intro qa hqa
  have hc := refCheck_of_cells 26 cells_26 qa hqa
  have e : (knot 26).qs = [(⟨7, 1, [[3]]⟩, [49]), (⟨7, 1, [[6]]⟩, [49])] := rfl
  rw [e] at hqa
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl
  · exact ⟨valid_26_0.1, hc, valid_26_0.2⟩
  · exact ⟨valid_26_1.1, hc, valid_26_1.2⟩

#print axioms ref_26

end RefOK
