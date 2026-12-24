import RefOK.K16.D0
import RefOK.K16.D1
import RefOK.K16.D2
import RefOK.K16.D3
import RefOK.K16.D4
import RefOK.K16.D5

/-! 7_5: its reference polygon passes the quandle check (`U2rsBridge.RefOK`, unfolded). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
open Lean42 Lean42.Spec Lean42.MathPath L42 L42.Col

theorem cells_16 : ∀ d, d < 6 → ∀ j, j < 6 → cell 16 d (8 * j) = true := by
  intro d hd j hj
  match d, j, hd, hj with
  | 0, 0, _, _ => exact c_16_0_0
  | 0, 1, _, _ => exact c_16_0_1
  | 0, 2, _, _ => exact c_16_0_2
  | 0, 3, _, _ => exact c_16_0_3
  | 0, 4, _, _ => exact c_16_0_4
  | 0, 5, _, _ => exact c_16_0_5
  | 1, 0, _, _ => exact c_16_1_0
  | 1, 1, _, _ => exact c_16_1_1
  | 1, 2, _, _ => exact c_16_1_2
  | 1, 3, _, _ => exact c_16_1_3
  | 1, 4, _, _ => exact c_16_1_4
  | 1, 5, _, _ => exact c_16_1_5
  | 2, 0, _, _ => exact c_16_2_0
  | 2, 1, _, _ => exact c_16_2_1
  | 2, 2, _, _ => exact c_16_2_2
  | 2, 3, _, _ => exact c_16_2_3
  | 2, 4, _, _ => exact c_16_2_4
  | 2, 5, _, _ => exact c_16_2_5
  | 3, 0, _, _ => exact c_16_3_0
  | 3, 1, _, _ => exact c_16_3_1
  | 3, 2, _, _ => exact c_16_3_2
  | 3, 3, _, _ => exact c_16_3_3
  | 3, 4, _, _ => exact c_16_3_4
  | 3, 5, _, _ => exact c_16_3_5
  | 4, 0, _, _ => exact c_16_4_0
  | 4, 1, _, _ => exact c_16_4_1
  | 4, 2, _, _ => exact c_16_4_2
  | 4, 3, _, _ => exact c_16_4_3
  | 4, 4, _, _ => exact c_16_4_4
  | 4, 5, _, _ => exact c_16_4_5
  | 5, 0, _, _ => exact c_16_5_0
  | 5, 1, _, _ => exact c_16_5_1
  | 5, 2, _, _ => exact c_16_5_2
  | 5, 3, _, _ => exact c_16_5_3
  | 5, 4, _, _ => exact c_16_5_4
  | 5, 5, _, _ => exact c_16_5_5

theorem valid_16_0 : LQValid ⟨17, 1, [[16]]⟩ ∧ ∀ v ∈ [289], 17 ^ 1 < v :=
  ⟨⟨by decide, ![![(16 : ZMod 17)]], by decide⟩, by decide⟩

theorem valid_16_1 : LQValid ⟨23, 1, [[4]]⟩ ∧ ∀ v ∈ [529], 23 ^ 1 < v :=
  ⟨⟨by decide, ![![(6 : ZMod 23)]], by decide⟩, by decide⟩

theorem ref_16 : ∀ qa ∈ (knot 16).qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 (word 16) = true ∧
    ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v := by
  intro qa hqa
  have hc := refCheck_of_cells 16 cells_16 qa hqa
  have e : (knot 16).qs = [(⟨17, 1, [[16]]⟩, [289]), (⟨23, 1, [[4]]⟩, [529])] := rfl
  rw [e] at hqa
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl
  · exact ⟨valid_16_0.1, hc, valid_16_0.2⟩
  · exact ⟨valid_16_1.1, hc, valid_16_1.2⟩

#print axioms ref_16

end RefOK
