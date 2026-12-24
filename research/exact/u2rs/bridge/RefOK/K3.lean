import RefOK.K3.D0
import RefOK.K3.D1
import RefOK.K3.D2
import RefOK.K3.D3
import RefOK.K3.D4
import RefOK.K3.D5

/-! 5_2: its reference polygon passes the quandle check (`U2rsBridge.RefOK`, unfolded). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
open Lean42 Lean42.Spec Lean42.MathPath L42 L42.Col

theorem cells_3 : ∀ d, d < 6 → ∀ j, j < 6 → cell 3 d (8 * j) = true := by
  intro d hd j hj
  match d, j, hd, hj with
  | 0, 0, _, _ => exact c_3_0_0
  | 0, 1, _, _ => exact c_3_0_1
  | 0, 2, _, _ => exact c_3_0_2
  | 0, 3, _, _ => exact c_3_0_3
  | 0, 4, _, _ => exact c_3_0_4
  | 0, 5, _, _ => exact c_3_0_5
  | 1, 0, _, _ => exact c_3_1_0
  | 1, 1, _, _ => exact c_3_1_1
  | 1, 2, _, _ => exact c_3_1_2
  | 1, 3, _, _ => exact c_3_1_3
  | 1, 4, _, _ => exact c_3_1_4
  | 1, 5, _, _ => exact c_3_1_5
  | 2, 0, _, _ => exact c_3_2_0
  | 2, 1, _, _ => exact c_3_2_1
  | 2, 2, _, _ => exact c_3_2_2
  | 2, 3, _, _ => exact c_3_2_3
  | 2, 4, _, _ => exact c_3_2_4
  | 2, 5, _, _ => exact c_3_2_5
  | 3, 0, _, _ => exact c_3_3_0
  | 3, 1, _, _ => exact c_3_3_1
  | 3, 2, _, _ => exact c_3_3_2
  | 3, 3, _, _ => exact c_3_3_3
  | 3, 4, _, _ => exact c_3_3_4
  | 3, 5, _, _ => exact c_3_3_5
  | 4, 0, _, _ => exact c_3_4_0
  | 4, 1, _, _ => exact c_3_4_1
  | 4, 2, _, _ => exact c_3_4_2
  | 4, 3, _, _ => exact c_3_4_3
  | 4, 4, _, _ => exact c_3_4_4
  | 4, 5, _, _ => exact c_3_4_5
  | 5, 0, _, _ => exact c_3_5_0
  | 5, 1, _, _ => exact c_3_5_1
  | 5, 2, _, _ => exact c_3_5_2
  | 5, 3, _, _ => exact c_3_5_3
  | 5, 4, _, _ => exact c_3_5_4
  | 5, 5, _, _ => exact c_3_5_5

theorem valid_3_0 : LQValid ⟨7, 1, [[6]]⟩ ∧ ∀ v ∈ [49], 7 ^ 1 < v :=
  ⟨⟨by decide, ![![(6 : ZMod 7)]], by decide⟩, by decide⟩

theorem valid_3_1 : LQValid ⟨11, 1, [[3]]⟩ ∧ ∀ v ∈ [121], 11 ^ 1 < v :=
  ⟨⟨by decide, ![![(4 : ZMod 11)]], by decide⟩, by decide⟩

theorem valid_3_2 : LQValid ⟨11, 1, [[4]]⟩ ∧ ∀ v ∈ [121], 11 ^ 1 < v :=
  ⟨⟨by decide, ![![(3 : ZMod 11)]], by decide⟩, by decide⟩

theorem ref_3 : ∀ qa ∈ (knot 3).qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 (word 3) = true ∧
    ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v := by
  intro qa hqa
  have hc := refCheck_of_cells 3 cells_3 qa hqa
  have e : (knot 3).qs = [(⟨7, 1, [[6]]⟩, [49]), (⟨11, 1, [[3]]⟩, [121]), (⟨11, 1, [[4]]⟩, [121])] := rfl
  rw [e] at hqa
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl | rfl
  · exact ⟨valid_3_0.1, hc, valid_3_0.2⟩
  · exact ⟨valid_3_1.1, hc, valid_3_1.2⟩
  · exact ⟨valid_3_2.1, hc, valid_3_2.2⟩

#print axioms ref_3

end RefOK
