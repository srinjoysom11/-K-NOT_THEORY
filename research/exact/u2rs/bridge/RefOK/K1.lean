import RefOK.K1.D0
import RefOK.K1.D1
import RefOK.K1.D2
import RefOK.K1.D3
import RefOK.K1.D4
import RefOK.K1.D5

/-! 4_1: its reference polygon passes the quandle check (`U2rsBridge.RefOK`, unfolded). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
open Lean42 Lean42.Spec Lean42.MathPath L42 L42.Col

theorem cells_1 : ∀ d, d < 6 → ∀ j, j < 6 → cell 1 d (8 * j) = true := by
  intro d hd j hj
  match d, j, hd, hj with
  | 0, 0, _, _ => exact c_1_0_0
  | 0, 1, _, _ => exact c_1_0_1
  | 0, 2, _, _ => exact c_1_0_2
  | 0, 3, _, _ => exact c_1_0_3
  | 0, 4, _, _ => exact c_1_0_4
  | 0, 5, _, _ => exact c_1_0_5
  | 1, 0, _, _ => exact c_1_1_0
  | 1, 1, _, _ => exact c_1_1_1
  | 1, 2, _, _ => exact c_1_1_2
  | 1, 3, _, _ => exact c_1_1_3
  | 1, 4, _, _ => exact c_1_1_4
  | 1, 5, _, _ => exact c_1_1_5
  | 2, 0, _, _ => exact c_1_2_0
  | 2, 1, _, _ => exact c_1_2_1
  | 2, 2, _, _ => exact c_1_2_2
  | 2, 3, _, _ => exact c_1_2_3
  | 2, 4, _, _ => exact c_1_2_4
  | 2, 5, _, _ => exact c_1_2_5
  | 3, 0, _, _ => exact c_1_3_0
  | 3, 1, _, _ => exact c_1_3_1
  | 3, 2, _, _ => exact c_1_3_2
  | 3, 3, _, _ => exact c_1_3_3
  | 3, 4, _, _ => exact c_1_3_4
  | 3, 5, _, _ => exact c_1_3_5
  | 4, 0, _, _ => exact c_1_4_0
  | 4, 1, _, _ => exact c_1_4_1
  | 4, 2, _, _ => exact c_1_4_2
  | 4, 3, _, _ => exact c_1_4_3
  | 4, 4, _, _ => exact c_1_4_4
  | 4, 5, _, _ => exact c_1_4_5
  | 5, 0, _, _ => exact c_1_5_0
  | 5, 1, _, _ => exact c_1_5_1
  | 5, 2, _, _ => exact c_1_5_2
  | 5, 3, _, _ => exact c_1_5_3
  | 5, 4, _, _ => exact c_1_5_4
  | 5, 5, _, _ => exact c_1_5_5

theorem valid_1_0 : LQValid ⟨5, 1, [[4]]⟩ ∧ ∀ v ∈ [25], 5 ^ 1 < v :=
  ⟨⟨by decide, ![![(4 : ZMod 5)]], by decide⟩, by decide⟩

theorem valid_1_1 : LQValid ⟨11, 1, [[5]]⟩ ∧ ∀ v ∈ [121], 11 ^ 1 < v :=
  ⟨⟨by decide, ![![(9 : ZMod 11)]], by decide⟩, by decide⟩

theorem valid_1_2 : LQValid ⟨11, 1, [[9]]⟩ ∧ ∀ v ∈ [121], 11 ^ 1 < v :=
  ⟨⟨by decide, ![![(5 : ZMod 11)]], by decide⟩, by decide⟩

theorem ref_1 : ∀ qa ∈ (knot 1).qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 (word 1) = true ∧
    ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v := by
  intro qa hqa
  have hc := refCheck_of_cells 1 cells_1 qa hqa
  have e : (knot 1).qs = [(⟨5, 1, [[4]]⟩, [25]), (⟨11, 1, [[5]]⟩, [121]), (⟨11, 1, [[9]]⟩, [121])] := rfl
  rw [e] at hqa
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl | rfl
  · exact ⟨valid_1_0.1, hc, valid_1_0.2⟩
  · exact ⟨valid_1_1.1, hc, valid_1_1.2⟩
  · exact ⟨valid_1_2.1, hc, valid_1_2.2⟩

#print axioms ref_1

end RefOK
