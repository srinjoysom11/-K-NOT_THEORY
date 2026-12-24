import RefOK.K12.D0
import RefOK.K12.D1
import RefOK.K12.D2
import RefOK.K12.D3
import RefOK.K12.D4
import RefOK.K12.D5

/-! 7_4: its reference polygon passes the quandle check (`U2rsBridge.RefOK`, unfolded). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
open Lean42 Lean42.Spec Lean42.MathPath L42 L42.Col

theorem cells_12 : ∀ d, d < 6 → ∀ j, j < 6 → cell 12 d (8 * j) = true := by
  intro d hd j hj
  match d, j, hd, hj with
  | 0, 0, _, _ => exact c_12_0_0
  | 0, 1, _, _ => exact c_12_0_1
  | 0, 2, _, _ => exact c_12_0_2
  | 0, 3, _, _ => exact c_12_0_3
  | 0, 4, _, _ => exact c_12_0_4
  | 0, 5, _, _ => exact c_12_0_5
  | 1, 0, _, _ => exact c_12_1_0
  | 1, 1, _, _ => exact c_12_1_1
  | 1, 2, _, _ => exact c_12_1_2
  | 1, 3, _, _ => exact c_12_1_3
  | 1, 4, _, _ => exact c_12_1_4
  | 1, 5, _, _ => exact c_12_1_5
  | 2, 0, _, _ => exact c_12_2_0
  | 2, 1, _, _ => exact c_12_2_1
  | 2, 2, _, _ => exact c_12_2_2
  | 2, 3, _, _ => exact c_12_2_3
  | 2, 4, _, _ => exact c_12_2_4
  | 2, 5, _, _ => exact c_12_2_5
  | 3, 0, _, _ => exact c_12_3_0
  | 3, 1, _, _ => exact c_12_3_1
  | 3, 2, _, _ => exact c_12_3_2
  | 3, 3, _, _ => exact c_12_3_3
  | 3, 4, _, _ => exact c_12_3_4
  | 3, 5, _, _ => exact c_12_3_5
  | 4, 0, _, _ => exact c_12_4_0
  | 4, 1, _, _ => exact c_12_4_1
  | 4, 2, _, _ => exact c_12_4_2
  | 4, 3, _, _ => exact c_12_4_3
  | 4, 4, _, _ => exact c_12_4_4
  | 4, 5, _, _ => exact c_12_4_5
  | 5, 0, _, _ => exact c_12_5_0
  | 5, 1, _, _ => exact c_12_5_1
  | 5, 2, _, _ => exact c_12_5_2
  | 5, 3, _, _ => exact c_12_5_3
  | 5, 4, _, _ => exact c_12_5_4
  | 5, 5, _, _ => exact c_12_5_5

theorem valid_12_0 : LQValid ⟨17, 1, [[8]]⟩ ∧ ∀ v ∈ [289], 17 ^ 1 < v :=
  ⟨⟨by decide, ![![(15 : ZMod 17)]], by decide⟩, by decide⟩

theorem valid_12_1 : LQValid ⟨17, 1, [[15]]⟩ ∧ ∀ v ∈ [289], 17 ^ 1 < v :=
  ⟨⟨by decide, ![![(8 : ZMod 17)]], by decide⟩, by decide⟩

theorem valid_12_2 : LQValid ⟨23, 1, [[5]]⟩ ∧ ∀ v ∈ [529], 23 ^ 1 < v :=
  ⟨⟨by decide, ![![(14 : ZMod 23)]], by decide⟩, by decide⟩

theorem ref_12 : ∀ qa ∈ (knot 12).qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 (word 12) = true ∧
    ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v := by
  intro qa hqa
  have hc := refCheck_of_cells 12 cells_12 qa hqa
  have e : (knot 12).qs = [(⟨17, 1, [[8]]⟩, [289]), (⟨17, 1, [[15]]⟩, [289]), (⟨23, 1, [[5]]⟩, [529])] := rfl
  rw [e] at hqa
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl | rfl
  · exact ⟨valid_12_0.1, hc, valid_12_0.2⟩
  · exact ⟨valid_12_1.1, hc, valid_12_1.2⟩
  · exact ⟨valid_12_2.1, hc, valid_12_2.2⟩

#print axioms ref_12

end RefOK
