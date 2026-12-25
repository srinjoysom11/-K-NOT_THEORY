import Lattice.ChainCheck
import Lattice.Chain3  -- only to build these files one at a time (each needs about 4 GB)

namespace Lattice.Search

theorem check_false_0_1_01 : check false 0 1 0 1 = true := by decide +kernel
theorem check_false_0_1_02 : check false 0 1 0 2 = true := by decide +kernel
theorem check_false_0_1_03 : check false 0 1 0 3 = true := by decide +kernel
theorem check_false_0_1_10 : check false 0 1 1 0 = true := by decide +kernel
theorem check_false_0_1_12 : check false 0 1 1 2 = true := by decide +kernel
theorem check_false_0_1_13 : check false 0 1 1 3 = true := by decide +kernel
theorem check_false_0_1_20 : check false 0 1 2 0 = true := by decide +kernel
theorem check_false_0_1_21 : check false 0 1 2 1 = true := by decide +kernel
theorem check_false_0_1_23 : check false 0 1 2 3 = true := by decide +kernel
theorem check_false_0_1_30 : check false 0 1 3 0 = true := by decide +kernel
theorem check_false_0_1_31 : check false 0 1 3 1 = true := by decide +kernel
theorem check_false_0_1_32 : check false 0 1 3 2 = true := by decide +kernel
theorem check_false_0_2_01 : check false 0 2 0 1 = true := by decide +kernel
theorem check_false_0_2_02 : check false 0 2 0 2 = true := by decide +kernel
theorem check_false_0_2_03 : check false 0 2 0 3 = true := by decide +kernel
theorem check_false_0_2_10 : check false 0 2 1 0 = true := by decide +kernel
theorem check_false_0_2_12 : check false 0 2 1 2 = true := by decide +kernel
theorem check_false_0_2_13 : check false 0 2 1 3 = true := by decide +kernel
theorem check_false_0_2_20 : check false 0 2 2 0 = true := by decide +kernel
theorem check_false_0_2_21 : check false 0 2 2 1 = true := by decide +kernel
theorem check_false_0_2_23 : check false 0 2 2 3 = true := by decide +kernel
theorem check_false_0_2_30 : check false 0 2 3 0 = true := by decide +kernel
theorem check_false_0_2_31 : check false 0 2 3 1 = true := by decide +kernel
theorem check_false_0_2_32 : check false 0 2 3 2 = true := by decide +kernel

theorem all_false_0 (G : Nat) (ps pt : Step) (hG : G = 1 ∨ G = 2) (hs : ps.val < 4) (ht : pt.val < 4)
    (ne : ps ≠ pt) : check false 0 G ps pt = true := by
  match G, hG, ps, hstep_cases ps hs, pt, hstep_cases pt ht, ne with
  | _, .inl rfl, _, .inl rfl, _, .inl rfl, ne => exact absurd rfl ne
  | _, .inl rfl, _, .inl rfl, _, .inr (.inl rfl), ne => exact check_false_0_1_01
  | _, .inl rfl, _, .inl rfl, _, .inr (.inr (.inl rfl)), ne => exact check_false_0_1_02
  | _, .inl rfl, _, .inl rfl, _, .inr (.inr (.inr rfl)), ne => exact check_false_0_1_03
  | _, .inl rfl, _, .inr (.inl rfl), _, .inl rfl, ne => exact check_false_0_1_10
  | _, .inl rfl, _, .inr (.inl rfl), _, .inr (.inl rfl), ne => exact absurd rfl ne
  | _, .inl rfl, _, .inr (.inl rfl), _, .inr (.inr (.inl rfl)), ne => exact check_false_0_1_12
  | _, .inl rfl, _, .inr (.inl rfl), _, .inr (.inr (.inr rfl)), ne => exact check_false_0_1_13
  | _, .inl rfl, _, .inr (.inr (.inl rfl)), _, .inl rfl, ne => exact check_false_0_1_20
  | _, .inl rfl, _, .inr (.inr (.inl rfl)), _, .inr (.inl rfl), ne => exact check_false_0_1_21
  | _, .inl rfl, _, .inr (.inr (.inl rfl)), _, .inr (.inr (.inl rfl)), ne => exact absurd rfl ne
  | _, .inl rfl, _, .inr (.inr (.inl rfl)), _, .inr (.inr (.inr rfl)), ne => exact check_false_0_1_23
  | _, .inl rfl, _, .inr (.inr (.inr rfl)), _, .inl rfl, ne => exact check_false_0_1_30
  | _, .inl rfl, _, .inr (.inr (.inr rfl)), _, .inr (.inl rfl), ne => exact check_false_0_1_31
  | _, .inl rfl, _, .inr (.inr (.inr rfl)), _, .inr (.inr (.inl rfl)), ne => exact check_false_0_1_32
  | _, .inl rfl, _, .inr (.inr (.inr rfl)), _, .inr (.inr (.inr rfl)), ne => exact absurd rfl ne
  | _, .inr rfl, _, .inl rfl, _, .inl rfl, ne => exact absurd rfl ne
  | _, .inr rfl, _, .inl rfl, _, .inr (.inl rfl), ne => exact check_false_0_2_01
  | _, .inr rfl, _, .inl rfl, _, .inr (.inr (.inl rfl)), ne => exact check_false_0_2_02
  | _, .inr rfl, _, .inl rfl, _, .inr (.inr (.inr rfl)), ne => exact check_false_0_2_03
  | _, .inr rfl, _, .inr (.inl rfl), _, .inl rfl, ne => exact check_false_0_2_10
  | _, .inr rfl, _, .inr (.inl rfl), _, .inr (.inl rfl), ne => exact absurd rfl ne
  | _, .inr rfl, _, .inr (.inl rfl), _, .inr (.inr (.inl rfl)), ne => exact check_false_0_2_12
  | _, .inr rfl, _, .inr (.inl rfl), _, .inr (.inr (.inr rfl)), ne => exact check_false_0_2_13
  | _, .inr rfl, _, .inr (.inr (.inl rfl)), _, .inl rfl, ne => exact check_false_0_2_20
  | _, .inr rfl, _, .inr (.inr (.inl rfl)), _, .inr (.inl rfl), ne => exact check_false_0_2_21
  | _, .inr rfl, _, .inr (.inr (.inl rfl)), _, .inr (.inr (.inl rfl)), ne => exact absurd rfl ne
  | _, .inr rfl, _, .inr (.inr (.inl rfl)), _, .inr (.inr (.inr rfl)), ne => exact check_false_0_2_23
  | _, .inr rfl, _, .inr (.inr (.inr rfl)), _, .inl rfl, ne => exact check_false_0_2_30
  | _, .inr rfl, _, .inr (.inr (.inr rfl)), _, .inr (.inl rfl), ne => exact check_false_0_2_31
  | _, .inr rfl, _, .inr (.inr (.inr rfl)), _, .inr (.inr (.inl rfl)), ne => exact check_false_0_2_32
  | _, .inr rfl, _, .inr (.inr (.inr rfl)), _, .inr (.inr (.inr rfl)), ne => exact absurd rfl ne

end Lattice.Search
