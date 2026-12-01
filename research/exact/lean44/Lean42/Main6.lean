/-
  Lean42.Main6 -- `Len52.no_short` with the topological hypothesis only for the six fixed directions.

  `Len52.TopHyp T` asks that every regular diagram of a member of `T`, for every direction `D`, has a non-constant
  Fox 7-colouring.  The proof of `Len52.no_short` uses it only for a direction that `Len52.colorCheck_sound` returns,
  and that is one of the six directions `colorDirs` (the proof of `colorCheck_sound` says so).  So the hypothesis can
  be weakened to those six directions, which is what `TopHyp6` states.  The proof below is the proof of
  `Len52.Main.no_short` with that one change.
-/
import Len52

namespace Lean42
open Len52 Len52.Search

/-- the topological hypothesis for the six directions used by the certificates -/
def TopHyp6 (T : List Nat → Prop) : Prop :=
  ∀ D ∈ colorDirs, ∀ w, T w → (diagram D w).isSome → HasNontrivialColoring D w

theorem colorCheck_sound' (w : List Nat) (h : colorCheck w = true) :
    ∃ D ∈ colorDirs, (diagram D w).isSome ∧ ¬ HasNontrivialColoring D w := by
  obtain ⟨D, hDm, hD⟩ := List.any_eq_true.mp h
  exact ⟨D, hDm, colorCheckD_isSome D w hD, colorCheckD_sound D w hD⟩

theorem no_short6 (T : List Nat → Prop) (hT : KnotClass T) (hTop : TopHyp6 T) (hComp : CompCert) :
    ∀ w, T w → 36 ≤ w.length := by
  intro w0 h0
  obtain ⟨w, hw, hlen, hsq⟩ := exists_survivor T hT w0 h0
  have hno : ∀ v, T v → colorCheck v = true → False := by
    intro v hv hc
    obtain ⟨D, hDm, hD, hnot⟩ := colorCheck_sound' v hc
    exact hnot (hTop D hDm v hv hD)
  have hpoly := hT.polygon w hw
  have heven := isPolygon_length_even w hpoly
  refine Nat.le_of_not_lt fun hlt => ?_
  rcases hsq with h4 | hS
  · exact hno w hw (square_ok w h4 hpoly)
  · have hN : w.length ≤ 34 := by omega
    have h4 : 4 ≤ w.length := hpoly.1
    have hmem : w.length ∈ lengths := by
      simp only [lengths, List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hP : 0 < Len52.parts w.length := parts_pos _
    let r := key ((w.take 9).reverse) % Len52.parts w.length
    have hr : r < Len52.parts w.length := Nat.mod_lt _ hP
    have hin := search_complete w hS hN (Len52.parts w.length) r hP (Or.inr rfl)
    exact hno w hw (hComp w.length hmem r hr w hin)

end Lean42
