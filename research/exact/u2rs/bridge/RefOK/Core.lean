import L42.MathPath.Defs
import L42.WitnessData

/-! # The reference check of each target, in pieces the kernel can evaluate

`refCheck` looks at 6 directions, 48 lattice symmetries and both orientations of the reference polygon.
`cell i d a` is its part for target `i`, direction `d` and the symmetries `a .. a+7`, for all quandles of the target
(so that each diagram is built once).  36 cells make up one target; `gen.py` writes them. -/

set_option autoImplicit false

namespace RefOK
open Lean42 Lean42.Spec Lean42.MathPath L42 L42.Col

def knot (i : Nat) : Target := targets.getD i ⟨"", 0, [], true⟩
def word (i : Nat) : List Nat := ((witnesses.getD i none).map (·.word)).getD []
def dirAt (d : Nat) := colDirs.getD d ⟨0, 0, 0⟩

def diagramOK (i d : Nat) (x : List Nat) : Bool :=
  match diagram (dirAt d) x with
  | none => false
  | some cs => (knot i).qs.all fun qa =>
    match countCert qa.1 cs with
    | none => false
    | some v => qa.2.contains v

def cell (i d a : Nat) : Bool :=
  (List.range' a 8).all fun s =>
    [(word i).map (Certs.symF s), revWord ((word i).map (Certs.symF s))].all (diagramOK i d)

/-- the 36 cells of a target give `refCheck` for each of its quandles -/
theorem refCheck_of_cells (i : Nat) (h : ∀ d, d < 6 → ∀ j, j < 6 → cell i d (8 * j) = true) :
    ∀ qa ∈ (knot i).qs, refCheck qa.1 qa.2 (word i) = true := by
  intro qa hqa
  unfold refCheck
  refine List.all_eq_true.2 fun D hD => List.all_eq_true.2 fun s hs => List.all_eq_true.2 fun x hx => ?_
  obtain ⟨d, hd, hdD⟩ := List.getElem_of_mem hD
  have h6 : colDirs.length = 6 := rfl
  have hs48 : s < 48 := List.mem_range.1 hs
  have hc := h d (by omega) (s / 8) (by omega)
  have hs' : s ∈ List.range' (8 * (s / 8)) 8 := by
    rw [List.mem_range'_1]; omega
  have := List.all_eq_true.1 (List.all_eq_true.1 hc s hs') x hx
  have eD : dirAt d = D := by
    unfold dirAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; exact hdD
  unfold diagramOK at this
  rw [eD] at this
  cases hx' : diagram D x with
  | none => rw [hx'] at this; simp at this
  | some cs =>
    rw [hx'] at this
    have := List.all_eq_true.1 this qa hqa
    exact this

end RefOK
