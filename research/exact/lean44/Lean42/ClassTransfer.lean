/-
  Lean42.ClassTransfer -- the copy `Lean42.Spec` of the definitions of `Len52.Spec` has the same content.

  `Lean42/Spec.lean` is `Len52/Spec.lean` with the namespace renamed, so the two have separate types of points
  (`Len52.V3`, `Lean42.Spec.V3`).  Here `cvt` maps one to the other, the vertices of a word correspond, and
  a knot class in the sense of `Lean42.Spec` is a knot class in the sense of `Len52` (`knotClass_transfer`).
-/
import Len52
import Lean42.Knot

namespace Lean42

/-- the points of the two copies correspond -/
def cvt (v : Len52.V3) : Lean42.Spec.V3 := ⟨v.x, v.y, v.z⟩

theorem cvt_inj : Function.Injective cvt := by
  intro a b h
  cases a; cases b
  simp only [cvt, Lean42.Spec.V3.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp [h1, h2, h3]

theorem cvt_add (a b : Len52.V3) : cvt (a + b) = cvt a + cvt b := rfl
theorem cvt_zero : cvt (0 : Len52.V3) = 0 := rfl

theorem cvt_unit (d : ℕ) : cvt (Len52.unit d) = Lean42.Spec.unit d := by
  rcases d with _ | _ | _ | _ | _ | _ | d <;> rfl

theorem vertsFrom_cvt (v : Len52.V3) (w : List ℕ) :
    (Len52.vertsFrom v w).map cvt = Lean42.Spec.vertsFrom (cvt v) w := by
  induction w generalizing v with
  | nil => rfl
  | cons d ds ih =>
    simp only [Len52.vertsFrom, Lean42.Spec.vertsFrom, List.map_cons, ih, cvt_add, cvt_unit]

theorem verts_cvt (w : List ℕ) : (Len52.verts w).map cvt = Lean42.Spec.verts w := by
  unfold Len52.verts Lean42.Spec.verts
  rw [vertsFrom_cvt, cvt_zero]

theorem vset_cvt (w : List ℕ) : (Len52.vset w).map cvt = Lean42.Spec.vset w := by
  unfold Len52.vset Lean42.Spec.vset
  rw [← verts_cvt, List.map_take]

theorem vtx_cvt (w : List ℕ) (i : ℕ) : cvt (Len52.vtx w i) = Lean42.Spec.vtx w i := by
  unfold Len52.vtx Lean42.Spec.vtx
  rw [← verts_cvt]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : (Len52.verts w)[i]? <;> simp [cvt_zero]

theorem mem_vset_cvt (w : List ℕ) (x : Len52.V3) : x ∈ Len52.vset w ↔ cvt x ∈ Lean42.Spec.vset w := by
  rw [← vset_cvt]
  exact (List.mem_map_of_injective cvt_inj).symm

theorem isPolygon_iff52 (w : List ℕ) : Len52.IsPolygon w ↔ Lean42.Spec.IsPolygon w := by
  unfold Len52.IsPolygon Lean42.Spec.IsPolygon
  have h1 : Len52.vtx w w.length = 0 ↔ Lean42.Spec.vtx w w.length = 0 := by
    rw [← vtx_cvt]
    constructor
    · intro h; rw [h, cvt_zero]
    · intro h; exact cvt_inj (h.trans cvt_zero.symm)
  have h2 : (Len52.vset w).Nodup ↔ (Lean42.Spec.vset w).Nodup := by
    rw [← vset_cvt]
    exact (List.nodup_map_iff cvt_inj).symm
  rw [h1, h2]

/-- a knot class in the sense of `Lean42.Spec` is one in the sense of `Len52` -/
theorem knotClass_transfer {T : List ℕ → Prop} (h : Lean42.Spec.KnotClass T) : Len52.KnotClass T where
  polygon := fun w hw => (isPolygon_iff52 w).2 (h.polygon w hw)
  rot := fun w hw => h.rot w hw
  reverse := fun w hw => h.reverse w hw
  sym := fun f w hf hw => h.sym f w hf hw
  flip := by
    intro w i hT h1 h2 hax hD
    refine h.flip w i hT h1 h2 hax ?_
    intro hmem
    apply hD
    rw [mem_vset_cvt, cvt_add, vtx_cvt, cvt_unit]
    exact hmem
  uturn := fun w i hT h6 h3 hax hrev => h.uturn w i hT h6 h3 hax hrev

end Lean42
