/-
  Lean42.GenDef -- genericity of an edge list for the projection with direction parameters `(α, β)`
  (DELTA_TO_R.md, 2.0; the conditions of `genericB` in `Diagram.lean`, with the direction as a parameter).

  * `GVert`: no edge is drawn as a point;
  * `GNonAdj`: two non-adjacent edges are drawn disjoint, or meeting in one point that is interior to both, and then
    their drawings are not parallel (so `xing` sees the crossing);
  * `GAdj`: two consecutive edges `(u, v)`, `(v, w)` are drawn meeting only at the drawing of `v`;
  * `ParDistinct`: no two events on one edge have the same parameter (no triple point);
  * `Reg` adds: at every crossing the two edges have different heights (so over/under is decided).
-/
import Lean42.Frame

namespace Lean42

/-- the drawn point of an edge at parameter `t` -/
def dpt (α β : ℚ) (e : Edge) (t : ℚ) : ℚ × ℚ := dl (prj α β e.1) (prj α β e.2) t

/-- the height of an edge at parameter `t` -/
def zpt (e : Edge) (t : ℚ) : ℚ := e.1 2 + t * (e.2 2 - e.1 2)

def GVert (α β : ℚ) (es : List Edge) : Prop := ∀ e ∈ es, prj α β e.1 ≠ prj α β e.2

def GNonAdj (α β : ℚ) (es : List Edge) : Prop :=
  ∀ e ∈ es, ∀ e' ∈ es, nonAdj e e' = true → ∀ s t : ℚ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
    dpt α β e s = dpt α β e' t → (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ (pd α β e e').2.2.1 ≠ 0)

def GAdj (α β : ℚ) (es : List Edge) : Prop :=
  ∀ e ∈ es, ∀ e' ∈ es, e.2 = e'.1 → e ≠ e' → ∀ s t : ℚ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
    dpt α β e s = dpt α β e' t → (s = 1 ∧ t = 0)

/-- **Genericity** of an edge list for the direction `(α, β)` -/
structure Gen (α β : ℚ) (es : List Edge) : Prop where
  vert : GVert α β es
  nonadj : GNonAdj α β es
  adj : GAdj α β es
  pdist : ParDistinct α β es

/-- **Regularity**: generic, and the heights differ at every crossing -/
structure Reg (α β : ℚ) (es : List Edge) : Prop where
  gen : Gen α β es
  hgt : ∀ e ∈ es, ∀ e' ∈ es, nonAdj e e' = true → ∀ s t : ℚ, 0 < s → s < 1 → 0 < t → t < 1 →
    dpt α β e s = dpt α β e' t → zpt e s ≠ zpt e' t

end Lean42
