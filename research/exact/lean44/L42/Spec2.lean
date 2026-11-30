/-
  L42.Spec2 — the normal form of the second paper: DMON1-DMON7 (`Survive`, Lean42/Spec.lean, the
  5_2 paper) and the new tests DMON8+.

  DMON8 (the mirror rule tau).  The x-reflection sigma (e <-> w) maps a polygon to a polygon of the same
  knot class (a knot class is closed under the 48 lattice symmetries).  It keeps the axis counts and the
  potentials psi_Z, psi_Y, which see only the y- and z-coordinates.  So among the shortest words in normal
  form both P and sigma P are candidates, and DMON8 keeps the one whose canonical word is smaller.

  The canonical word of sigma P is easy to write down only when the bottom row of P (its vertices with
  y = z = 0) is the initial run v_0, ..., v_k of k = `leadE w` letters e.  Then the lowest vertex of
  sigma P is the image of v_k and its canonical word is `tauWord w`:
  * k = 0: sigma w itself (same start, same orientation);
  * k >= 1: start at the image of v_k and read backwards, i.e. the reversal of sigma (w_k ... w_{n-1}
    w_0 ... w_{k-1}).
  `RayFree w` is this condition on the bottom row: no vertex on the ray y = z = 0, x > k.
  `key` orders words of one length lexicographically (base-6 value).
-/
import Lean42.Spec

namespace Lean42.Spec

/-- the x-reflection on direction codes -/
def sgx (d : Nat) : Nat := if d = 0 then 1 else if d = 1 then 0 else d

/-- the number of leading letters e (direction 0) -/
def leadE : List Nat → Nat
  | [] => 0
  | d :: ds => if d = 0 then leadE ds + 1 else 0

/-- rotation by t letters: start the cycle at v_t -/
def rotT (t : Nat) (w : List Nat) : List Nat := w.drop t ++ w.take t

/-- the canonical word of the x-mirror image (valid under `RayFree`) -/
def tauWord (w : List Nat) : List Nat :=
  if leadE w = 0 then w.map sgx else revWord ((rotT (leadE w) w).map sgx)

/-- the bottom row condition: no vertex on the ray y = z = 0, x > leadE w -/
def RayFree (w : List Nat) : Prop :=
  ∀ j, j < w.length → (vtx w j).y = 0 → (vtx w j).z = 0 → (vtx w j).x ≤ (leadE w : Int)

/-- lexicographic key of a word (letters < 6): the base-6 number w_0 w_1 ... w_{n-1} -/
def key : List Nat → Nat
  | [] => 0
  | d :: ds => d * 6 ^ ds.length + key ds

/-- DMON8: if the bottom row is the initial run of e letters, w is not larger than the canonical word of
    its x-mirror -/
def TauOK (w : List Nat) : Prop := RayFree w → key w ≤ key (tauWord w)

/-- the normal form of the second paper (DMON1-DMON8) -/
def Survive2 (w : List Nat) : Prop := Survive w ∧ TauOK w


/-! ## DMON9 (Lemma 3 of the paper, used as a hypothesis): plane crossings

  Fix an axis A and a level p.  The mid-plane `crd A = p + 1/2` lies between the lattice planes at
  levels p and p + 1.  An edge v_t v_{t+1} crosses it exactly when its end points lie at levels p and
  p + 1.  `crossCount w A p` counts these edges.  Any closed polygon with vertices on both sides crosses
  the mid-plane an even number of times, so at least twice (proved in L42/SP/Plane.lean).  Lemma 3 says
  more for a shortest polygon of a prime knot: if some vertex lies below level p and some vertex lies
  above level p + 1, the mid-plane is crossed at least 4 times.  `PlaneOK w` is this statement for
  the three axes; `PlaneHyp T` says that every shortest word of the knot class T has it. -/

/-- the coordinate of axis A: 0 is x, 1 is y, 2 (and larger) is z -/
def crd (A : Nat) (v : V3) : Int := if A = 0 then v.x else if A = 1 then v.y else v.z

/-- the number of edges v_t v_{t+1} (t < n) whose end points lie at the levels p and p + 1 of axis A -/
def crossCount (w : List Nat) (A : Nat) (p : Int) : Nat :=
  ((List.range w.length).filter fun t => decide
    (min (crd A (vtx w t)) (crd A (vtx w (t + 1))) = p ∧ crd A (vtx w t) ≠ crd A (vtx w (t + 1)))).length

/-- Lemma 3 for the polygon of w: a mid-plane with a vertex below level p and a vertex above level
    p + 1 is crossed at least 4 times -/
def PlaneOK (w : List Nat) : Prop :=
  ∀ A, A < 3 → ∀ p : Int, (∃ t, t < w.length ∧ crd A (vtx w t) < p) →
    (∃ t, t < w.length ∧ p + 1 < crd A (vtx w t)) → 4 ≤ crossCount w A p

/-- the hypothesis on a knot class T: every word of T of least length satisfies `PlaneOK` -/
def PlaneHyp (T : List Nat → Prop) : Prop :=
  ∀ w, T w → (∀ u, T u → w.length ≤ u.length) → PlaneOK w

end Lean42.Spec
