/- The target: `34 alpha(K) <= 9 Len(K)`, proved from the published theorems and from the lemmas of our own paper that
are still open. The open lemmas are the three `def ... : Prop` below (see `PLAN.md`); they are NOT published
results. Progress is measured by removing them from `lattice_bound`. -/
import Lattice.Joints
import Lattice.Knot
import Lattice.Arithmetic
import Ropelength.IsotopyThm
import Ropelength.Contact

open Ropelength

namespace Lattice

/-- **Open (1): the two shortening moves** (`lem:uturn` and the Empty-Box lemma). A nontrivial polygon with a
word `a,b,-a`, or `a,b,c,-a,-b` along three axes, has a shorter polygon of the same type. -/
def OpenMoves : Prop :=
  IsotopyExtensionThm → ∀ (n : ℕ) [NeZero n] (C : Closed n), ¬IsUnknot C.link →
    ((∃ i, C.w (i+2) = (C.w i).opp) ∨ (∃ i, (C.w i).axis ≠ (C.w (i+1)).axis ∧ (C.w (i+2)).axis ≠ (C.w i).axis ∧
      (C.w (i+2)).axis ≠ (C.w (i+1)).axis ∧ C.w (i+3) = (C.w i).opp ∧ C.w (i+4) = (C.w (i+1)).opp)) →
    ∃ (m : ℕ) (_ : NeZero m), m < n ∧ ∃ C' : Closed m, C.link.Equiv C'.link

/-- **Open (2): `thm:main`, `6 alpha <= L + C`** (`arc_index_bound.tex`, Sections 2 to 4). -/
def OpenCorners : Prop :=
  IsotopyExtensionThm → DynnikovPrasolovThm → ∀ (n : ℕ) [NeZero n] (P : Polygon n), ¬IsUnknot P.closed.link →
    6 * (P.closed.link.arcIndex : ℝ) ≤ n + corners P.w

/-- **Open (3): the curve `Q`** (file 10, Sections 2 to 4). Seen along each axis, the arc index is at most the
mean cost of the joints plus the mean cost of the chains whose strands separate at both ends. -/
def OpenCurve : Prop :=
  IsotopyExtensionThm → DynnikovPrasolovThm → ∀ (n : ℕ) [NeZero n] (P : Polygon n), ¬IsUnknot P.closed.link →
    ∀ A : Fin 3, (P.closed.link.arcIndex : ℝ)
      ≤ ∑ c, (P.rot A).jointCost c + ∑ x ∈ (P.rot A).fulls, ((P.rot A).toChain x).cost

theorem arcIndex_congr {K L : Link} (h : K.Equiv L) : K.arcIndex = L.arcIndex := by
  unfold Link.arcIndex; simp only [h.iff]

/-- the bound for one polygon without the two words -/
theorem polygon_bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) (h6 : OpenCorners) (hQ : OpenCurve)
    {n : ℕ} [NeZero n] (P : Polygon n) (nt : ¬IsUnknot P.closed.link) :
    34 * (P.closed.link.arcIndex : ℝ) ≤ 9 * n := by
  refine bound_34_9_of P.w P.locallyAllowed _ ?_ (h6 IE DP n P nt)
  have s := Finset.sum_le_sum fun A (_ : A ∈ (Finset.univ : Finset (Fin 3))) => hQ IE DP n P nt A
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib] at s
  have j := P.sum_jointCost_le
  have c := (Polygon.polygon_chains P).2
  push_cast at s
  linarith

/-- **The target.** For a nontrivial knot type `K` and every closed lattice polygon of this type with `n` edges,
`34 alpha(K) <= 9 n`. -/
theorem lattice_bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm)
    (h1 : OpenMoves) (h6 : OpenCorners) (hQ : OpenCurve)
    (K : Link) (nontrivial : ¬IsUnknot K) {n : ℕ} [NeZero n] (C : Closed n) (type : K.Equiv C.link) :
    34 * K.arcIndex ≤ 9 * n := by
  classical
  -- a shortest polygon of the type
  have ex : ∃ m : ℕ, ∃ _ : NeZero m, ∃ C' : Closed m, K.Equiv C'.link := ⟨n, inferInstance, C, type⟩
  have le : Nat.find ex ≤ n := Nat.find_le ⟨inferInstance, C, type⟩
  obtain ⟨ne, C0, t0⟩ := Nat.find_spec ex
  have nt : ¬IsUnknot C0.link := fun u => nontrivial (t0.trans u)
  have short : ¬((∃ i, C0.w (i+2) = (C0.w i).opp) ∨ (∃ i, (C0.w i).axis ≠ (C0.w (i+1)).axis ∧
      (C0.w (i+2)).axis ≠ (C0.w i).axis ∧ (C0.w (i+2)).axis ≠ (C0.w (i+1)).axis ∧
      C0.w (i+3) = (C0.w i).opp ∧ C0.w (i+4) = (C0.w (i+1)).opp)) := fun h => by
    obtain ⟨m, _, lt, C', e⟩ := h1 IE _ C0 nt h
    exact Nat.find_min ex lt ⟨inferInstance, C', t0.trans e⟩
  let P : Polygon (Nat.find ex) := ⟨C0.w, C0.two_lt, C0.closes, C0.simple,
    fun i h => short (Or.inl ⟨i, h⟩), fun i a b c h => short (Or.inr ⟨i, a, b, c, h.1, h.2⟩)⟩
  have b := polygon_bound IE DP h6 hQ P nt
  have e : K.arcIndex = P.closed.link.arcIndex := arcIndex_congr t0
  rw [e]
  have b' : 34 * P.closed.link.arcIndex ≤ 9 * Nat.find ex := by exact_mod_cast b
  omega

end Lattice
