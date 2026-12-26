/- **The target:** `34 alpha(K) <= 9 Len(K)`. This file proves it from the published theorems and `def OpenCurve : Prop`,
a lemma of our own; `OpenCurve` is proved in `CutFinal.lean` (`Cut.open_curve`), and `Cut.thirty_four` is the final
statement. The other lemmas are the shortening moves (`open_moves`, in `Shorter.lean`) and `6 alpha <= L + C`
(`six_alpha_le`, in `SharpEnd.lean`); they give `3 alpha(K) <= Len(K)` (`three_bound`) without `OpenCurve`. -/
import Lattice.Joints
import Lattice.Knot
import Lattice.Arithmetic
import Lattice.Shorter
import Lattice.SharpEnd
import Ropelength.IsotopyThm
import Ropelength.Contact

open Ropelength

namespace Lattice

/-- **The curve `Q`** (file 10, Sections 2 to 4). Seen along each axis, the arc index is at most the
mean cost of the joints plus the mean cost of the chains whose strands separate at both ends. -/
def OpenCurve : Prop :=
  IsotopyExtensionThm → DynnikovPrasolovThm → ∀ (n : ℕ) [NeZero n] (P : Polygon n), ¬IsUnknot P.closed.link →
    ∀ A : Fin 3, (P.closed.link.arcIndex : ℝ)
      ≤ ∑ c, (P.rot A).jointCost c + ∑ x ∈ (P.rot A).fulls, ((P.rot A).toChain x).cost

theorem arcIndex_congr {K L : Link} (h : K.Equiv L) : K.arcIndex = L.arcIndex := by
  unfold Link.arcIndex; simp only [h.iff]

/-- the bound for one polygon without the two words -/
theorem polygon_bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) (hQ : OpenCurve)
    {n : ℕ} [NeZero n] (P : Polygon n) (nt : ¬IsUnknot P.closed.link) :
    34 * (P.closed.link.arcIndex : ℝ) ≤ 9 * n := by
  refine bound_34_9_of P.w P.locallyAllowed _ ?_ (six_alpha_le IE DP P)
  have s := Finset.sum_le_sum fun A (_ : A ∈ (Finset.univ : Finset (Fin 3))) => hQ IE DP n P nt A
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib] at s
  have j := P.sum_jointCost_le
  have c := (Polygon.polygon_chains P).2
  push_cast at s
  linarith

/-- every closed polygon of a nontrivial type can be replaced by one of the same type, not longer, without spurs
and Empty-Box words -/
theorem reduced (IE : IsotopyExtensionThm) (K : Link) (nontrivial : ¬IsUnknot K) {n : ℕ} [NeZero n] (C : Closed n)
    (type : K.Equiv C.link) : ∃ m : ℕ, ∃ _ : NeZero m, ∃ P : Polygon m, m ≤ n ∧ K.Equiv P.closed.link := by
  classical
  -- a shortest polygon of the type
  have ex : ∃ m : ℕ, ∃ _ : NeZero m, ∃ C' : Closed m, K.Equiv C'.link := ⟨n, inferInstance, C, type⟩
  have le : Nat.find ex ≤ n := Nat.find_le ⟨inferInstance, C, type⟩
  obtain ⟨ne, C0, t0⟩ := Nat.find_spec ex
  have nt : ¬IsUnknot C0.link := fun u => nontrivial (t0.trans u)
  have short : ¬((∃ i, C0.w (i+2) = (C0.w i).opp) ∨ (∃ i, (C0.w i).axis ≠ (C0.w (i+1)).axis ∧
      (C0.w (i+2)).axis ≠ (C0.w i).axis ∧ (C0.w (i+2)).axis ≠ (C0.w (i+1)).axis ∧
      C0.w (i+3) = (C0.w i).opp ∧ C0.w (i+4) = (C0.w (i+1)).opp)) := fun h => by
    obtain ⟨m, _, lt, C', e⟩ := open_moves IE _ C0 nt h
    exact Nat.find_min ex lt ⟨inferInstance, C', t0.trans e⟩
  exact ⟨Nat.find ex, ne, ⟨C0.w, C0.two_lt, C0.closes, C0.simple,
    fun i h => short (Or.inl ⟨i, h⟩), fun i a b c h => short (Or.inr ⟨i, a, b, c, h.1, h.2⟩)⟩, le, t0⟩

/-- **Proved, from the published theorems alone:** `3 alpha(K) <= n` for a nontrivial knot type `K` and every closed
lattice polygon of this type with `n` edges. -/
theorem three_bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm)
    (K : Link) (nontrivial : ¬IsUnknot K) {n : ℕ} [NeZero n] (C : Closed n) (type : K.Equiv C.link) :
    3 * K.arcIndex ≤ n := by
  obtain ⟨m, _, P, le, t⟩ := reduced IE K nontrivial C type
  have b := six_alpha_le IE DP P
  have c : corners P.w ≤ m := by
    unfold corners
    refine (Finset.sum_le_sum fun i _ => (show corner (P.w (i+3)) (P.w (i+4)) ≤ 1 by
      unfold corner; split <;> omega)).trans ?_
    simp
  have b' : 6 * P.closed.link.arcIndex ≤ m + corners P.w := by exact_mod_cast b
  have e : K.arcIndex = P.closed.link.arcIndex := arcIndex_congr t
  omega

/-- **The target.** For a nontrivial knot type `K` and every closed lattice polygon of this type with `n` edges,
`34 alpha(K) <= 9 n`. -/
theorem lattice_bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) (hQ : OpenCurve)
    (K : Link) (nontrivial : ¬IsUnknot K) {n : ℕ} [NeZero n] (C : Closed n) (type : K.Equiv C.link) :
    34 * K.arcIndex ≤ 9 * n := by
  obtain ⟨m, _, P, le, t⟩ := reduced IE K nontrivial C type
  have nt : ¬IsUnknot P.closed.link := fun u => nontrivial (t.trans u)
  have b := polygon_bound IE DP hQ P nt
  have e : K.arcIndex = P.closed.link.arcIndex := arcIndex_congr t
  have b' : 34 * P.closed.link.arcIndex ≤ 9 * m := by exact_mod_cast b
  omega

end Lattice
