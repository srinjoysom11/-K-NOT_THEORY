/-
  Lean42.Dir -- one direction for a whole chain.

  Along a line of directions `(D1 + ε, D2 + k ε)`, the drawn area `Odet` of a triangle `abc` is an affine function of
  `ε` (`odet_ev3`): it is the triple product `((b - a) × (c - a)) · (-α, -β, 1)`.  If `a, b, c` are not collinear,
  this function is not zero for all `ε` once the slope `k` avoids one value; then it has at most one root.  With
  `exists_good_slope` this gives a direction where all polygons of a finite list are regular and no non-collinear
  triple of their vertices is drawn on a line, for every `ε` outside a finite set.
-/
import Lean42.Chain

set_option autoImplicit false

namespace Lean42

open Classical

theorem odet_ev3 (α β : ℚ) (a b c : Pt) : Odet α β a b c = ev3 (b - a) (c - a) α β := by
  simp only [Odet, det2, prj, ev3, cr0, cr1, cr2, Pi.sub_apply]; ring

/-- finitely many conditions, each failing on a finite set, fail together on a finite set -/
theorem fin_all {γ : Type} (Ls : List γ) (Q : γ → ℚ → Prop) (h : ∀ L ∈ Ls, ∃ B : Finset ℚ, ∀ ε ∉ B, Q L ε) :
    ∃ B : Finset ℚ, ∀ ε ∉ B, ∀ L ∈ Ls, Q L ε := by
  induction Ls with
  | nil => exact ⟨∅, fun _ _ L hL => absurd hL List.not_mem_nil⟩
  | cons L0 Ls ih =>
    obtain ⟨B0, hB0⟩ := h L0 List.mem_cons_self
    obtain ⟨B1, hB1⟩ := ih (fun L hL => h L (List.mem_cons_of_mem _ hL))
    refine ⟨B0 ∪ B1, fun ε hε L hL => ?_⟩
    rw [Finset.mem_union, not_or] at hε
    rcases List.mem_cons.1 hL with rfl | hL
    · exact hB0 ε hε.1
    · exact hB1 ε hε.2 L hL

/-- the slopes to avoid for the triangles of `Vs` -/
def triK (Vs : List Pt) : Finset ℚ :=
  ((Vs.toFinset ×ˢ Vs.toFinset ×ˢ Vs.toFinset).image
    fun x => -cr0 (x.2.1 - x.1) (x.2.2 - x.1) / cr1 (x.2.1 - x.1) (x.2.2 - x.1))

/-- **Triangles along the line.** -/
theorem triOK_line (Vs : List Pt) (D1 D2 k : ℚ) (hk : k ∉ triK Vs) :
    ∃ B : Finset ℚ, ∀ ε ∉ B, TriOK (D1 + ε) (D2 + k * ε) Vs := by
  -- one root per triple
  let root : Pt × Pt × Pt → ℚ := fun x =>
    (cr2 (x.2.1 - x.1) (x.2.2 - x.1) - D1 * cr0 (x.2.1 - x.1) (x.2.2 - x.1) - D2 * cr1 (x.2.1 - x.1) (x.2.2 - x.1)) /
      (cr0 (x.2.1 - x.1) (x.2.2 - x.1) + k * cr1 (x.2.1 - x.1) (x.2.2 - x.1))
  refine ⟨(Vs.toFinset ×ˢ Vs.toFinset ×ˢ Vs.toFinset).image root, fun ε hε a ha b hb c hc hC hO => ?_⟩
  rw [odet_ev3] at hO
  have hmem : (a, b, c) ∈ Vs.toFinset ×ˢ Vs.toFinset ×ˢ Vs.toFinset := by
    simp [List.mem_toFinset, ha, hb, hc]
  set p := cr0 (b - a) (c - a)
  set q := cr1 (b - a) (c - a)
  set r := cr2 (b - a) (c - a)
  have hO' : (r - D1 * p - D2 * q) - ε * (p + k * q) = 0 := by
    simp only [ev3] at hO; linear_combination hO
  by_cases hs : p + k * q = 0
  · -- the slope vanishes: then `q = 0` (else `k` is the avoided value), so `p = 0`, and `r = 0`
    have hq : q = 0 := by
      by_contra hq
      apply hk
      refine Finset.mem_image.2 ⟨(a, b, c), hmem, ?_⟩
      show -p / q = k
      rw [div_eq_iff hq]; linarith
    have hp : p = 0 := by rw [hq] at hs; linarith
    apply hC
    refine ⟨hp, hq, ?_⟩
    rw [hs, hp, hq] at hO'; linarith
  · apply hε
    refine Finset.mem_image.2 ⟨(a, b, c), hmem, ?_⟩
    show (r - D1 * p - D2 * q) / (p + k * q) = ε
    rw [div_eq_iff hs]; linarith

/-- **One direction for a chain.** -/
theorem exists_dir (Ls : List (List Pt)) (hS : ∀ L ∈ Ls, Simple L) (Vs : List Pt) (D1 D2 : ℚ) :
    ∃ k : ℚ, ∃ B : Finset ℚ, ∀ ε ∉ B,
      (∀ L ∈ Ls, Reg (D1 + ε) (D2 + k * ε) (edges L)) ∧ TriOK (D1 + ε) (D2 + k * ε) Vs := by
  obtain ⟨k, hk, hL⟩ := exists_good_slope Ls hS D1 D2 (triK Vs : Set ℚ) (Finset.finite_toSet _)
    (noTriple_line Ls hS D1 D2)
  obtain ⟨B1, hB1⟩ := fin_all Ls (fun L ε => Reg (D1 + ε) (D2 + k * ε) (edges L)) hL
  obtain ⟨B2, hB2⟩ := triOK_line Vs D1 D2 k (fun h => hk (Finset.mem_coe.2 h))
  refine ⟨k, B1 ∪ B2, fun ε hε => ?_⟩
  rw [Finset.mem_union, not_or] at hε
  exact ⟨hB1 ε hε.1, hB2 ε hε.2⟩

end Lean42
