import Lean42.Main6
import Lean42.CertLink
import Lean42.Dir
import Lean42.Open
import Lean42.SimpleRev
import Lean42.RegBridge
import Lean42.SymClass
import Lean42.ClassTransfer

/-!
  Lean42.TopHypProof -- the topological hypothesis `TopHyp6` for the knot type of the 5_2 polygon `P36`.

  Statement.  `TopHyp6 (KnotType P36)`: for every direction `D` of `colorDirs` and every polygon word `w` whose
  polygon is `Equiv` to a lattice-symmetric image of `P36`, if the diagram of `w` under `D` is regular then it
  has a non-trivial Fox 7-colouring.

  Proof.
  1. The lattice symmetry is one of the 48 tables `symF s` (`isSym_table`), and the image of `P36` is the
     polygon of the word `wordW.map (symF s)` (`wpoly_map`).
  2. The kernel-checked certificates give, for that word and `D`, a regular diagram and `7 < colP`
     (`colP_gt_of_symD`).
  3. `colP_equiv`: two `Equiv` polygons that are both regular at a direction `d0` have the same count at `d0`.
     The `Equiv` is a finite chain of simple polygons (`equiv_list`, `chain_simple`).  `exists_dir` gives a line
     `d0 + ε (1, k)` along which, off a finite set of `ε`, every polygon of the chain is regular and every
     Delta-triangle of the chain is drawn non-degenerate; along it the count does not change from one polygon
     of the chain to the next (`chain_colP`).  Near `ε = 0` the Gauss codes of the two ends equal their codes at
     `d0` (`Opn.gevs_open`).  Choose `ε > 0` small and off the finite set.
  4. The count `> 7` at `d0` for a regular diagram gives a non-trivial Fox colouring
     (`hasNontrivialColoring_of_colP`).
-/

set_option autoImplicit false

namespace Lean42

/-- the 5_2 polygon of the paper, the polygon of the word `Len52.w52` -/
def P36 : List Pt := wpoly Len52.w52

theorem wordW_eq : Certs.wordW = Len52.w52 := rfl

/-! ## Simplicity along a chain of moves -/

theorem sstep_simple {P Q : List Pt} (h : SStep P Q) (hP : Simple P) : Simple Q := by
  rcases h with h | h
  · cases h with
    | delta hd =>
      obtain ⟨a, b, c, R, -, -, -, hQ, -⟩ := hd
      exact hQ
    | rot => exact hP.rotate
    | rev => exact hP.reverse
    | trans t => exact hP.map (isAffInj_add t)
  · cases h with
    | delta hd =>
      obtain ⟨a, b, c, R, -, -, hQ, -, -⟩ := hd
      exact hQ
    | rot => exact Simple.of_rotate hP
    | rev => exact Simple.of_reverse hP
    | trans t => exact Simple.of_translate hP

theorem chain_simple : ∀ (l : List (List Pt)) (P : List Pt), List.IsChain SStep (P :: l) → Simple P →
    ∀ X ∈ P :: l, Simple X := by
  intro l
  induction l with
  | nil =>
    intro P _ hP X hX
    rw [List.mem_singleton] at hX
    rw [hX]; exact hP
  | cons Q l ih =>
    intro P hch hP X hX
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.1 hX with h | h
    · rw [h]; exact hP
    · exact ih Q hch.2 (sstep_simple hch.1 hP) X h

/-! ## Small positive parameters off a finite set -/

theorem exists_small_not_mem (B : Finset ℚ) {δ : ℚ} (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ε < δ ∧ ε ∉ B := by
  obtain ⟨ε, hε, hB⟩ := (Set.Ioo_infinite hδ).exists_notMem_finset B
  exact ⟨ε, hε.1, hε.2, hB⟩

/-! ## Invariance of the count between two regular ends of an `Equiv` -/

/-- **Two equivalent polygons, both regular at `(D1, D2)`, have the same number of `R7`-colourings there.** -/
theorem colP_equiv {P Q : List Pt} (hE : Equiv P Q) (hP : Simple P) (D1 D2 : ℚ)
    (hRP : Reg D1 D2 (edges P)) (hRQ : Reg D1 D2 (edges Q)) :
    colP R7 D1 D2 P = colP R7 D1 D2 Q := by
  obtain ⟨l, hch, hlast⟩ := equiv_list hE
  have hS := chain_simple l P hch hP
  obtain ⟨k, B, hB⟩ := exists_dir (P :: l) hS (P :: l).flatten D1 D2
  obtain ⟨e1, he1, h1⟩ := Opn.gevs_open D1 D2 1 k (edges P) hRP
  obtain ⟨e2, he2, h2⟩ := Opn.gevs_open D1 D2 1 k (edges Q) hRQ
  obtain ⟨ε, hε0, hεδ, hεB⟩ := exists_small_not_mem B (lt_min he1 he2)
  obtain ⟨hReg, hTri⟩ := hB ε hεB
  have hc := chain_colP (D1 + ε) (D2 + k * ε) (P :: l).flatten
    (fun X _ hd => colP_reverse_R7 _ _ X hd) hTri l P hch hS (fun X hX => (hReg X hX).gen)
    (fun X hX x hx => List.mem_flatten.2 ⟨X, hX, hx⟩)
  rw [hlast] at hc
  have g1 := h1 ε hε0 (lt_of_lt_of_le hεδ (min_le_left _ _))
  have g2 := h2 ε hε0 (lt_of_lt_of_le hεδ (min_le_right _ _))
  rw [mul_one, mul_comm ε k] at g1 g2
  unfold colP at hc ⊢
  rw [← g1, ← g2]
  exact hc

/-! ## The hypothesis -/

theorem colorDirs_z {D : Len52.V3} (hD : D ∈ Len52.colorDirs) : 0 < D.z := by
  simp [Len52.colorDirs] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **`TopHyp6` for the knot type of `P36`.** -/
theorem topHyp6_P36 : TopHyp6 (KnotType P36) := by
  intro D hD w hT hsome
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hpoly, f, hf, hE⟩ := hT
  have hpoly52 : Len52.IsPolygon w := (isPolygon_iff52 w).2 hpoly
  have hz := colorDirs_z hD
  obtain ⟨s, hs, hfs⟩ := isSym_table f hf
  have hsym : symMat f = symMat (Certs.symF s) := by
    funext x
    simp only [symMat, hfs 0 (by decide), hfs 2 (by decide), hfs 4 (by decide)]
  have hQ : P36.map (symMat f) = wpoly (Certs.wordW.map (Certs.symF s)) := by
    rw [hsym, P36, ← wordW_eq, wpoly_map (SymClass.symF_isSym s hs) Certs.wordW (by decide)]
  rw [hQ] at hE
  have hpoly' := isPolygon_sym s hs
  obtain ⟨xs, hxs⟩ := Certs.cert_all s hs D hD
  obtain ⟨cs', hcs', -⟩ := Certs.certOK_sound D _ xs hxs
  have h7 := colP_gt_of_symD s hs D hD
  have heq := colP_equiv hE (simple_wpoly hpoly) _ _ (reg_of_diagram hz hpoly52 hcs)
    (reg_of_diagram hz hpoly' hcs')
  rw [← heq] at h7
  exact hasNontrivialColoring_of_colP hz hpoly52 hcs h7

/-- **Every lattice polygon of the knot type of `P36` has at least 36 edges**, given `CompCert` (the
    completeness of the search, which stays a hypothesis). -/
theorem no_short_P36 (hComp : Len52.CompCert) : ∀ w, KnotType P36 w → 36 ≤ w.length :=
  no_short6 _ (knotClass_transfer (knotClass P36)) topHyp6_P36 hComp

end Lean42
