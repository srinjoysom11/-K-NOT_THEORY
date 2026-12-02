/-
  Lean42.TripleRes -- the residual triples of `TripleDir` (`Resid`) are good, so `NoTriple` holds off a finite set.

  Case (i)/(ii): the edges `e` and `f` are collinear (`zl` of both cross forms).  A drawn meeting of `e` and `f`
  at interior parameters forces the drawing direction `d = (-α, -β, 1)` to be parallel to the common direction
  `δf`, which is a linear condition on `α`.  Disjointness (`PairOK`) excludes the case where the two meeting
  points coincide.
-/
import Lean42.TripleDir

set_option autoImplicit false

namespace Lean42

/-- a point of the segment `[a, b]` at a parameter in `[0, 1]` -/
theorem lerp_mem (a b : Pt) (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : lerp3 a b r ∈ seg a b :=
  mem_seg.2 ⟨r, h0, h1, rfl⟩

/-- an interior point of `[a, b]` is neither endpoint -/
theorem lerp_ne_ends {a b : Pt} (hab : a ≠ b) {r : ℚ} (h0 : 0 < r) (h1 : r < 1) :
    lerp3 a b r ≠ a ∧ lerp3 a b r ≠ b := by
  obtain ⟨i, hi⟩ := exists_coord_ne hab
  constructor
  · intro h
    have h' := congrFun h i
    rw [lerp3_apply] at h'
    have : r * (b i - a i) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 this with h2 | h2
    · linarith
    · exact hi (by linarith)
  · intro h
    have h' := congrFun h i
    rw [lerp3_apply] at h'
    have : (1 - r) * (b i - a i) = 0 := by linear_combination -h'
    rcases mul_eq_zero.1 this with h2 | h2
    · linarith
    · exact hi (by linarith)

/-- **Collinear pair.**  Let `e, f` be disjoint (`PairOK`), with `e` and `f` collinear in the sense `zl`.
    If their drawings meet at `r` (interior to `e`) and `t`, then `δf` is parallel to `d`, which gives three
    linear equations in `(α, β)` (the components of `d × δf = 0`). -/
theorem pair_cross (α β : ℚ) (e f : Edge) (hpo : PairOK e f) (hne : e.1 ≠ e.2)
    (hA : zl (e.2 - e.1) (f.2 - f.1)) (hB : zl (f.1 - e.1) (f.2 - f.1))
    (r t : ℚ) (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hm : dpt α β e r = dpt α β f t) :
    f.2 1 - f.1 1 + β * (f.2 2 - f.1 2) = 0 ∧ f.2 0 - f.1 0 + α * (f.2 2 - f.1 2) = 0 ∧
      β * (f.2 0 - f.1 0) - α * (f.2 1 - f.1 1) = 0 := by
  rw [dpt_coords, dpt_coords, Prod.mk.injEq] at hm
  obtain ⟨h0, h1⟩ := hm
  have hw2 : (e.1 2 + r * (e.2 2 - e.1 2)) - (f.1 2 + t * (f.2 2 - f.1 2)) ≠ 0 := by
    intro hz
    have hXY : lerp3 e.1 e.2 r = lerp3 f.1 f.2 t := by
      funext i
      fin_cases i
      · show lerp3 e.1 e.2 r 0 = lerp3 f.1 f.2 t 0
        rw [lerp3_apply, lerp3_apply]
        linear_combination h0 - α * hz
      · show lerp3 e.1 e.2 r 1 = lerp3 f.1 f.2 t 1
        rw [lerp3_apply, lerp3_apply]
        linear_combination h1 - β * hz
      · show lerp3 e.1 e.2 r 2 = lerp3 f.1 f.2 t 2
        rw [lerp3_apply, lerp3_apply]
        linear_combination hz
    have hmem1 : lerp3 e.1 e.2 r ∈ seg e.1 e.2 := lerp_mem _ _ r hr0.le hr1.le
    have hmem2 : lerp3 e.1 e.2 r ∈ seg f.1 f.2 := by
      rw [hXY]; exact lerp_mem _ _ t ht0 ht1
    rcases (hpo _ hmem1 hmem2).1 with hx | hx
    · exact (lerp_ne_ends hne hr0 hr1).1 hx
    · exact (lerp_ne_ends hne hr0 hr1).2 hx
  simp only [zl, lin3, cr0, cr1, cr2, Pi.sub_apply] at hA hB
  obtain ⟨hA0, hA1, hA2⟩ := hA
  obtain ⟨hB0, hB1, hB2⟩ := hB
  have Z0 : ((e.1 2 + r * (e.2 2 - e.1 2)) - (f.1 2 + t * (f.2 2 - f.1 2))) * (f.2 1 - f.1 1 + β * (f.2 2 - f.1 2)) = 0 := by
    linear_combination (f.2 2 - f.1 2) * h1 - hB1 + r * hA1
  have Z1 : ((e.1 2 + r * (e.2 2 - e.1 2)) - (f.1 2 + t * (f.2 2 - f.1 2))) * (f.2 0 - f.1 0 + α * (f.2 2 - f.1 2)) = 0 := by
    linear_combination hB2 - r * hA2 + (f.2 2 - f.1 2) * h0
  have Z2 : ((e.1 2 + r * (e.2 2 - e.1 2)) - (f.1 2 + t * (f.2 2 - f.1 2))) * (β * (f.2 0 - f.1 0) - α * (f.2 1 - f.1 1)) = 0 := by
    linear_combination -hB0 + r * hA0 - (f.2 1 - f.1 1) * h0 + (f.2 0 - f.1 0) * h1
  exact ⟨(mul_eq_zero.1 Z0).resolve_left hw2, (mul_eq_zero.1 Z1).resolve_left hw2,
    (mul_eq_zero.1 Z2).resolve_left hw2⟩

/-- the pair `(e, h)` has no drawn meeting at interior parameters, off a finite set of `ε` (uniformly in `k`) -/
def PairGood (e h : Edge) (D1 D2 : ℚ) : Prop :=
  ∃ K : Set ℚ, K.Finite ∧ ∀ k ∉ K, ∃ B : Set ℚ, B.Finite ∧ ∀ ε ∉ B, ∀ r t : ℚ,
    0 < r → r < 1 → 0 ≤ t → t ≤ 1 →
    dpt (D1 + ε) (D2 + k * ε) e r = dpt (D1 + ε) (D2 + k * ε) h t → False

/-- **Collinear pair.**  If `e, h` are disjoint and collinear (`zl` of both cross forms), their drawn meetings at
    interior parameters are excluded off a single value of `ε`, for every `k`.  If `δh₂ = 0`, there is no
    meeting at all (the equations force `δh = 0`). -/
theorem pairGood_coll (e h : Edge) (D1 D2 : ℚ) (hpo : PairOK e h) (hne1 : e.1 ≠ e.2) (hne2 : h.1 ≠ h.2)
    (hA : zl (e.2 - e.1) (h.2 - h.1)) (hB : zl (h.1 - e.1) (h.2 - h.1)) : PairGood e h D1 D2 := by
  by_cases h2 : h.2 2 - h.1 2 = 0
  · refine ⟨∅, Set.finite_empty, fun k _ => ⟨∅, Set.finite_empty, fun ε _ r t hr0 hr1 ht0 ht1 hm => ?_⟩⟩
    obtain ⟨K0, K1, _⟩ := pair_cross (D1 + ε) (D2 + k * ε) e h hpo hne1 hA hB r t hr0 hr1 ht0 ht1 hm
    have d0 : h.2 0 - h.1 0 = 0 := by linear_combination K1 - (D1 + ε) * h2
    have d1 : h.2 1 - h.1 1 = 0 := by linear_combination K0 - (D2 + k * ε) * h2
    apply hne2
    funext i
    fin_cases i
    · show h.1 0 = h.2 0
      linarith
    · show h.1 1 = h.2 1
      linarith
    · show h.1 2 = h.2 2
      linarith
  · refine ⟨∅, Set.finite_empty, fun k _ => ⟨{-((h.2 0 - h.1 0) / (h.2 2 - h.1 2)) - D1},
      Set.finite_singleton _, fun ε hε r t hr0 hr1 ht0 ht1 hm => ?_⟩⟩
    obtain ⟨_, K1, _⟩ := pair_cross (D1 + ε) (D2 + k * ε) e h hpo hne1 hA hB r t hr0 hr1 ht0 ht1 hm
    apply hε
    rw [Set.mem_singleton_iff]
    have key : ε + D1 = -((h.2 0 - h.1 0) / (h.2 2 - h.1 2)) := by
      field_simp
      linear_combination K1
    linear_combination key

/-- a good pair gives a good triple, on the side of the first partner -/
theorem tripGood_of_pair_left (e f g : Edge) (D1 D2 : ℚ) (hP : PairGood e f D1 D2) :
    TripGood e f g D1 D2 := by
  obtain ⟨K, hK, h⟩ := hP
  refine ⟨K, hK, fun k hk => ?_⟩
  obtain ⟨B, hB, hB'⟩ := h k hk
  exact ⟨B, hB, fun ε hε r t t' hr0 hr1 ht0 ht1 _ _ hf _ => hB' ε hε r t hr0 hr1 ht0.le ht1.le hf⟩

/-- a good pair gives a good triple, on the side of the second partner -/
theorem tripGood_of_pair_right (e f g : Edge) (D1 D2 : ℚ) (hP : PairGood e g D1 D2) :
    TripGood e f g D1 D2 := by
  obtain ⟨K, hK, h⟩ := hP
  refine ⟨K, hK, fun k hk => ?_⟩
  obtain ⟨B, hB, hB'⟩ := h k hk
  exact ⟨B, hB, fun ε hε r t t' hr0 hr1 _ _ ht0' ht1' _ hg => hB' ε hε r t' hr0 hr1 ht0'.le ht1'.le hg⟩

/-- the third (conic) alternative of `Resid`: the cases that are not collinear pairs -/
def ResidIII (e f g : Edge) : Prop :=
  (tripQ e f g).1 = 0 ∧ (tripQ e f g).2.1 = 0 ∧ (tripQ e f g).2.2.1 = 0 ∧
    (tripQ e f g).2.2.2.1 = 0 ∧ (tripQ e f g).2.2.2.2.1 = 0 ∧ (tripQ e f g).2.2.2.2.2 = 0 ∧
    ¬ zl (e.2 - e.1) (f.2 - f.1) ∧ ¬ zl (f.1 - e.1) (f.2 - f.1) ∧
    ¬ zl (e.2 - e.1) (g.2 - g.1) ∧ ¬ zl (g.1 - e.1) (g.2 - g.1)


/-- **Residual triples other than (iii) are good.**  The first two alternatives of `Resid` are collinear pairs. -/
theorem triple_good_of_resid (L : List Pt) (hSL : Simple L) (e f g : Edge) (he : e ∈ edges L)
    (hf : f ∈ edges L) (hg : g ∈ edges L) (hef : e ≠ f) (heg : e ≠ g) (D1 D2 : ℚ) (hR : Resid e f g)
    (hIII : ResidIII e f g → TripGood e f g D1 D2) : TripGood e f g D1 D2 := by
  rcases hR with h | h | h
  · exact tripGood_of_pair_left e f g D1 D2
      (pairGood_coll e f D1 D2 (hSL.2.2 e he f hf hef) (edge_ne hSL he) (edge_ne hSL hf) h.1 h.2)
  · exact tripGood_of_pair_right e f g D1 D2
      (pairGood_coll e g D1 D2 (hSL.2.2 e he g hg heg) (edge_ne hSL he) (edge_ne hSL hg) h.1 h.2)
  · exact hIII h

/-- **No triple points off a finite set, given only the conic case (iii).**  The hypothesis `hIII` is exactly
    the residual conic case `ResidIII`: every such triple (with the membership and nonadjacency conditions)
    is good.  Everything else is proved. -/
theorem noTriple_line_iii (Ls : List (List Pt)) (hS : ∀ L ∈ Ls, Simple L) (D1 D2 : ℚ)
    (hIII : ∀ x : Edge × Edge × Edge,
      ((∃ L ∈ Ls, x.1 ∈ edges L ∧ x.2.1 ∈ edges L ∧ x.2.2 ∈ edges L) ∧ x.2.1 ≠ x.2.2 ∧
        nonAdj x.1 x.2.1 = true ∧ nonAdj x.1 x.2.2 = true) →
      ResidIII x.1 x.2.1 x.2.2 → TripGood x.1 x.2.1 x.2.2 D1 D2) :
    ∃ K : Set ℚ, K.Finite ∧ ∀ L ∈ Ls, ∀ k ∉ K, ∃ B : Finset ℚ, ∀ ε : ℚ, ε ∉ B →
      NoTriple (D1 + ε) (D2 + k * ε) (edges L) := by
  apply noTriple_line_cond Ls D1 D2
  rintro ⟨e, f, g⟩ hQ hR
  obtain ⟨⟨L, hL, he, hf, hg⟩, hfg, hn1, hn2⟩ := hQ
  exact triple_good_of_resid L (hS L hL) e f g he hf hg (nonAdj_ne hn1) (nonAdj_ne hn2) D1 D2 hR
    (fun h => hIII (e, f, g) ⟨⟨L, hL, he, hf, hg⟩, hfg, hn1, hn2⟩ h)

end Lean42
