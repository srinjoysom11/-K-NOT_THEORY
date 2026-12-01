/-
  Lean42.DiagramSpec -- what a successful `Len52.diagram` says.  Step M2c-ii of TOPHYP_PLAN.md.

  From `diagram D w = some cs` we need: every crossing has positive denominators (`PosDen`), and no two passages
  are at the same position of the walk (`DistinctPos`); then `codeOf cs` is a Gauss code to which `FoxBridge`
  applies.  This file proves the first part; the second needs the crossing point as a rational point.
-/
import Lean42.DiagramLoops

namespace Lean42
open Len52

/-- the data of a crossing returned by `examine` -/
theorem examine_crossing {i j : ℕ} {p1 p2 q1 q2 : P2} {h1 h2 g1 g2 : Int} {c : Crossing}
    (h : examine i j p1 p2 q1 q2 h1 h2 g1 g2 = PairRes.crossing c) :
    ∃ tn un den : ℤ, 0 < den ∧ 0 < tn ∧ tn < den ∧ 0 < un ∧ un < den ∧
      (tn : ℚ) / den = (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1)) ∧
      (un : ℚ) / den = (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1)) ∧
      c.X = p1.a * den + tn * (sub2 p2 p1).a ∧ c.Y = p1.b * den + tn * (sub2 p2 p1).b ∧ c.den = den ∧
      ((c.under = ⟨i, tn, den⟩ ∧ c.over = ⟨j, un, den⟩ ∧ h1 * den + tn * (h2 - h1) < g1 * den + un * (g2 - g1)) ∨
        (c.under = ⟨j, un, den⟩ ∧ c.over = ⟨i, tn, den⟩ ∧ g1 * den + un * (g2 - g1) < h1 * den + tn * (h2 - h1))) ∧
      cross2 (sub2 p2 p1) (sub2 q2 q1) ≠ 0 := by
  unfold examine at h
  simp only at h
  split_ifs at h with h0 hs hbad1 hbad2 hbad3 hlt <;> simp only [PairRes.crossing.injEq] at h
  all_goals
    subst h
    generalize cross2 (sub2 q1 p1) (sub2 q2 q1) = A at *
    generalize cross2 (sub2 q1 p1) (sub2 p2 p1) = B at *
    generalize hC : cross2 (sub2 p2 p1) (sub2 q2 q1) = C at *
    have hC0 : (C : ℚ) ≠ 0 := by exact_mod_cast h0
    first
      | refine ⟨A * 1, B * 1, C * 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, h0⟩
      | refine ⟨A * -1, B * -1, C * -1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, h0⟩
    all_goals first
      | omega
      | exact Or.inl ⟨rfl, rfl, by omega⟩
      | exact Or.inr ⟨rfl, rfl, by omega⟩
      | (push_cast; field_simp)

/-- a successful diagram comes from a successful scan -/
theorem scan_of_diagram {D : V3} {w : List Nat} {cs : List Crossing} (h : diagram D w = some cs) :
    scan (edgeData D w) (nonAdjPairs (edgeData D w).length) [] = some cs := by
  rw [diagram_eq] at h
  by_cases h1 : D.x = 0 ∨ D.y = 0 ∨ D.z = 0
  · rw [if_pos h1] at h; simp at h
  · rw [if_neg h1] at h
    by_cases h2 : ∃ a ∈ List.range (edgeData D w).length, adjBad (edgeData D w) a
    · rw [if_pos h2] at h; simp at h
    · rw [if_neg h2] at h; exact h

theorem posDen_of_scan {ed : List (P2 × P2 × Int × Int)} {pairs : List (ℕ × ℕ)} {cs : List Crossing}
    (h : scan ed pairs [] = some cs) : PosDen cs := by
  intro c hc
  obtain ⟨_, h2, _, _, _⟩ := scan_spec ed pairs [] cs h
  rcases h2 c hc with h | ⟨a, _, ha⟩
  · simp at h
  · obtain ⟨tn, un, den, hden, _, _, _, _, _, _, _, _, _, hc', _⟩ := examine_crossing (c := c) ha
    rcases hc' with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> exact ⟨hden, hden⟩

theorem posDen_of_diagram {D : V3} {w : List Nat} {cs : List Crossing} (h : diagram D w = some cs) :
    PosDen cs := posDen_of_scan (scan_of_diagram h)

/-- the point at parameter `t` of the drawn edge from `p1` to `p2` -/
def lerp (p1 p2 : P2) (t : ℚ) : ℚ × ℚ := (p1.a + t * (p2.a - p1.a), p1.b + t * (p2.b - p1.b))

theorem lerp_identity (p1 p2 q1 q2 : P2) (hC : cross2 (sub2 p2 p1) (sub2 q2 q1) ≠ 0) :
    lerp p1 p2 ((cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1))) =
      lerp q1 q2 ((cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1))) := by
  have hC' : (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) ≠ 0 := by exact_mod_cast hC
  have k1 : (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) * (p2.a - p1.a) - (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) * (q2.a - q1.a)
      = (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) * (q1.a - p1.a) := by
    simp only [cross2, sub2]; push_cast; ring
  have k2 : (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) * (p2.b - p1.b) - (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) * (q2.b - q1.b)
      = (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) * (q1.b - p1.b) := by
    simp only [cross2, sub2]; push_cast; ring
  generalize (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) = A at *
  generalize (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) = B at *
  generalize (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) = C at *
  unfold lerp
  ext
  · simp only
    field_simp
    linear_combination k1
  · simp only
    field_simp
    linear_combination k2

/-- the drawn point of a position on an edge -/
def imgE (ed : List (P2 × P2 × Int × Int)) (p : EPt) : ℚ × ℚ :=
  lerp (ed.getD p.e d0).1 (ed.getD p.e d0).2.1 ((p.num : ℚ) / p.den)

theorem lerp_eq_of_X {p1 p2 : P2} {tn den X Y : ℤ} (hden : 0 < den)
    (hX : X = p1.a * den + tn * (sub2 p2 p1).a) (hY : Y = p1.b * den + tn * (sub2 p2 p1).b) :
    lerp p1 p2 ((tn : ℚ) / den) = ((X : ℚ) / den, (Y : ℚ) / den) := by
  have hd : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  unfold lerp
  ext
  · simp only [hX, sub2]; push_cast; field_simp
  · simp only [hY, sub2]; push_cast; field_simp

/-- both passages of a crossing are drawn at the crossing point -/
theorem pr_img {ed : List (P2 × P2 × Int × Int)} {i j : ℕ} {c : Crossing}
    (h : pr ed (i, j) = PairRes.crossing c) :
    imgE ed c.under = ((c.X : ℚ) / c.den, (c.Y : ℚ) / c.den) ∧
      imgE ed c.over = ((c.X : ℚ) / c.den, (c.Y : ℚ) / c.den) := by
  unfold pr at h
  obtain ⟨tn, un, den, hden, _, _, _, _, hA, hB, hX, hY, hcd, hcases, hC⟩ := examine_crossing h
  have hid := lerp_identity _ _ _ _ hC
  rw [← hA, ← hB] at hid
  have hP := lerp_eq_of_X hden hX hY
  rw [hcd] at *
  rcases hcases with ⟨hu, ho, _⟩ | ⟨hu, ho, _⟩
  · constructor
    · unfold imgE; rw [hu]; exact hP
    · unfold imgE; rw [ho]; simp only at hid ⊢; rw [← hid]; exact hP
  · constructor
    · unfold imgE; rw [hu]; simp only at hid ⊢; rw [← hid]; exact hP
    · unfold imgE; rw [ho]; exact hP

theorem nonAdjPairs_lt {n i j : ℕ} (h : (i, j) ∈ nonAdjPairs n) : i < j := by
  unfold nonAdjPairs at h
  obtain ⟨i', _, hmem⟩ := List.mem_flatMap.1 h
  obtain ⟨j', hj', hp⟩ := List.mem_map.1 hmem
  have h2 := (List.mem_filter.1 hj').2
  simp only [decide_eq_true_eq] at h2
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact h2.1

/-- facts about every crossing of a successful scan -/
theorem crossing_facts {ed : List (P2 × P2 × Int × Int)} {n : ℕ} {cs : List Crossing}
    (h : scan ed (nonAdjPairs n) [] = some cs) :
    ∀ c ∈ cs, imgE ed c.under = ((c.X : ℚ) / c.den, (c.Y : ℚ) / c.den) ∧
      imgE ed c.over = ((c.X : ℚ) / c.den, (c.Y : ℚ) / c.den) ∧ c.under.e ≠ c.over.e ∧ 0 < c.den := by
  intro c hc
  obtain ⟨_, h2, _, _, _⟩ := scan_spec ed (nonAdjPairs n) [] cs h
  rcases h2 c hc with h | ⟨⟨i, j⟩, hij, ha⟩
  · simp at h
  · have hlt := nonAdjPairs_lt hij
    obtain ⟨hu, ho⟩ := pr_img ha
    unfold pr at ha
    obtain ⟨tn, un, den, hden, _, _, _, _, _, _, _, _, hcd, hcases, _⟩ := examine_crossing ha
    refine ⟨hu, ho, ?_, by rw [hcd]; exact hden⟩
    rcases hcases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> simp <;> omega

theorem keyOf_inj_img (ed : List (P2 × P2 × Int × Int)) {p q : EPt} (h : keyOf p = keyOf q) :
    imgE ed p = imgE ed q := by
  unfold keyOf at h
  have h' := toLex_inj.1 h
  simp only [Prod.mk.injEq] at h'
  unfold imgE
  rw [h'.1, h'.2]

theorem samePoint_of_img {c d : Crossing} (hc : 0 < c.den) (hd : 0 < d.den)
    (h : ((c.X : ℚ) / c.den, (c.Y : ℚ) / c.den) = ((d.X : ℚ) / d.den, (d.Y : ℚ) / d.den)) :
    samePoint c d = true := by
  have hc' : (c.den : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : (d.den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [div_eq_div_iff hc' hd'] at h1 h2
  unfold samePoint
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem distinctPos_of_scan {ed : List (P2 × P2 × Int × Int)} {n : ℕ} {cs : List Crossing}
    (h : scan ed (nonAdjPairs n) [] = some cs) : DistinctPos cs := by
  have hf := crossing_facts h
  obtain ⟨_, _, _, h4, _⟩ := scan_spec ed (nonAdjPairs n) [] cs h
  have hpw : cs.Pairwise (fun c d => ¬ samePoint d c = true) := h4 (by simp)
  have hmemz : ∀ a ∈ cs.zipIdx, a.1 ∈ cs := by
    intro a ha
    have : a.1 ∈ cs.zipIdx.map Prod.fst := List.mem_map_of_mem ha
    rwa [List.zipIdx_map_fst] at this
  unfold DistinctPos
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  unfold passages
  rw [List.pairwise_flatMap]
  constructor
  · intro a ha
    obtain ⟨_, _, hne, _⟩ := hf a.1 (hmemz a ha)
    rw [List.pairwise_pair]
    intro hk
    apply hne
    have := toLex_inj.1 hk
    simpa [keyOf] using congrArg Prod.fst this
  · have hpz : cs.zipIdx.Pairwise (fun a b => ¬ samePoint b.1 a.1 = true) := by
      have := hpw
      rw [← List.zipIdx_map_fst 0 cs, List.pairwise_map] at this
      exact this
    refine hpz.imp_of_mem ?_
    intro a b ha hb hab x hx y hy hk
    obtain ⟨hu1, ho1, _, hd1⟩ := hf a.1 (hmemz a ha)
    obtain ⟨hu2, ho2, _, hd2⟩ := hf b.1 (hmemz b hb)
    have himg := keyOf_inj_img ed hk
    apply hab
    apply samePoint_of_img hd2 hd1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp only at himg; rw [hu1, hu2] at himg; exact himg.symm
    · simp only at himg; rw [hu1, ho2] at himg; exact himg.symm
    · simp only at himg; rw [ho1, hu2] at himg; exact himg.symm
    · simp only at himg; rw [ho1, ho2] at himg; exact himg.symm

theorem distinctPos_of_diagram {D : V3} {w : List Nat} {cs : List Crossing} (h : diagram D w = some cs) :
    DistinctPos cs := distinctPos_of_scan (scan_of_diagram h)

/-- **A count above 7 gives a non-trivial colouring in the sense of `Len52`.** -/
theorem hasNontrivialColoring_of_colG {D : V3} {w : List Nat} {cs : List Crossing}
    (h : diagram D w = some cs) (h7 : 7 < colG R7 (codeOf cs)) : HasNontrivialColoring D w :=
  ⟨cs, h, foxNonconst_of_colG (posDen_of_diagram h) (distinctPos_of_diagram h) h7⟩

/-- the crossing found at a pair of edges, if any -/
def crossOf (ed : List (P2 × P2 × Int × Int)) (a : ℕ × ℕ) : Option Crossing :=
  match pr ed a with
  | PairRes.crossing c => some c
  | _ => none

/-- **A successful scan returns exactly the crossings of the pairs, in the order of the pairs.** -/
theorem scan_eq_filterMap (ed : List (P2 × P2 × Int × Int)) :
    ∀ (pairs : List (ℕ × ℕ)) (acc cs : List Crossing), scan ed pairs acc = some cs →
      cs = acc ++ pairs.filterMap (crossOf ed)
  | [], acc, cs, h => by simp [scan] at h; simp [h]
  | a :: rest, acc, cs, h => by
    cases hp : pr ed a with
    | none =>
      simp only [scan, hp] at h
      rw [scan_eq_filterMap ed rest acc cs h]
      simp [crossOf, hp]
    | bad => simp [scan, hp] at h
    | crossing c0 =>
      by_cases hc0 : acc.any (samePoint c0) = true
      · simp [scan, hp, hc0] at h
      · simp only [scan, hp, hc0, if_false] at h
        rw [scan_eq_filterMap ed rest (acc ++ [c0]) cs h]
        simp [crossOf, hp]

end Lean42
