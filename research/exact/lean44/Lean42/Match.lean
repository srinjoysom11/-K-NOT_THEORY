/-
  Lean42.Match -- the Gauss code of `Len52.diagram` is the Gauss code of `PolyGauss`.  Step M2c-iii of TOPHYP_PLAN.md.

  Both lists are written as lists of events with a key (edge number, parameter on the edge) in the order of the key:
  `gevs` lists, edge by edge, the events sorted along the edge; `codeOf` lists the passages sorted by the key.  Two
  strictly sorted lists with the same elements are equal; the elements are compared through the pair lemmas of
  `PairBridge.lean`.
-/
import Lean42.ListBridge

namespace Lean42
open Len52

/-- forget the sign of an event -/
def GEv.noPos {ν : Type} (e : GEv ν) : GEv ν := ⟨e.cid, e.over, true⟩

/-- the key of an event on edge `i` at parameter `s` -/
def keyI (i : ℕ) (s : ℚ) : Lex (ℕ × ℚ) := toLex (i, s)

/-- the event of edge `i` coming from edge `j`, with its key -/
def entryK (a b : ℚ) (es : List Edge) (i j : ℕ) : Option (Lex (ℕ × ℚ) × GEv CName) :=
  if nonAdj (es.getD i (0, 0)) (es.getD j (0, 0)) then
    (evFrom a b (es.getD i (0, 0)) (es.getD j (0, 0))).map fun p => (keyI i p.1, p.2.noPos)
  else none

/-- all events with keys, unsorted -/
def Uu (a b : ℚ) (es : List Edge) : List (Lex (ℕ × ℚ) × GEv CName) :=
  (List.range es.length).flatMap fun i => (List.range es.length).filterMap fun j => entryK a b es i j

/-- all events with keys, sorted along each edge as in `gevs` -/
def Usort (a b : ℚ) (es : List Edge) : List (Lex (ℕ × ℚ) × GEv CName) :=
  (List.range es.length).flatMap fun i =>
    (sortPar (evOn a b es (es.getD i (0, 0)))).map fun p => (keyI i p.1, p.2.noPos)

theorem evOn_index (a b : ℚ) (es : List Edge) (e : Edge) :
    evOn a b es e = (List.range es.length).filterMap
      (fun j => if nonAdj e (es.getD j (0, 0)) then evFrom a b e (es.getD j (0, 0)) else none) := by
  unfold evOn
  rw [filterMap_index es (0, 0)]

theorem gevs_noPos (a b : ℚ) (es : List Edge) :
    (gevs a b es).map GEv.noPos = (Usort a b es).map Prod.snd := by
  unfold gevs Usort
  rw [flatMap_index es (0, 0)]
  rw [List.map_flatMap, List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem usort_perm (a b : ℚ) (es : List Edge) : (Usort a b es).Perm (Uu a b es) := by
  unfold Usort Uu
  apply List.Perm.flatMap_left
  intro i _
  refine (((sortPar_perm _).map _)).trans ?_
  rw [evOn_index, List.map_filterMap]
  apply List.Perm.of_eq
  congr 1
  funext j
  simp only [entryK, Function.comp_apply]
  split_ifs <;> simp

/-! ## One pair of edges of a word -/

theorem xing_none_swap (a b : ℚ) (e e' : Edge) (h : xing a b e e' = none) : xing a b e' e = none := by
  rw [xing_unfold] at h ⊢
  by_cases h0 : (pd a b e' e).2.2.1 = 0
  · rw [if_pos h0]
  · have h0' : (pd a b e e').2.2.1 ≠ 0 := by
      intro hh; apply h0; rw [pd_den_swap, hh]; simp
    rw [if_neg h0']  at h
    rw [if_neg h0, prms_swap a b e e' h0']
    simp only
    by_cases hc : 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 ∧ 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1
    · exfalso
      have hc' : 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1 ∧ 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 :=
        ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩
      rw [if_pos hc'] at h
      split_ifs at h
    · rw [if_neg hc]

variable {D : V3} {w : List ℕ}

/-- for `i, j` in range, the polygon quantities of the pair -/
theorem pair_none (hz : 0 < D.z) {i j : ℕ} (hi : i < (vset w).length) (hj : j < (vset w).length)
    (h : pr (edgeData D w) (i, j) = PairRes.none) :
    xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD i (0, 0))
        ((edges ((vset w).map ptOf)).getD j (0, 0)) = none ∧
      xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD j (0, 0))
        ((edges ((vset w).map ptOf)).getD i (0, 0)) = none := by
  rw [pr_examine D w i j hi hj] at h
  rw [edges_getD _ i hi, edges_getD _ j hj]
  have := xing_none_of_examine D _ _ _ _ hz i j h
  exact ⟨this, xing_none_swap _ _ _ _ this⟩

theorem pair_crossing (hz : 0 < D.z) {i j : ℕ} (hi : i < (vset w).length) (hj : j < (vset w).length)
    {c : Crossing} (h : pr (edgeData D w) (i, j) = PairRes.crossing c) :
    ∃ (x y : Xing) (tn un den : ℤ), 0 < den ∧
      xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD i (0, 0))
        ((edges ((vset w).map ptOf)).getD j (0, 0)) = some x ∧
      xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD j (0, 0))
        ((edges ((vset w).map ptOf)).getD i (0, 0)) = some y ∧
      x.s = (tn : ℚ) / den ∧ x.t = (un : ℚ) / den ∧ y.s = (un : ℚ) / den ∧ y.t = (tn : ℚ) / den ∧
      y.eOver = !x.eOver ∧
      ((c.under = ⟨i, tn, den⟩ ∧ c.over = ⟨j, un, den⟩ ∧ x.eOver = false) ∨
        (c.under = ⟨j, un, den⟩ ∧ c.over = ⟨i, tn, den⟩ ∧ x.eOver = true)) := by
  rw [pr_examine D w i j hi hj] at h
  rw [edges_getD _ i hi, edges_getD _ j hj]
  obtain ⟨x, tn, un, den, hx, hden, hs, ht, hcases, hne⟩ := xing_some_of_examine D _ _ _ _ hz i j h
  obtain ⟨y, hy, hys, hyt, hyo⟩ := xing_swap _ _ _ _ x hx hne
  exact ⟨x, y, tn, un, den, hden, hx, hy, hs, ht, by rw [hys, ht], by rw [hyt, hs], hyo, hcases⟩

/-! ## The passages as keyed events -/

/-- the name `(over edge, under edge)` of crossing number `k` -/
def tauC (es : List Edge) (cs : List Crossing) (k : ℕ) : CName :=
  match cs[k]? with
  | some c => (es.getD c.over.e (0, 0), es.getD c.under.e (0, 0))
  | none => ((0, 0), (0, 0))

/-- the passages as keyed events of `PolyGauss`, unsorted -/
def Vu (es : List Edge) (cs : List Crossing) : List (Lex (ℕ × ℚ) × GEv CName) :=
  (passages cs).map fun p => (keyOf p.1, ⟨tauC es cs p.2.cid, p.2.over, true⟩)

/-- the passages as keyed events, sorted -/
def Vv (es : List Edge) (cs : List Crossing) : List (Lex (ℕ × ℚ) × GEv CName) :=
  (sortedP cs).map fun p => (keyOf p.1, ⟨tauC es cs p.2.cid, p.2.over, true⟩)

theorem vv_perm (es : List Edge) (cs : List Crossing) : (Vv es cs).Perm (Vu es cs) :=
  (sortedP_perm cs).map _

theorem keyI_eq (i : ℕ) (s : ℚ) : keyI i s = toLex (i, s) := rfl

theorem keyOf_mk (i : ℕ) (tn den : ℤ) : keyOf ⟨i, tn, den⟩ = keyI i ((tn : ℚ) / den) := rfl

/-- the facts about the crossings of a successful diagram that the matching uses -/
theorem cs_facts (hz : 0 < D.z) {cs : List Crossing} (h : diagram D w = some cs) :
    cs = (nonAdjPairs (edgeData D w).length).filterMap (crossOf (edgeData D w)) ∧
      (∀ a ∈ nonAdjPairs (edgeData D w).length, pr (edgeData D w) a ≠ PairRes.bad) := by
  have hs := scan_of_diagram h
  refine ⟨by simpa using scan_eq_filterMap _ _ _ _ hs, ?_⟩
  exact (scan_spec _ _ _ _ hs).1

theorem nonAdjPairs_snd_lt {n i j : ℕ} (h : (i, j) ∈ nonAdjPairs n) : j < n := by
  unfold nonAdjPairs at h
  obtain ⟨i', _, hmem⟩ := List.mem_flatMap.1 h
  obtain ⟨j', hj', hp⟩ := List.mem_map.1 hmem
  have h2 := (List.mem_filter.1 hj').1
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  simpa using h2

/-- a pair of `nonAdjPairs` is a pair of non-adjacent edges, in both orders -/
theorem pair_nonAdj {vs : List V3} (hnd : vs.Nodup) {i j : ℕ} (h : (i, j) ∈ nonAdjPairs vs.length) :
    i < j ∧ j < vs.length ∧
      nonAdj ((edges (vs.map ptOf)).getD i (0, 0)) ((edges (vs.map ptOf)).getD j (0, 0)) = true ∧
      nonAdj ((edges (vs.map ptOf)).getD j (0, 0)) ((edges (vs.map ptOf)).getD i (0, 0)) = true := by
  have hij := nonAdjPairs_lt h
  have hj := nonAdjPairs_snd_lt h
  have hi : i < vs.length := by omega
  obtain ⟨h1, h2⟩ := (mem_nonAdjPairs_iff hij hj).1 h
  refine ⟨hij, hj, (nonAdj_iff vs hnd hi hj).2 ⟨by omega, h1, h2⟩, (nonAdj_iff vs hnd hj hi).2 ⟨by omega, h2, h1⟩⟩

/-- conversely, two non-adjacent edges `i, j` give a pair of `nonAdjPairs` (in the order of the indices) -/
theorem nonAdj_pair {vs : List V3} (hnd : vs.Nodup) {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length)
    (h : nonAdj ((edges (vs.map ptOf)).getD i (0, 0)) ((edges (vs.map ptOf)).getD j (0, 0)) = true) :
    (i < j ∧ (i, j) ∈ nonAdjPairs vs.length) ∨ (j < i ∧ (j, i) ∈ nonAdjPairs vs.length) := by
  obtain ⟨h0, h1, h2⟩ := (nonAdj_iff vs hnd hi hj).1 h
  rcases Nat.lt_or_gt_of_ne h0 with hlt | hgt
  · exact Or.inl ⟨hlt, (mem_nonAdjPairs_iff hlt hj).2 ⟨h1, h2⟩⟩
  · exact Or.inr ⟨hgt, (mem_nonAdjPairs_iff hgt hi).2 ⟨h2, h1⟩⟩

theorem entryK_of_xing (a b : ℚ) (es : List Edge) (i j : ℕ)
    (hna : nonAdj (es.getD i (0, 0)) (es.getD j (0, 0)) = true) (xx : Xing)
    (hx : xing a b (es.getD i (0, 0)) (es.getD j (0, 0)) = some xx) :
    entryK a b es i j = some (keyI i xx.s,
      ⟨if xx.eOver then (es.getD i (0, 0), es.getD j (0, 0)) else (es.getD j (0, 0), es.getD i (0, 0)),
        xx.eOver, true⟩) := by
  unfold entryK evFrom
  rw [if_pos hna, hx]
  rfl

theorem xing_of_entryK (a b : ℚ) (es : List Edge) (i j : ℕ) (x : Lex (ℕ × ℚ) × GEv CName)
    (h : entryK a b es i j = some x) :
    nonAdj (es.getD i (0, 0)) (es.getD j (0, 0)) = true ∧ ∃ xx : Xing,
      xing a b (es.getD i (0, 0)) (es.getD j (0, 0)) = some xx ∧
      x = (keyI i xx.s, ⟨if xx.eOver then (es.getD i (0, 0), es.getD j (0, 0))
          else (es.getD j (0, 0), es.getD i (0, 0)), xx.eOver, true⟩) := by
  unfold entryK at h
  by_cases hna : nonAdj (es.getD i (0, 0)) (es.getD j (0, 0)) = true
  · rw [if_pos hna] at h
    refine ⟨hna, ?_⟩
    unfold evFrom at h
    cases hx : xing a b (es.getD i (0, 0)) (es.getD j (0, 0)) with
    | none => rw [hx] at h; simp at h
    | some xx =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨xx, rfl, h.symm⟩
  · rw [if_neg hna] at h; simp at h

theorem mem_uu {a b : ℚ} {es : List Edge} {i j : ℕ} (hi : i < es.length) (hj : j < es.length)
    {x : Lex (ℕ × ℚ) × GEv CName} (h : entryK a b es i j = some x) : x ∈ Uu a b es := by
  unfold Uu
  rw [List.mem_flatMap]
  exact ⟨i, List.mem_range.2 hi, List.mem_filterMap.2 ⟨j, List.mem_range.2 hj, h⟩⟩

theorem uu_mem {a b : ℚ} {es : List Edge} {x : Lex (ℕ × ℚ) × GEv CName} (h : x ∈ Uu a b es) :
    ∃ i j, i < es.length ∧ j < es.length ∧ entryK a b es i j = some x := by
  unfold Uu at h
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 h
  obtain ⟨j, hj, hx⟩ := List.mem_filterMap.1 hm
  exact ⟨i, j, List.mem_range.1 hi, List.mem_range.1 hj, hx⟩

theorem crossOf_eq {ed : List (P2 × P2 × Int × Int)} {a : ℕ × ℕ} {c : Crossing}
    (h : crossOf ed a = some c) : pr ed a = PairRes.crossing c := by
  unfold crossOf at h
  cases hp : pr ed a with
  | none => rw [hp] at h; simp at h
  | bad => rw [hp] at h; simp at h
  | crossing c' => rw [hp] at h; simp at h; rw [h]

/-- **Every passage of the diagram is an event of `PolyGauss`.** -/
theorem vu_sub_uu (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs) :
    ∀ x ∈ Vu (edges ((vset w).map ptOf)) cs, x ∈ Uu (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf)) := by
  intro x hx
  unfold Vu at hx
  obtain ⟨⟨pt, ev⟩, hmem, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, hk, hcase⟩ := (mem_passages cs _).1 hmem
  obtain ⟨hcs, hnb⟩ := cs_facts hz h
  have hc0mem : cs[k] ∈ cs := List.getElem_mem hk
  have hm : cs[k] ∈ (nonAdjPairs (edgeData D w).length).filterMap (crossOf (edgeData D w)) := by
    rw [← hcs]; exact hc0mem
  obtain ⟨⟨i, j⟩, hp, hcr⟩ := List.mem_filterMap.1 hm
  rw [length_edgeData] at hp
  have hpr := crossOf_eq hcr
  obtain ⟨hij, hjn, hna1, hna2⟩ := pair_nonAdj hnd hp
  have hin : i < (vset w).length := by omega
  obtain ⟨xx, yy, tn, un, den, hden, hx1, hy1, hs, ht, hys, hyt, hyo, hcases2⟩ := pair_crossing hz hin hjn hpr
  have hlen : (edges ((vset w).map ptOf)).length = (vset w).length := length_edges_map _
  have htau : tauC (edges ((vset w).map ptOf)) cs k =
      ((edges ((vset w).map ptOf)).getD cs[k].over.e (0, 0), (edges ((vset w).map ptOf)).getD cs[k].under.e (0, 0)) := by
    simp [tauC, List.getElem?_eq_getElem hk]
  have e1 := entryK_of_xing (dA D.x D.z) (dA D.y D.z) _ i j hna1 xx hx1
  have e2 := entryK_of_xing (dA D.x D.z) (dA D.y D.z) _ j i hna2 yy hy1
  simp only [Prod.mk.injEq] at hcase
  rcases hcase with ⟨hpt, hev⟩ | ⟨hpt, hev⟩ <;> rcases hcases2 with ⟨hu, ho, hxo⟩ | ⟨hu, ho, hxo⟩
  · -- under, under on edge i
    refine mem_uu (i := i) (j := j) (by omega) (by omega) ?_
    rw [e1, hpt, hev, htau, hu, ho, hxo]
    simp [keyOf_mk, hs]
  · -- under, under on edge j
    refine mem_uu (i := j) (j := i) (by omega) (by omega) ?_
    rw [e2, hpt, hev, htau, hu, ho, hyo, hxo]
    simp [keyOf_mk, hys]
  · -- over, over on edge j
    refine mem_uu (i := j) (j := i) (by omega) (by omega) ?_
    rw [e2, hpt, hev, htau, hu, ho, hyo, hxo]
    simp [keyOf_mk, hys]
  · -- over, over on edge i
    refine mem_uu (i := i) (j := j) (by omega) (by omega) ?_
    rw [e1, hpt, hev, htau, hu, ho, hxo]
    simp [keyOf_mk, hs]

theorem mem_vu_of {es : List Edge} {cs : List Crossing} {k : ℕ} (hk : k < cs.length) {pt : EPt} {ev : GEv ℕ}
    (hmem : (pt, ev) ∈ passages cs) :
    (keyOf pt, (⟨tauC es cs ev.cid, ev.over, true⟩ : GEv CName)) ∈ Vu es cs := by
  unfold Vu
  exact List.mem_map.2 ⟨(pt, ev), hmem, rfl⟩

/-- **Every event of `PolyGauss` is a passage of the diagram.** -/
theorem uu_sub_vu (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs) :
    ∀ x ∈ Uu (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf)), x ∈ Vu (edges ((vset w).map ptOf)) cs := by
  intro x hx
  obtain ⟨i, j, hi, hj, hent⟩ := uu_mem hx
  have hlen : (edges ((vset w).map ptOf)).length = (vset w).length := length_edges_map _
  rw [hlen] at hi hj
  obtain ⟨hna, xx, hxx, hxeq⟩ := xing_of_entryK _ _ _ i j x hent
  obtain ⟨hcs, hnb⟩ := cs_facts hz h
  -- the crossing of the pair and its position in `cs`
  have key : ∀ i' j' : ℕ, (i', j') ∈ nonAdjPairs (vset w).length →
      (xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD i' (0, 0))
          ((edges ((vset w).map ptOf)).getD j' (0, 0)) ≠ none ∨
        xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD j' (0, 0))
          ((edges ((vset w).map ptOf)).getD i' (0, 0)) ≠ none) →
      ∃ c0 : Crossing, ∃ k, ∃ hk : k < cs.length, cs[k] = c0 ∧ pr (edgeData D w) (i', j') = PairRes.crossing c0 := by
    intro i' j' hp hne
    obtain ⟨hij, hjn, hn1, hn2⟩ := pair_nonAdj hnd hp
    have hin : i' < (vset w).length := by omega
    have hp' := hp
    rw [← length_edgeData D w] at hp'
    cases hpr : pr (edgeData D w) (i', j') with
    | none =>
      exfalso
      obtain ⟨h1, h2⟩ := pair_none hz hin hjn hpr
      rcases hne with hne | hne
      · exact hne h1
      · exact hne h2
    | bad => exact absurd hpr (hnb _ hp')
    | crossing c0 =>
      have hm : c0 ∈ cs := by
        rw [hcs]
        exact List.mem_filterMap.2 ⟨(i', j'), hp', by simp [crossOf, hpr]⟩
      obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.1 hm
      exact ⟨c0, k, hk, hkc, rfl⟩
  have e0 : x = (keyI i xx.s, ⟨if xx.eOver then ((edges ((vset w).map ptOf)).getD i (0, 0),
      (edges ((vset w).map ptOf)).getD j (0, 0)) else ((edges ((vset w).map ptOf)).getD j (0, 0),
      (edges ((vset w).map ptOf)).getD i (0, 0)), xx.eOver, true⟩) := hxeq
  rcases nonAdj_pair hnd hi hj hna with ⟨hij, hp⟩ | ⟨hji, hp⟩
  · obtain ⟨c0, k, hk, hkc, hpr⟩ := key i j hp (Or.inl (by rw [hxx]; simp))
    have hjn := hj
    have hin := hi
    obtain ⟨x1, y1, tn, un, den, hden, hx1, hy1, hs, ht, hys, hyt, hyo, hcases⟩ := pair_crossing hz hin hjn hpr
    rw [hxx] at hx1
    have hxx1 : x1 = xx := (Option.some.inj hx1).symm
    subst hxx1
    have htau : tauC (edges ((vset w).map ptOf)) cs k =
        ((edges ((vset w).map ptOf)).getD c0.over.e (0, 0), (edges ((vset w).map ptOf)).getD c0.under.e (0, 0)) := by
      simp [tauC, List.getElem?_eq_getElem hk, hkc]
    rcases hcases with ⟨hu, ho, hxo⟩ | ⟨hu, ho, hxo⟩
    · -- the edge `i` is under: the passage is the under-passage of `c0`
      have hmem : (c0.under, (⟨k, false, true⟩ : GEv ℕ)) ∈ passages cs :=
        (mem_passages cs _).2 ⟨k, hk, Or.inl (by rw [hkc])⟩
      have := mem_vu_of (es := edges ((vset w).map ptOf)) hk hmem
      convert this using 2
      · rw [e0, hu, keyOf_mk, hs]
      · rw [e0, htau, ho, hu, hxo]; simp
    · have hmem : (c0.over, (⟨k, true, true⟩ : GEv ℕ)) ∈ passages cs :=
        (mem_passages cs _).2 ⟨k, hk, Or.inr (by rw [hkc])⟩
      have := mem_vu_of (es := edges ((vset w).map ptOf)) hk hmem
      convert this using 2
      · rw [e0, ho, keyOf_mk, hs]
      · rw [e0, htau, ho, hu, hxo]; simp
  · obtain ⟨c0, k, hk, hkc, hpr⟩ := key j i hp (Or.inr (by rw [hxx]; simp))
    have hin := hi
    have hjn := hj
    obtain ⟨x1, y1, tn, un, den, hden, hx1, hy1, hs, ht, hys, hyt, hyo, hcases⟩ :=
      pair_crossing hz hj hi hpr
    rw [hxx] at hy1
    have hyy1 : y1 = xx := (Option.some.inj hy1).symm
    subst hyy1
    have htau : tauC (edges ((vset w).map ptOf)) cs k =
        ((edges ((vset w).map ptOf)).getD c0.over.e (0, 0), (edges ((vset w).map ptOf)).getD c0.under.e (0, 0)) := by
      simp [tauC, List.getElem?_eq_getElem hk, hkc]
    rcases hcases with ⟨hu, ho, hxo⟩ | ⟨hu, ho, hxo⟩
    · -- the edge `j` (first of the pair) is under, so the edge `i` is over
      have hmem : (c0.over, (⟨k, true, true⟩ : GEv ℕ)) ∈ passages cs :=
        (mem_passages cs _).2 ⟨k, hk, Or.inr (by rw [hkc])⟩
      have := mem_vu_of (es := edges ((vset w).map ptOf)) hk hmem
      convert this using 2
      · rw [e0, ho, keyOf_mk, hys]
      · rw [e0, htau, ho, hu, hyo, hxo]; simp
    · have hmem : (c0.under, (⟨k, false, true⟩ : GEv ℕ)) ∈ passages cs :=
        (mem_passages cs _).2 ⟨k, hk, Or.inl (by rw [hkc])⟩
      have := mem_vu_of (es := edges ((vset w).map ptOf)) hk hmem
      convert this using 2
      · rw [e0, hu, keyOf_mk, hys]
      · rw [e0, htau, ho, hu, hyo, hxo]; simp

/-! ## Nodup and sortedness -/

theorem edges_getD_inj {vs : List V3} (hnd : vs.Nodup) {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length)
    (h : (edges (vs.map ptOf)).getD i (0, 0) = (edges (vs.map ptOf)).getD j (0, 0)) : i = j := by
  rw [edges_getD vs i hi, edges_getD vs j hj] at h
  simp only [Prod.mk.injEq, ptOf_inj.eq_iff] at h
  exact (getD_inj_iff vs hnd hi hj).1 h.1

theorem nodup_filterMap_on {α β : Type} {l : List α} (hl : l.Nodup) (f : α → Option β)
    (h : ∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') : (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x ∉ l := (List.nodup_cons.1 hl).1
    have hl' := (List.nodup_cons.1 hl).2
    rw [List.filterMap_cons]
    cases hfx : f x with
    | none => exact ih hl' (fun a ha a' ha' b => h a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha') b)
    | some b0 =>
      simp only [List.nodup_cons]
      refine ⟨?_, ih hl' (fun a ha a' ha' b => h a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha') b)⟩
      intro hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.1 hmem
      have := h x (List.mem_cons_self) y (List.mem_cons_of_mem _ hy) b0 hfx hfy
      exact hx (this ▸ hy)

theorem uu_nodup (a b : ℚ) {vs : List V3} (hnd : vs.Nodup) :
    (Uu a b (edges (vs.map ptOf))).Nodup := by
  have hlen : (edges (vs.map ptOf)).length = vs.length := length_edges_map _
  unfold Uu
  rw [List.nodup_flatMap]
  constructor
  · intro i hi
    rw [hlen] at hi
    have hi' := List.mem_range.1 hi
    apply nodup_filterMap_on List.nodup_range
    intro j hj j' hj' x hx hx'
    have hj1 : j < vs.length := by rw [hlen] at hj; simpa using hj
    have hj1' : j' < vs.length := by rw [hlen] at hj'; simpa using hj'
    obtain ⟨_, xx, hxx, hxe⟩ := xing_of_entryK _ _ _ i j x hx
    obtain ⟨_, xx', hxx', hxe'⟩ := xing_of_entryK _ _ _ i j' x hx'
    have h2 := congrArg Prod.snd (hxe.symm.trans hxe')
    simp only [GEv.mk.injEq] at h2
    obtain ⟨hc, ho, _⟩ := h2
    apply edges_getD_inj hnd hj1 hj1' 
    by_cases hov : xx.eOver = true
    · have hov' : xx'.eOver = true := by rw [← ho]; exact hov
      rw [if_pos hov, if_pos hov'] at hc
      simpa using (Prod.mk.inj hc).2
    · have hov' : ¬ xx'.eOver = true := by rw [← ho]; exact hov
      rw [if_neg hov, if_neg hov'] at hc
      simpa using (Prod.mk.inj hc).1
  · -- different edges `i` give different keys
    have hrng : (List.range (edges (vs.map ptOf)).length).Pairwise (· ≠ ·) := List.nodup_range
    refine hrng.imp_of_mem ?_
    intro i i' _ _ hne x hx hx'
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 hx
    obtain ⟨j', _, hj'⟩ := List.mem_filterMap.1 hx'
    obtain ⟨_, xx, _, hxe⟩ := xing_of_entryK _ _ _ i j x hj
    obtain ⟨_, xx', _, hxe'⟩ := xing_of_entryK _ _ _ i' j' x hj'
    have := congrArg (fun y => (y.1)) (hxe.symm.trans hxe')
    simp only [keyI, toLex_inj, Prod.mk.injEq] at this
    exact hne this.1

theorem vv_keys_nodup (es : List Edge) {cs : List Crossing} (hD : DistinctPos cs) :
    ((Vv es cs).map Prod.fst).Nodup := by
  unfold Vv
  rw [List.map_map]
  have h1 : (((sortedP cs).map fun p => keyOf p.1)).Nodup :=
    ((sortedP_perm cs).map _).nodup_iff.2 hD
  exact h1

theorem vv_nodup (es : List Edge) {cs : List Crossing} (hD : DistinctPos cs) : (Vv es cs).Nodup :=
  List.Nodup.of_map Prod.fst (vv_keys_nodup es hD)

theorem uu_perm_vv (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs) :
    (Uu (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))).Perm (Vv (edges ((vset w).map ptOf)) cs) := by
  classical
  have hD := distinctPos_of_diagram h
  apply List.perm_of_nodup_nodup_toFinset_eq (uu_nodup _ _ hnd) (vv_nodup _ hD)
  ext x
  simp only [List.mem_toFinset]
  constructor
  · intro hx
    exact (vv_perm _ _).symm.subset (uu_sub_vu hz hnd h x hx)
  · intro hx
    exact vu_sub_uu hz hnd h x ((vv_perm _ _).subset hx)

theorem usort_pairwise_le (a b : ℚ) (es : List Edge) :
    (Usort a b es).Pairwise (fun x y => x.1 ≤ y.1) := by
  unfold Usort
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    refine (sortPar_pairwise _).imp ?_
    intro x y hxy
    simp only [decide_eq_true_eq] at hxy
    simp only [keyI]
    exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, hxy⟩)
  · refine (List.pairwise_lt_range (n := es.length)).imp ?_
    intro i i' hii' x hx y hy
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hy
    simp only [keyI]
    exact (Prod.Lex.toLex_lt_toLex.2 (Or.inl hii')).le

theorem usort_eq_vv (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs) :
    Usort (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf)) = Vv (edges ((vset w).map ptOf)) cs := by
  have hD := distinctPos_of_diagram h
  have hperm : (Usort (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))).Perm (Vv (edges ((vset w).map ptOf)) cs) :=
    (usort_perm _ _ _).trans (uu_perm_vv hz hnd h)
  have hkeys : ((Usort (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.2 (vv_keys_nodup _ hD)
  have hle := usort_pairwise_le (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hkeys
  have hlt : (Usort (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))).Pairwise (fun x y => x.1 < y.1) :=
    (hle.and hkeys).imp fun hh => lt_of_le_of_ne hh.1 hh.2
  have hvlt : (Vv (edges ((vset w).map ptOf)) cs).Pairwise (fun x y => x.1 < y.1) := by
    unfold Vv
    rw [List.pairwise_map]
    exact (sortedP_pairwise (posDen_of_diagram h) hD).imp fun hh => hh
  refine hperm.eq_of_sorted (le := fun x y => x.1 < y.1) ?_ hlt hvlt
  intro x _ y _ hxy hyx
  exact absurd hxy (not_lt.2 hyx.le)

end Lean42
