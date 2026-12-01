import Lean42.PolyGauss

set_option autoImplicit false

namespace Lean42
open Quandles

/-! ## 1. Flipping an edge -/

/-- the edge with its end points exchanged: the same segment, traversed backwards -/
def fE (e : Edge) : Edge := (e.2, e.1)

theorem fE_injective : Function.Injective fE := by
  intro e e' h
  simp only [fE, Prod.mk.injEq] at h
  exact Prod.ext h.2 h.1

/-- a crossing name with both of its edges flipped -/
def fN (n : CName) : CName := (fE n.1, fE n.2)

theorem fN_injective : Function.Injective fN := by
  intro n n' h
  simp only [fN, Prod.mk.injEq] at h
  exact Prod.ext (fE_injective h.1) (fE_injective h.2)

/-- a fraction `N / D` becomes `1 - N / D` when the numerator becomes `D - N` and the denominator is
    unchanged -/
theorem frac_flip (N N' D D' : ℚ) (hD : D ≠ 0) (hD' : D' = D) (hN : N' = D - N) :
    N' / D' = 1 - N / D := by
  subst hD' hN
  rw [sub_div, div_self hD]

theorem prms_flip (a b : ℚ) (e e' : Edge) (hden : (pd a b e e').2.2.1 ≠ 0) :
    prms a b (fE e) (fE e') = (1 - (prms a b e e').1, 1 - (prms a b e e').2) := by
  unfold prms
  simp only [pd, prj, fE] at hden ⊢
  refine Prod.ext ?_ ?_
  · exact frac_flip _ _ _ _ hden (by ring) (by ring)
  · exact frac_flip _ _ _ _ hden (by ring) (by ring)

theorem den_flip (a b : ℚ) (e e' : Edge) :
    (pd a b (fE e) (fE e')).2.2.1 = (pd a b e e').2.2.1 := by
  simp only [pd, prj, fE]; ring

theorem nonAdj_flip (e e' : Edge) : nonAdj (fE e) (fE e') = nonAdj e e' := by
  unfold nonAdj
  congr 1
  apply propext
  simp only [fE, ne_eq, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun h => h1 ⟨h.2, h.1⟩, fun h => h3 h.symm, fun h => h2 h.symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun h => h1 ⟨h.2, h.1⟩, fun h => h3 h.symm, fun h => h2 h.symm⟩

theorem xing_flip (a b : ℚ) (e e' : Edge) :
    xing a b (fE e) (fE e') = (xing a b e e').map fun x => ⟨1 - x.s, 1 - x.t, x.eOver, x.pos⟩ := by
  by_cases hden : (pd a b e e').2.2.1 = 0
  · have hden' : (pd a b (fE e) (fE e')).2.2.1 = 0 := by rw [den_flip, hden]
    simp only [xing]
    rw [if_pos hden, if_pos hden']
    rfl
  · have hden' : (pd a b (fE e) (fE e')).2.2.1 ≠ 0 := by rw [den_flip]; exact hden
    simp only [xing]
    rw [if_neg hden, if_neg hden', prms_flip a b e e' hden, den_flip]
    simp only [fE]
    have h1 : e'.2 2 + (1 - (prms a b e e').2) * (e'.1 2 - e'.2 2) =
        e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2) := by ring
    have h2 : e.2 2 + (1 - (prms a b e e').1) * (e.1 2 - e.2 2) =
        e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2) := by ring
    rw [h1, h2]
    generalize (prms a b e e').1 = s
    generalize (prms a b e e').2 = t
    generalize (pd a b e e').2.2.1 = D at hden
    by_cases hc : 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1
    · have hc' : 0 < 1 - s ∧ 1 - s < 1 ∧ 0 < 1 - t ∧ 1 - t < 1 := by
        obtain ⟨h1, h2, h3, h4⟩ := hc
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      rw [if_pos hc', if_pos hc]
      split_ifs <;> rfl
    · have hc' : ¬ (0 < 1 - s ∧ 1 - s < 1 ∧ 0 < 1 - t ∧ 1 - t < 1) := by
        rintro ⟨h1, h2, h3, h4⟩
        exact hc ⟨by linarith, by linarith, by linarith, by linarith⟩
      rw [if_neg hc', if_neg hc]
      rfl

/-- the event of the flipped pair: the parameter becomes `1 - s`, the name is flipped -/
def flipEv (x : ℚ × GEv CName) : ℚ × GEv CName := (1 - x.1, x.2.rename fN)

theorem evFrom_flip (a b : ℚ) (e e' : Edge) :
    evFrom a b (fE e) (fE e') = (evFrom a b e e').map flipEv := by
  unfold evFrom
  rw [xing_flip]
  cases h : xing a b e e' with
  | none => rfl
  | some x =>
    simp only [Option.map_some, flipEv, GEv.rename, fN]
    cases x.eOver <;> simp

theorem evOn_flip (a b : ℚ) (es : List Edge) (e : Edge) :
    evOn a b (es.reverse.map fE) (fE e) = ((evOn a b es e).map flipEv).reverse := by
  unfold evOn
  rw [List.filterMap_map, List.filterMap_reverse, List.map_filterMap]
  congr 1
  apply List.filterMap_congr
  intro e' _
  simp only [Function.comp, nonAdj_flip]
  split_ifs with h
  · rw [evFrom_flip]
  · rfl

/-- the sorted form of a list with distinct parameters, when it is already sorted -/
theorem sortPar_of_sorted {β : Type} (l : List (ℚ × β)) (hs : l.Pairwise fun x y => x.1 ≤ y.1)
    (hnd : (l.map Prod.fst).Nodup) : sortPar l = l := by
  refine List.Perm.eq_of_sorted (le := fun x y => decide (x.1 ≤ y.1) = true) ?_ (sortPar_pairwise l)
    (hs.imp fun h => by simpa using h) (sortPar_perm l)
  intro a b ha hb hab hba
  simp only [decide_eq_true_eq] at hab hba
  exact List.inj_on_of_nodup_map hnd ((sortPar_perm l).mem_iff.1 ha) hb (le_antisymm hab hba)

/-- reversing a list with distinct parameters reverses its sorted form and flips the parameters -/
theorem sortPar_flipEv (m : List (ℚ × GEv CName)) (hnd : (m.map Prod.fst).Nodup) :
    sortPar (m.map flipEv) = ((sortPar m).reverse.map flipEv) := by
  set S := sortPar m with hS
  have hSs : S.Pairwise (fun x y => x.1 ≤ y.1) :=
    (sortPar_pairwise m).imp fun {a b} h => by simpa using h
  have hSnd : (S.map Prod.fst).Nodup := ((sortPar_perm m).map Prod.fst).nodup_iff.2 hnd
  have hYs : ((S.reverse).map flipEv).Pairwise (fun x y => x.1 ≤ y.1) := by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact hSs.imp fun {a b} h => by simp only [flipEv]; linarith
  have hYnd : (((S.reverse).map flipEv).map Prod.fst).Nodup := by
    have e1 : (((S.reverse).map flipEv).map Prod.fst) = ((S.map Prod.fst).reverse).map (fun t : ℚ => 1 - t) := by
      simp [flipEv, List.map_map, Function.comp]
    rw [e1]
    exact List.Nodup.map (fun x y h => by simpa using h) (List.nodup_reverse.2 hSnd)
  have hperm : (m.map flipEv).Perm ((S.reverse).map flipEv) := by
    rw [List.map_reverse]
    exact ((sortPar_perm m).map flipEv).symm.trans (List.reverse_perm _).symm
  have hnd' : ((m.map flipEv).map Prod.fst).Nodup := by
    have e2 : ((m.map flipEv).map Prod.fst) = (m.map Prod.fst).map (fun t : ℚ => 1 - t) := by
      simp [flipEv, List.map_map, Function.comp]
    rw [e2]
    exact List.Nodup.map (fun x y h => by simpa using h) hnd
  calc sortPar (m.map flipEv) = sortPar ((S.reverse).map flipEv) :=
        sortPar_eq_of_perm hperm hnd'
    _ = ((S.reverse).map flipEv) := sortPar_of_sorted _ hYs hYnd

theorem keys_flipEv (m : List (ℚ × GEv CName)) :
    (m.map flipEv).map Prod.fst = (m.map Prod.fst).map (fun t : ℚ => 1 - t) := by
  simp [flipEv, List.map_map, Function.comp]

theorem nodup_one_sub {l : List ℚ} (h : l.Nodup) : (l.map fun t : ℚ => 1 - t).Nodup :=
  List.Nodup.map (fun x y hxy => by simpa using hxy) h

theorem ParDistinct_flip (a b : ℚ) (es : List Edge) (hd : ParDistinct a b es) :
    ParDistinct a b (es.reverse.map fE) := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  have h0 : e0 ∈ es := List.mem_reverse.1 he0
  rw [evOn_flip, List.map_reverse, List.nodup_reverse, keys_flipEv]
  exact nodup_one_sub (hd e0 h0)

theorem gevs_flip (a b : ℚ) (es : List Edge) (hd : ParDistinct a b es) :
    gevs a b (es.reverse.map fE) = ((gevs a b es).map (GEv.rename fN)).reverse := by
  have hA : ∀ e0 ∈ es, (sortPar (evOn a b (es.reverse.map fE) (fE e0))).map Prod.snd =
      ((((sortPar (evOn a b es e0)).map Prod.snd).map (GEv.rename fN))).reverse := by
    intro e0 he0
    have hm := hd e0 he0
    have hX : ((evOn a b es e0).map flipEv |>.map Prod.fst).Nodup := by
      rw [keys_flipEv]; exact nodup_one_sub hm
    rw [evOn_flip, sortPar_eq_of_perm (List.reverse_perm _) hX, sortPar_flipEv _ hm]
    simp [List.map_reverse, List.map_map, flipEv, Function.comp]
  unfold gevs
  rw [List.flatMap_map, List.map_flatMap, List.reverse_flatMap]
  apply List.flatMap_congr
  intro e0 he0
  simp only [Function.comp]
  exact hA e0 (List.mem_reverse.1 he0)

/-- reversing an open chain reverses the pairs and flips each pair -/
theorem chain_reverse_fE (s : List Pt) : chain s.reverse = ((chain s).reverse).map fE := by
  induction s with
  | nil => simp [chain]
  | cons x s ih =>
    cases s with
    | nil => simp [chain]
    | cons y s' =>
      have h1 : (x :: y :: s').reverse = s'.reverse ++ [y] ++ [x] := by simp
      rw [h1, ← List.append_assoc, chain_append_pair]
      have h2 : chain (s'.reverse ++ [y]) = chain (y :: s').reverse := by simp
      rw [h2, ih, chain_cons_cons]
      simp [fE]

/-- the edges of the reversed polygon are the flipped edges in reverse order, rotated by one -/
theorem edges_reverse_rot (L : List Pt) : edges L.reverse = ((edges L).reverse.map fE).rotate 1 := by
  rcases L with _ | ⟨a, _ | ⟨c, t⟩⟩
  · simp [edges, chain]
  · simp [edges, chain, fE]
  · sorry

/-- reversing the polygon does not change the number of colourings, given the invariance of the count
    under reversing a code -/
theorem colP_reverse_of (R : Type) [Quandle R] [Fintype R] [DecidableEq R] [Inhabited R] (a b : ℚ)
    (L : List Pt) (hd : ParDistinct a b (edges L))
    (hcode : ∀ G : List (GEv CName), colG R G.reverse = colG R G) :
    colP R a b L.reverse = colP R a b L := by
  have hM := ParDistinct_flip a b (edges L) hd
  unfold colP
  rw [edges_reverse_rot L]
  obtain ⟨k, hk⟩ := gevs_rotate a b _ hM
  rw [hk, colG_rotate, gevs_flip a b (edges L) hd, List.map_reverse, colG_rename fN fN_injective]
  exact hcode _

end Lean42
