/-
  Lean42.ColLower -- the converse of `colG_le_card` (Lean42.ColSem).

  `colG_le_card` gives an injection from the colourings of a code (pairs of a colouring of the crossing
  names and a starting colour that close up) into the arc solutions.  Here we build the inverse: from an
  arc solution `x` we read the colour of each crossing off the arc of its over event, and walk around the
  code from the colour of arc 0.  The walk closes up and gives a colouring counted by `colG`.  Walks are
  determined by their start, so the map from solutions to colourings is injective.

  Extra hypothesis: `UniqueOver G`, every crossing name labels at most one over event.  A signed Gauss
  code has exactly one over event per crossing, so this holds for every real diagram.  It is used to
  identify the over event of each crossing with the position where its colour is read.
-/
import Lean42.ColSem

set_option autoImplicit false

namespace Lean42
open Quandles Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section converse
variable {ν : Type} [DecidableEq ν] {Q : Type} [Quandle Q] [Fintype Q] [DecidableEq Q]

/-- every crossing name labels at most one over event of the code -/
def UniqueOver (G : List (GEv ν)) : Prop :=
  ∀ i j (hi : i < G.length) (hj : j < G.length), G[i].over = true → G[j].over = true →
    G[i].cid = G[j].cid → i = j

theorem ovIdx_eq_of_unique (G : List (GEv ν)) (hu : UniqueOver G) {i : ℕ} (hi : i < G.length)
    (hov : G[i].over = true) : ovIdx G G[i].cid = i := by
  obtain ⟨hlt, h1, h2⟩ := ovIdx_spec G G[i].cid ⟨i, hi, hov, rfl⟩
  exact hu _ _ hlt hi h1 hov h2

theorem nUnd_succ_over (G : List (GEv ν)) (i : ℕ) (h : i < G.length) (hov : G[i].over = true) :
    nUnd G (i + 1) = nUnd G i := by
  rw [nUnd_succ G i h, if_pos hov, Nat.add_zero]

/-- an over event does not move the arc: the gap before and after it lie on the same arc -/
theorem arcAt_succ_over (G : List (GEv ν)) (i : ℕ) (h : i < G.length) (hov : G[i].over = true) :
    arcAt G (i + 1) = arcAt G i := by
  unfold arcAt
  rw [nUnd_succ_over G i h hov]

/-- the gap after the last event is the gap before the first -/
theorem arcAt_length_eq_zero (G : List (GEv ν)) (hc : 0 < nUnd G G.length) :
    arcAt G G.length = arcAt G 0 := by
  unfold arcAt
  rw [nUnd_zero]
  have h : nUnd G G.length + nUnd G G.length - 1 = (0 + nUnd G G.length - 1) + nUnd G G.length := by
    omega
  rw [h, Nat.add_mod_right]

/-- the under-event count takes every value between `0` and its final value -/
theorem nUnd_hit (G : List (GEv ν)) : ∀ i, i ≤ G.length → ∀ m, m ≤ nUnd G i →
    ∃ j, j ≤ i ∧ nUnd G j = m := by
  intro i
  induction i with
  | zero =>
    intro _ m hm
    rw [nUnd_zero] at hm
    exact ⟨0, le_rfl, by rw [nUnd_zero]; omega⟩
  | succ i ih =>
    intro hi m hm
    have hlt : i < G.length := by omega
    have hsucc := nUnd_succ G i hlt
    by_cases hmi : m ≤ nUnd G i
    · obtain ⟨j, hj, hjm⟩ := ih (by omega) m hmi
      exact ⟨j, by omega, hjm⟩
    · refine ⟨i + 1, le_rfl, ?_⟩
      have hle : nUnd G (i + 1) ≤ nUnd G i + 1 := by
        rw [hsucc]
        split_ifs <;> omega
      omega

/-- every arc `a < c` begins at some gap `i ≤ length`: the gap after under event number `a + 1` -/
theorem arc_hit (G : List (GEv ν)) (a : ℕ) (ha : a < nUnd G G.length) :
    ∃ i, i ≤ G.length ∧ arcAt G i = a := by
  obtain ⟨i, hi, hm⟩ := nUnd_hit G G.length le_rfl (a + 1) (by omega)
  refine ⟨i, hi, ?_⟩
  unfold arcAt
  rw [hm]
  have h : a + 1 + nUnd G G.length - 1 = a + nUnd G G.length := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- the colour of an arc, read at any gap lying on that arc -/
theorem xa_arc (G : List (GEv ν)) (hc : 0 < nUnd G G.length) (x : Fin (nUnd G G.length) → Q)
    (a : Fin (nUnd G G.length)) (i : ℕ) (hi : arcAt G i = a.1) :
    xa G hc x (arcAt G i) = x a := by
  unfold xa
  congr 1
  apply Fin.ext
  show arcAt G i % nUnd G G.length = a.1
  rw [hi]
  exact Nat.mod_eq_of_lt a.2

/-- a colour sequence that is allowed step by step is determined by its first value -/
theorem walk_unique (G : List (GEv ν)) (oc : ν → Q) (s t : ℕ → Q)
    (hs : ∀ i (h : i < G.length), step oc G[i] (s i) = some (s (i + 1)))
    (ht : ∀ i (h : i < G.length), step oc G[i] (t i) = some (t (i + 1)))
    (h0 : s 0 = t 0) : ∀ i, i ≤ G.length → s i = t i := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    have h1 : s i = t i := ih (by omega)
    have hlt : i < G.length := by omega
    have e1 := hs i hlt
    have e2 := ht i hlt
    rw [h1] at e1
    have h3 : some (s (i + 1)) = some (t (i + 1)) := e1.symm.trans e2
    exact Option.some.inj h3

theorem step_congr (oc oc' : ν → Q) (e : GEv ν) (h : oc e.cid = oc' e.cid) :
    step oc e = step oc' e := by
  funext x
  unfold step
  rw [h]

/-- the colouring of the names by the values `g`, read at a name of the code -/
theorem assign_names_mem [Inhabited Q] (G : List (GEv ν)) (oc : ν → Q) {c : ν} (hc : c ∈ names G) :
    assign (names G) (fun j : Fin (names G).length => oc (names G)[j]) default c = oc c := by
  unfold assign
  rw [dif_pos hc]
  have hj : (names G).idxOf c < (names G).length := List.idxOf_lt_length_iff.2 hc
  show oc (names G)[(names G).idxOf c] = oc c
  rw [List.getElem_idxOf hj]

end converse

section converse2
variable {ν : Type} [DecidableEq ν] {Q : Type} [Quandle Q] [Fintype Q] [DecidableEq Q]

/-- the colour of crossing `c` in an arc solution: the colour of the arc of its over event -/
def overCol (G : List (GEv ν)) (hc : 0 < nUnd G G.length) (x : Fin (nUnd G G.length) → Q) (c : ν) : Q :=
  xa G hc x (arcAt G (ovIdx G c))

/-- the colouring of the names of the code read off an arc solution -/
def colourOfArcs (G : List (GEv ν)) (hc : 0 < nUnd G G.length) (x : Fin (nUnd G G.length) → Q) :
    Fin (names G).length → Q :=
  fun j => overCol G hc x (names G)[j]

/-- the pair (colouring, starting colour) attached to an arc solution -/
def arcPt (G : List (GEv ν)) (hc : 0 < nUnd G G.length) (x : Fin (nUnd G G.length) → Q) :
    (Fin (names G).length → Q) × Q :=
  (colourOfArcs G hc x, xa G hc x (arcAt G 0))

theorem assign_colourOfArcs [Inhabited Q] (G : List (GEv ν)) (hc : 0 < nUnd G G.length)
    (x : Fin (nUnd G G.length) → Q) {e : GEv ν} (he : e ∈ G) :
    assign (names G) (colourOfArcs G hc x) default e.cid = overCol G hc x e.cid :=
  assign_names_mem G (overCol G hc x) ((names_mem G _).2 ⟨e, he, rfl⟩)

/-- the arc equations give the allowed steps of the colour sequence read off the arcs, for any
    colouring `oc` that agrees with the over colours of the arcs -/
theorem steps_of_sol (G : List (GEv ν)) (hu : UniqueOver G) (hc : 0 < nUnd G G.length)
    (x : Fin (nUnd G G.length) → Q) (hx : ArcSol G hc x) (oc : ν → Q)
    (hoc : ∀ e ∈ G, oc e.cid = xa G hc x (arcAt G (ovIdx G e.cid))) :
    ∀ i (h : i < G.length), step oc G[i] (xa G hc x (arcAt G i)) = some (xa G hc x (arcAt G (i + 1))) := by
  intro i hi
  have hmem : G[i] ∈ G := List.getElem_mem hi
  have hcid := hoc G[i] hmem
  by_cases hov : G[i].over = true
  · -- over event: the colour is unchanged, and it is the colour of the arc of this very event
    have hidx : ovIdx G G[i].cid = i := ovIdx_eq_of_unique G hu hi hov
    have hA : oc G[i].cid = xa G hc x (arcAt G i) := by rw [hcid, hidx]
    have hB : xa G hc x (arcAt G (i + 1)) = xa G hc x (arcAt G i) := by
      rw [arcAt_succ_over G i hi hov]
    unfold step
    rw [if_pos hov, if_pos hA.symm, hB]
  · -- under event: the Fox equation of the arc solution is exactly the allowed step
    have hov' : G[i].over = false := by simpa using hov
    have hA := hx i hi hov'
    unfold step
    rw [if_neg hov, hcid, hA]

/-- **Converse of `colG_le_card`.**  Every arc solution is the image of a colouring of the code, so the
    number of arc solutions is at most the number of colourings.  Hypotheses: `hu` (each crossing has at
    most one over event) and `hc` (the code has an under event, as in `colG_le_card`). -/
theorem card_le_colG [Inhabited Q] (G : List (GEv ν)) (hu : UniqueOver G) (hc : 0 < nUnd G G.length)
    [DecidablePred (ArcSol (Q := Q) G hc)] :
    (Finset.univ.filter (ArcSol (Q := Q) G hc)).card ≤ colG Q G := by
  classical
  have h1 : colG Q G = ∑ g : Fin (names G).length → Q, gtr (assign (names G) g default) G := by
    have hnd : (names G).Nodup := List.nodup_dedup _
    unfold colG
    rw [sumOver_eq_sum _ _ hnd]
    rfl
  have h2 : colG Q G = (Finset.univ.filter fun p : (Fin (names G).length → Q) × Q =>
      run (assign (names G) p.1 default) G p.2 = some p.2).card := by
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [gtr_eq_card, Finset.card_filter]
  rw [h2]
  apply Finset.card_le_card_of_injOn (arcPt G hc)
  · intro x hx
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hs := steps_of_sol G hu hc x hx' (assign (names G) (colourOfArcs G hc x) default)
      (fun e he => assign_colourOfArcs G hc x he)
    have hcl : xa G hc x (arcAt G G.length) = xa G hc x (arcAt G 0) := by
      rw [arcAt_length_eq_zero G hc]
    exact (run_iff _ G _ _).2 ⟨fun i => xa G hc x (arcAt G i), rfl, hcl, hs⟩
  · intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have hg : colourOfArcs G hc x = colourOfArcs G hc y := congrArg Prod.fst hxy
    have h0 : xa G hc x (arcAt G 0) = xa G hc y (arcAt G 0) := congrArg Prod.snd hxy
    have hcy : ∀ e ∈ G, assign (names G) (colourOfArcs G hc x) default e.cid = overCol G hc y e.cid := by
      intro e he
      rw [hg]
      exact assign_colourOfArcs G hc y he
    have hsx := steps_of_sol G hu hc x hx' (assign (names G) (colourOfArcs G hc x) default)
      (fun e he => assign_colourOfArcs G hc x he)
    have hsy := steps_of_sol G hu hc y hy' (assign (names G) (colourOfArcs G hc x) default) hcy
    have hwalk := walk_unique G _ (fun i => xa G hc x (arcAt G i)) (fun i => xa G hc y (arcAt G i))
      hsx hsy h0
    funext a
    obtain ⟨i, hi, hai⟩ := arc_hit G a.1 a.2
    have : xa G hc x (arcAt G i) = xa G hc y (arcAt G i) := hwalk i hi
    rw [xa_arc G hc x a i hai, xa_arc G hc y a i hai] at this
    exact this

end converse2

end Lean42
