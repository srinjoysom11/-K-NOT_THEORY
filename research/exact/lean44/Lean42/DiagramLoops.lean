/-
  Lean42.DiagramLoops -- `Len52.diagram` as a recursive function.  Step M2c of TOPHYP_PLAN.md.

  `Len52.diagram` is written with `for` loops in `Id.run`.  Here the two loops are proved equal to ordinary
  recursions (`adjBad`, `scan`), so that properties of a result `diagram D w = some cs` can be proved by
  induction on the list of pairs of edges.
-/
import Lean42.FoxBridge

namespace Lean42
open Len52

/-- the default entry of the list of edge images -/
def d0 : P2 × P2 × Int × Int := (⟨0, 0⟩, ⟨0, 0⟩, 0, 0)

/-- the result of examining the pair of edges `a = (i, j)` -/
def pr (ed : List (P2 × P2 × Int × Int)) (a : ℕ × ℕ) : PairRes :=
  examine a.1 a.2 (ed.getD a.1 d0).1 (ed.getD a.1 d0).2.1 (ed.getD a.2 d0).1 (ed.getD a.2 d0).2.1
    (ed.getD a.1 d0).2.2.1 (ed.getD a.1 d0).2.2.2 (ed.getD a.2 d0).2.2.1 (ed.getD a.2 d0).2.2.2

/-- the first loop: two consecutive edges fold back onto each other in the projection (or one is a point) -/
def adjBad (ed : List (P2 × P2 × Int × Int)) (a : ℕ) : Prop :=
  sub2 (ed.getD a d0).2.1 (ed.getD a d0).1 = ⟨0, 0⟩ ∨
    cross2 (sub2 (ed.getD a d0).2.1 (ed.getD a d0).1)
        (sub2 (ed.getD ((a + 1) % ed.length) d0).2.1 (ed.getD ((a + 1) % ed.length) d0).1) = 0 ∧
      dot2 (sub2 (ed.getD a d0).2.1 (ed.getD a d0).1)
        (sub2 (ed.getD ((a + 1) % ed.length) d0).2.1 (ed.getD ((a + 1) % ed.length) d0).1) ≤ 0

/-- the second loop as a recursion: `none` as soon as the projection is found not to be regular -/
def scan (ed : List (P2 × P2 × Int × Int)) : List (ℕ × ℕ) → List Crossing → Option (List Crossing)
  | [], acc => some acc
  | a :: rest, acc =>
    match pr ed a with
    | PairRes.none => scan ed rest acc
    | PairRes.bad => none
    | PairRes.crossing c => if acc.any (samePoint c) = true then none else scan ed rest (acc ++ [c])

/-- the body of the second loop -/
def body2 (ed : List (P2 × P2 × Int × Int)) (a : ℕ × ℕ)
    (b : MProd (Option (Option (List Crossing))) (List Crossing)) :
    Id (ForInStep (MProd (Option (Option (List Crossing))) (List Crossing))) :=
  match pr ed a with
  | PairRes.none => pure (ForInStep.yield ⟨none, b.snd⟩)
  | PairRes.bad => pure (ForInStep.done ⟨some none, b.snd⟩)
  | PairRes.crossing c =>
    if b.snd.any (samePoint c) = true then pure (ForInStep.done ⟨some none, b.snd⟩)
    else pure (ForInStep.yield ⟨none, b.snd ++ [c]⟩)

theorem body2_none (ed) (a : ℕ × ℕ) (b) (h : pr ed a = PairRes.none) :
    body2 ed a b = pure (ForInStep.yield ⟨none, b.snd⟩) := by simp [body2, h]

theorem body2_bad (ed) (a : ℕ × ℕ) (b) (h : pr ed a = PairRes.bad) :
    body2 ed a b = pure (ForInStep.done ⟨some none, b.snd⟩) := by simp [body2, h]

theorem body2_crossing (ed) (a : ℕ × ℕ) (b) (c : Crossing) (h : pr ed a = PairRes.crossing c) :
    body2 ed a b = if b.snd.any (samePoint c) = true then pure (ForInStep.done ⟨some none, b.snd⟩)
      else pure (ForInStep.yield ⟨none, b.snd ++ [c]⟩) := by simp [body2, h]

theorem loop2 (ed : List (P2 × P2 × Int × Int)) (pairs : List (ℕ × ℕ)) (acc : List Crossing) :
    (fun r : MProd (Option (Option (List Crossing))) (List Crossing) =>
        match r.fst with | none => some r.snd | some a => a)
      (Id.run (forIn' (m := Id) pairs (⟨none, acc⟩ : MProd (Option (Option (List Crossing))) (List Crossing))
        (fun a _ b => body2 ed a b))) = scan ed pairs acc := by
  induction pairs generalizing acc with
  | nil => simp [scan]
  | cons a rest ih =>
    simp only [List.forIn'_cons]
    cases h : pr ed a with
    | none =>
      rw [body2_none ed a _ h]
      simp only [scan, h, pure_bind]
      exact ih acc
    | bad =>
      rw [body2_bad ed a _ h]
      simp [scan, h]
    | crossing c =>
      rw [body2_crossing ed a _ c h]
      simp only [scan, h]
      by_cases hc : acc.any (samePoint c) = true
      · simp [hc]
      · simp only [hc, if_false, pure_bind]
        exact ih (acc ++ [c])

instance (ed : List (P2 × P2 × Int × Int)) : DecidablePred (adjBad ed) := fun a => by
  unfold adjBad; infer_instance

/-- the body of the first loop -/
def body1 (ed : List (P2 × P2 × Int × Int)) (a : ℕ)
    (_ : MProd (Option (Option (List Crossing))) PUnit) :
    Id (ForInStep (MProd (Option (Option (List Crossing))) PUnit)) :=
  if adjBad ed a then pure (ForInStep.done ⟨some none, PUnit.unit⟩)
  else pure (ForInStep.yield ⟨none, PUnit.unit⟩)

theorem loop1 (ed : List (P2 × P2 × Int × Int)) (l : List ℕ) :
    (Id.run (forIn' (m := Id) l (⟨none, PUnit.unit⟩ : MProd (Option (Option (List Crossing))) PUnit)
      (fun a _ b => body1 ed a b))).fst = if ∃ a ∈ l, adjBad ed a then some none else none := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.forIn'_cons]
    by_cases h : adjBad ed a
    · have : body1 ed a ⟨none, PUnit.unit⟩ = pure (ForInStep.done ⟨some none, PUnit.unit⟩) := by
        simp [body1, h]
      rw [this]
      simp [h]
    · have : body1 ed a ⟨none, PUnit.unit⟩ = pure (ForInStep.yield ⟨none, PUnit.unit⟩) := by
        simp [body1, h]
      rw [this]
      simp only [pure_bind]
      rw [ih]
      simp [h]

/-- `Len52.diagram` with the two loops written through `body1` and `body2` -/
def diagramP (D : V3) (w : List Nat) : Option (List Crossing) :=
  if D.x = 0 ∨ D.y = 0 ∨ D.z = 0 then none else
  match (Id.run (forIn' (m := Id) (List.range (edgeData D w).length)
      (⟨none, PUnit.unit⟩ : MProd (Option (Option (List Crossing))) PUnit)
      (fun a _ b => body1 (edgeData D w) a b))).fst with
  | none =>
    (fun r : MProd (Option (Option (List Crossing))) (List Crossing) =>
        match r.fst with | none => some r.snd | some a => a)
      (Id.run (forIn' (m := Id) (nonAdjPairs (edgeData D w).length)
        (⟨none, []⟩ : MProd (Option (Option (List Crossing))) (List Crossing))
        (fun a _ b => body2 (edgeData D w) a b)))
  | some a => a

theorem diagram_eq_diagramP (D : V3) (w : List Nat) : diagram D w = diagramP D w := by
  unfold diagram diagramP
  rfl

/-- **`Len52.diagram` as a recursion.** -/
theorem diagram_eq (D : V3) (w : List Nat) :
    diagram D w = if D.x = 0 ∨ D.y = 0 ∨ D.z = 0 then none else
      if (∃ a ∈ List.range (edgeData D w).length, adjBad (edgeData D w) a) then none
      else scan (edgeData D w) (nonAdjPairs (edgeData D w).length) [] := by
  rw [diagram_eq_diagramP]
  unfold diagramP
  by_cases h : D.x = 0 ∨ D.y = 0 ∨ D.z = 0
  · simp [h]
  · simp only [h, if_false]
    rw [loop1]
    by_cases hb : ∃ a ∈ List.range (edgeData D w).length, adjBad (edgeData D w) a
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      exact loop2 _ _ _

/-! ## What a successful `scan` says -/

theorem scan_spec (ed : List (P2 × P2 × Int × Int)) :
    ∀ (pairs : List (ℕ × ℕ)) (acc cs : List Crossing), scan ed pairs acc = some cs →
      (∀ a ∈ pairs, pr ed a ≠ PairRes.bad) ∧
      (∀ c ∈ cs, c ∈ acc ∨ ∃ a ∈ pairs, pr ed a = PairRes.crossing c) ∧
      (∀ a ∈ pairs, ∀ c, pr ed a = PairRes.crossing c → c ∈ cs) ∧
      (acc.Pairwise (fun c d => ¬ samePoint d c = true) → cs.Pairwise (fun c d => ¬ samePoint d c = true)) ∧
      (∀ c ∈ acc, c ∈ cs)
  | [], acc, cs, h => by
    simp only [scan, Option.some.injEq] at h
    subst h
    simp
  | a :: rest, acc, cs, h => by
    cases hp : pr ed a with
    | none =>
      simp only [scan, hp] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := scan_spec ed rest acc cs h
      refine ⟨?_, ?_, ?_, h4, h5⟩
      · intro a' ha'
        rcases List.mem_cons.1 ha' with rfl | ha'
        · simp [hp]
        · exact h1 a' ha'
      · intro c hc
        rcases h2 c hc with h | ⟨a', ha', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h⟩
      · intro a' ha' c hc
        rcases List.mem_cons.1 ha' with rfl | ha'
        · simp [hp] at hc
        · exact h3 a' ha' c hc
    | bad => simp [scan, hp] at h
    | crossing c0 =>
      by_cases hc0 : acc.any (samePoint c0) = true
      · simp [scan, hp, hc0] at h
      · simp only [scan, hp, hc0, if_false] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := scan_spec ed rest (acc ++ [c0]) cs h
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro a' ha'
          rcases List.mem_cons.1 ha' with rfl | ha'
          · simp [hp]
          · exact h1 a' ha'
        · intro c hc
          rcases h2 c hc with h | ⟨a', ha', h⟩
          · rcases List.mem_append.1 h with h | h
            · exact Or.inl h
            · right; refine ⟨a, List.mem_cons_self, ?_⟩
              rw [hp]; simp at h; rw [h]
          · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h⟩
        · intro a' ha' c hc
          rcases List.mem_cons.1 ha' with rfl | ha'
          · rw [hp] at hc
            simp only [PairRes.crossing.injEq] at hc
            subst hc
            exact h5 _ (List.mem_append.2 (Or.inr (by simp)))
          · exact h3 a' ha' c hc
        · intro hacc
          apply h4
          rw [List.pairwise_append]
          refine ⟨hacc, by simp, ?_⟩
          intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst hy
          intro hsame
          apply hc0
          rw [List.any_eq_true]
          exact ⟨x, hx, hsame⟩
        · intro c hc
          exact h5 c (List.mem_append.2 (Or.inl hc))

end Lean42
