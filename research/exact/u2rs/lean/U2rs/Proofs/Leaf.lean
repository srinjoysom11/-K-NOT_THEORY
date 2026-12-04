import L42.Search
/-! # Rust `full_ok` against L42 `leafOk`: the list-level part

`full_ok` (search.rs:1638) runs five tests on a finished word `dirs` (letters) and `pos` (vertices):
DMON4 (`dirs[n-1]^1 > dirs[0]`), `full_no_back` (no letter followed two places later by its inverse), `full_curtains`
(for two cyclically consecutive letters of one axis that are inverse, an occupied site next to the stretch),
`full_psi` (corner sites occupied), `full_counts` (z <= y <= x).

This file proves, on lists, the part of that model implied by L42's `leafOk` (Search.lean:765):
* DMON4 and the counts: identical tests (`leaf_dmon4`, `leaf_counts`);
* `NoBack` (full_no_back), from `leafOk` plus the named hypothesis `NoSameUTurn`;
* the curtain pairs (full_pair), from `leafOk` plus the named hypothesis `NoAdj`.

Named hypotheses (not yet proved here; they are facts about the search state at a leaf, to be discharged from the
distinctness of the placed vertices and from the cheap tests):
* `NoAdj w`: no cyclic adjacent reversal `w_{i+1} = rv w_i` (a closed walk through distinct vertices with
  `n >= 3` cannot reverse at once; for the search this follows from `headCheap`/`tailCheap` on the open ends and
  from distinctness at the closing letter);
* `NoSameUTurn w`: no `w_i = a, w_{i+1}` on the axis of `a`, `w_{i+2} = rv a` (a repeated vertex).

Not covered: `full_psi` (DMON7 corners) and the generated Aeneas function `full_ok` itself. -/
namespace U2rsLeaf

open L42

/-- the Rust letter `dirs[i]` at a cyclic index -/
@[inline] def dirAt (w : List Nat) (i : Nat) : Nat := w.getD (i % w.length) 0

theorem rv_rv (d : Nat) : rv (rv d) = d := by
  unfold rv; split <;> split <;> omega

theorem axis_rv (d : Nat) : Lean42.Spec.axis (rv d) = Lean42.Spec.axis d := by
  unfold rv Lean42.Spec.axis; split <;> omega

theorem rv_ne (d : Nat) : rv d ≠ d := by
  unfold rv; split <;> omega

/-- the first index u >= t with p u holds: if p is false on t <= x < u and true at u, the search returns u -/
theorem firstFrom_eq (p : Nat → Bool) (u : Nat) : ∀ (fuel t : Nat), t ≤ u → u - t < fuel →
    (∀ x, t ≤ x → x < u → p x = false) → p u = true → firstFrom p t fuel = u := by
  intro fuel
  induction fuel with
  | zero => intro t _ h; omega
  | succ f ih =>
    intro t htu hf hbefore hu
    unfold firstFrom
    cases hpt : p t with
    | true =>
      simp only [ite_true]
      rcases Nat.lt_or_ge t u with h | h
      · rw [hbefore t (Nat.le_refl t) h] at hpt; exact absurd hpt (by simp)
      · omega
    | false =>
      have htne : t ≠ u := fun e => by
        rw [e] at hpt; rw [hpt] at hu; exact Bool.false_ne_true hu
      simp only [Bool.false_eq_true, ite_false]
      exact ih (t + 1) (by omega) (by omega) (fun x hx1 hx2 => hbefore x (by omega) hx2) hu

theorem firstFrom_ge (p : Nat → Bool) : ∀ (fuel t : Nat), t ≤ firstFrom p t fuel := by
  intro fuel
  induction fuel with
  | zero => intro t; simp [firstFrom]
  | succ f ih =>
    intro t
    unfold firstFrom
    split
    · exact Nat.le_refl t
    · exact Nat.le_trans (Nat.le_succ t) (ih (t + 1))

theorem firstFrom_le (p : Nat → Bool) : ∀ (fuel t : Nat), firstFrom p t fuel ≤ t + fuel := by
  intro fuel
  induction fuel with
  | zero => intro t; simp [firstFrom]
  | succ f ih =>
    intro t
    unfold firstFrom
    split
    · omega
    · have := ih (t + 1); omega

/-- DMON4 and the counts: the same tests on the word as `full_ok` -/
theorem leaf_dmon4 (occ : Array Bool) (w : List Nat) (pos : Array Nat) (hok : leafOk occ w pos = true) :
    w.getD 0 0 < rv (w.getD (w.length - 1) 0) := by
  unfold leafOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨D4, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  have e0 : 0 % w.length = 0 := Nat.zero_mod _
  have e1 : (w.length - 1) % w.length = w.length - 1 := by
    rcases Nat.eq_zero_or_pos w.length with h | h
    · simp [h]
    · exact Nat.mod_eq_of_lt (by omega)
  simpa [e0, e1] using D4

/-- the counts `z <= y <= x` (DMON5) are the same test as `full_counts` -/
theorem leaf_counts (occ : Array Bool) (w : List Nat) (pos : Array Nat) (hok : leafOk occ w pos = true) :
    Lean42.Spec.countAxis 2 w ≤ Lean42.Spec.countAxis 1 w ∧ Lean42.Spec.countAxis 1 w ≤ Lean42.Spec.countAxis 0 w := by
  unfold leafOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨-, D5a⟩, D5b⟩, -⟩, -⟩, -⟩ := hok
  exact ⟨D5a, D5b⟩

/-- Rust `full_no_back` rejects `dirs[i] = rv dirs[i+2]`. Model: -/
def NoBack (w : List Nat) : Prop :=
  ∀ i < w.length, w.getD i 0 ≠ rv (w.getD ((i + 2) % w.length) 0)

/-- named hypothesis: no reversal of `a` on its own axis two places later (distinct vertices) -/
def NoSameUTurn (w : List Nat) : Prop :=
  ∀ i < w.length, Lean42.Spec.axis (w.getD ((i + 1) % w.length) 0) = Lean42.Spec.axis (w.getD i 0) →
    w.getD i 0 ≠ rv (w.getD ((i + 2) % w.length) 0)

/-- named hypothesis: no cyclic adjacent reversal (distinct vertices) -/
def NoAdj (w : List Nat) : Prop :=
  ∀ i < w.length, w.getD ((i + 1) % w.length) 0 ≠ rv (w.getD i 0)

/-- the axis-of-`a` curtain test at j: if the next letter of j's axis, at distance t, is the inverse of w_j, then an
    occupied site lies next to the stretch (Rust `full_pair`, with the pairs (j, next on the same axis)) -/
def PairOk (occ : Array Bool) (w : List Nat) (pos : Array Nat) (j : Nat) : Prop :=
  let x := j
  let a := w.getD (x % w.length) 0
  let t := firstFrom (fun t => Lean42.Spec.axis (w.getD ((x + t) % w.length) 0) == Lean42.Spec.axis a) 1 (w.length - 1)
  w.getD ((x + t) % w.length) 0 = rv a →
    ∃ u, 2 ≤ u ∧ u ≤ t - 1 ∧ occAt occ (back (pos.getD ((x + u) % w.length) 0) a) = true

theorem no_back_of_leafOk (occ : Array Bool) (w : List Nat) (pos : Array Nat)
    (hok : leafOk occ w pos = true) (hS : NoSameUTurn w) : NoBack w := by
  intro i hi h
  have hn : 3 ≤ w.length := by
    rcases Nat.lt_or_ge w.length 3 with hlt | hge
    · exfalso
      have h2 : (i + 2) % w.length = i := by
        rcases (show w.length = 1 ∨ w.length = 2 by omega) with e | e <;> rw [e] <;> omega
      rw [h2] at h
      exact rv_ne _ h.symm
    · exact hge
  by_cases hax : Lean42.Spec.axis (w.getD ((i + 1) % w.length) 0) = Lean42.Spec.axis (w.getD i 0)
  · exact hS i hi hax h
  · exfalso
    unfold leafOk at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, D6⟩, -⟩ := hok
    have D6i := D6 i hi
    have hax2 : Lean42.Spec.axis (w.getD ((i + 2) % w.length) 0) = Lean42.Spec.axis (w.getD i 0) := by
      rw [h, axis_rv]
    have hF : firstFrom (fun t => Lean42.Spec.axis (w.getD ((i + t) % w.length) 0) ==
        Lean42.Spec.axis (w.getD (i % w.length) 0)) 1 (w.length - 1) = 2 := by
      apply firstFrom_eq _ 2 (w.length - 1) 1 (by omega) (by omega)
      · intro x hx1 hx2
        have hx : x = 1 := by omega
        subst hx
        simp only [Nat.mod_eq_of_lt hi]
        simpa using hax
      · simp only [Nat.mod_eq_of_lt hi]
        simpa using hax2
    have h' : w.getD ((i + 2) % w.length) 0 = rv (w.getD i 0) := by
      rw [h, rv_rv]
    have hc : (w.getD ((i + 2) % w.length) 0 == rv (w.getD i 0)) = true := by
      rw [h']; exact beq_self_eq_true _
    rw [hF, Nat.mod_eq_of_lt hi, hc] at D6i
    simp [hn] at D6i


/-- the curtain pair at j (`PairOk`) follows from `leafOk` and `NoAdj`: a next letter on the same axis that is the
    inverse of w_j at distance 1 is excluded by `NoAdj`; at distance t >= 2 DMON6 (`leafOk`) asks for an occupied
    site in `[2, t-1]` -/
theorem pair_of_leafOk (occ : Array Bool) (w : List Nat) (pos : Array Nat)
    (hok : leafOk occ w pos = true) (hA : NoAdj w) (j : Nat) (hj : j < w.length) :
    PairOk occ w pos j := by
  dsimp only [PairOk]
  intro hcond
  have hok' := hok
  unfold leafOk at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok'
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, D6⟩, -⟩ := hok'
  have D6j := D6 j hj
  have hge : 1 ≤ firstFrom (fun t => Lean42.Spec.axis (w.getD ((j + t) % w.length) 0) ==
      Lean42.Spec.axis (w.getD (j % w.length) 0)) 1 (w.length - 1) := firstFrom_ge _ _ _
  have hle : firstFrom (fun t => Lean42.Spec.axis (w.getD ((j + t) % w.length) 0) ==
      Lean42.Spec.axis (w.getD (j % w.length) 0)) 1 (w.length - 1) ≤ w.length := by
    have := firstFrom_le (fun t => Lean42.Spec.axis (w.getD ((j + t) % w.length) 0) ==
      Lean42.Spec.axis (w.getD (j % w.length) 0)) (w.length - 1) 1
    omega
  generalize firstFrom (fun t => Lean42.Spec.axis (w.getD ((j + t) % w.length) 0) ==
      Lean42.Spec.axis (w.getD (j % w.length) 0)) 1 (w.length - 1) = t at hcond D6j hge hle ⊢
  rcases (show t = 1 ∨ 2 ≤ t by omega) with h1 | h2
  · exfalso
    rw [h1, Nat.mod_eq_of_lt hj] at hcond
    exact hA j hj hcond
  · have hne : t ≠ w.length := by
      intro e
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at hcond
      exact rv_ne _ hcond.symm
    have hb : (w.getD ((j + t) % w.length) 0 == rv (w.getD (j % w.length) 0)) = true := by
      simpa using hcond
    rw [if_pos ⟨⟨hb, by omega⟩, by omega⟩] at D6j
    obtain ⟨j', hj'mem, hF'⟩ := List.any_eq_true.mp D6j
    refine ⟨j' + 2, by omega, ?_, ?_⟩
    · have := List.mem_range.mp hj'mem
      omega
    · rw [← Nat.add_assoc]
      simpa using hF'

/-- The list-level part of Rust `full_ok` that `leafOk` implies: DMON4, the counts, `NoBack` (full_no_back) and the
    curtain pairs (full_pair), under the named hypotheses `NoSameUTurn` and `NoAdj`. Not included: `full_psi` (DMON7)
    and the generated Aeneas function. -/
theorem full_ok_model_of_leafOk (occ : Array Bool) (w : List Nat) (pos : Array Nat)
    (hok : leafOk occ w pos = true) (hS : NoSameUTurn w) (hA : NoAdj w) :
    w.getD 0 0 < rv (w.getD (w.length - 1) 0) ∧
    (Lean42.Spec.countAxis 2 w ≤ Lean42.Spec.countAxis 1 w ∧ Lean42.Spec.countAxis 1 w ≤ Lean42.Spec.countAxis 0 w) ∧
    NoBack w ∧
    ∀ j, j < w.length → PairOk occ w pos j :=
  ⟨leaf_dmon4 occ w pos hok, leaf_counts occ w pos hok,
    no_back_of_leafOk occ w pos hok hS, fun j hj => pair_of_leafOk occ w pos hok hA j hj⟩

end U2rsLeaf
