import L42.Search
import U2rs.Proofs.TreeL42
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
open L42.TreeL42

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


/-! ## Distinct vertices of a closed walk give `NoAdj` and `NoSameUTurn`

`ChainT P W` (forward chain): consecutive positions `p, q` are joined by the letter `e` when `mv p e = q`.
A leaf gives a closed walk `walkClosed P W`: the vertices `P` are distinct and at least 1 (occupancy), and each
letter moves from its vertex to the next one, cyclically. -/

def ChainT : List Nat → List Nat → Prop
  | p :: q :: ps, e :: es => mv p e = q ∧ ChainT (q :: ps) es
  | [_], [] => True
  | _, _ => False

theorem chainT_snoc (M : List Nat) : ∀ (L : List Nat) (e x : Nat), ChainT L M → L.length = M.length + 1 →
    (∀ q, L.getLast? = some q → mv q e = x) → ChainT (L ++ [x]) (M ++ [e]) := by
  induction M with
  | nil =>
    intro L e x _ hl hlast
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    exact ⟨hlast p rfl, trivial⟩
  | cons e0 M' ih =>
    intro L e x h hl hlast
    match L, hl with
    | p :: q :: ps, hl =>
      obtain ⟨h1, h2⟩ : mv p e0 = q ∧ ChainT (q :: ps) M' := h
      have hl2 : (q :: ps).length = M'.length + 1 := by simp only [List.length_cons] at hl ⊢; omega
      have hlast2 : ∀ r, (q :: ps).getLast? = some r → mv r e = x := by
        intro r hr
        apply hlast r
        rw [TreeL42.cons_getLast p (q :: ps) (by simp)]
        exact hr
      have ih' := ih (q :: ps) e x h2 hl2 hlast2
      simp only [List.cons_append] at ih'
      show mv p e0 = q ∧ ChainT (q :: (ps ++ [x])) (M' ++ [e])
      exact ⟨h1, ih'⟩


/-- a chain across a junction letter `e` (from the last position of `A` to the head of `B`) -/
theorem chainT_glue (C : List Nat) : ∀ (A B D : List Nat) (e : Nat), ChainT A C → A.length = C.length + 1 →
    B ≠ [] → (∀ q, A.getLast? = some q → mv q e = B.headD 0) → ChainT B D →
    ChainT (A ++ B) (C ++ e :: D) := by
  induction C with
  | nil =>
    intro A B D e h hl hB hj hBD
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hB
    have h1 : mv p e = b := by simpa using hj p rfl
    show mv p e = b ∧ ChainT (b :: B') D
    exact ⟨h1, hBD⟩
  | cons c0 C' ih =>
    intro A B D e h hl hB hj hBD
    match A, hl with
    | p :: q :: ps, hl =>
      obtain ⟨h1, h2⟩ : mv p c0 = q ∧ ChainT (q :: ps) C' := h
      have hl2 : (q :: ps).length = C'.length + 1 := by simp only [List.length_cons] at hl ⊢; omega
      have hj2 : ∀ r, (q :: ps).getLast? = some r → mv r e = B.headD 0 := by
        intro r hr
        apply hj r
        rw [TreeL42.cons_getLast p (q :: ps) (by simp)]
        exact hr
      have ih' := ih (q :: ps) B D e h2 hl2 hB hj2 hBD
      show mv p c0 = q ∧ ChainT ((q :: ps) ++ B) (C' ++ e :: D)
      exact ⟨h1, ih'⟩

theorem getD_mem' (P : List Nat) (i : Nat) (h : i < P.length) : P.getD i 0 ∈ P := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem nodup_getD_inj : ∀ (P : List Nat), P.Nodup → ∀ a b : Nat, a < P.length → b < P.length → a ≠ b →
    P.getD a 0 ≠ P.getD b 0
  | [], _, a, _, ha, _, _ => absurd ha (Nat.not_lt_zero _)
  | x :: P, hP, a, b, ha, hb, hab => by
    obtain ⟨hx, hP'⟩ := List.nodup_cons.mp hP
    cases a with
    | zero =>
      cases b with
      | zero => exact absurd rfl hab
      | succ b =>
        rw [List.getD_cons_zero, List.getD_cons_succ]
        intro e
        exact hx (e ▸ getD_mem' P b (by simp at hb; omega))
    | succ a =>
      cases b with
      | zero =>
        rw [List.getD_cons_zero, List.getD_cons_succ]
        intro e
        exact hx (e.symm ▸ getD_mem' P a (by simp at ha; omega))
      | succ b =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact nodup_getD_inj P hP' a b (by simp at ha; omega) (by simp at hb; omega) (by omega)

/-- `(y + t) % L ≠ y` for 1 <= t < L and y < L -/
theorem mod_shift_ne (L y t : Nat) (hy : y < L) (ht : 1 ≤ t) (htL : t < L) : (y + t) % L ≠ y := by
  rcases Nat.lt_or_ge (y + t) L with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

theorem mv_cancel (p d : Nat) (hp : 4096 ≤ p) (hd : d < 6) :
    mv (mv p d) (rv d) = p ∧ mv (mv p (rv d)) d = p := by
  refine ⟨?_, ?_⟩ <;>
    rcases TreeL42.six_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mv, rv] <;> omega

theorem axis_eq_cases (x y : Nat) (h : Lean42.Spec.axis x = Lean42.Spec.axis y) : x = y ∨ x = rv y := by
  unfold Lean42.Spec.axis at h
  unfold rv
  split <;> omega

/-- a closed walk with distinct vertices (all >= 1) of length >= 3 has no cyclic adjacent reversal and no
    same-axis U-turn -/
theorem noAdj_noU (P W : List Nat) (hl : P.length = W.length) (hP : P.Nodup) (hpos : ∀ x ∈ P, 4096 ≤ x)
    (hW6 : ∀ x ∈ W, x < 6) (hL3 : 3 ≤ W.length)
    (hwalk : ∀ k < W.length, mv (P.getD k 0) (W.getD k 0) = P.getD ((k + 1) % W.length) 0) :
    NoAdj W ∧ NoSameUTurn W := by
  have hW6' : ∀ k < W.length, W.getD k 0 < 6 := fun k hk => by
    apply hW6
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  have hPk : ∀ k < W.length, 4096 ≤ P.getD k 0 := fun k hk =>
    hpos _ (getD_mem' P k (by omega))
  have hnad : NoAdj W := by
    intro i hi h
    have hj1 : (i + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
    have w1 := hwalk i hi
    have w2 := hwalk ((i + 1) % W.length) hj1
    rw [h] at w2
    rw [← w1, (mv_cancel _ _ (hPk i hi) (hW6' i hi)).1, Nat.mod_add_mod] at w2
    -- w2 : P i = P ((i + 1 + 1) % L)
    have hlt : (i + 1 + 1) % W.length < P.length := by rw [hl]; exact Nat.mod_lt _ (by omega)
    have hne : (i + 1 + 1) % W.length ≠ i := mod_shift_ne W.length i 2 hi (by omega) (by omega)
    exact nodup_getD_inj P hP i _ (by rw [hl]; exact hi) hlt (fun e => hne e.symm) w2
  refine ⟨hnad, ?_⟩
  intro i hi hax h
  rcases axis_eq_cases _ _ hax with ha' | ha'
  · have hj1 : (i + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
    have hj2 : (i + 1 + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
    have hc : W.getD ((i + 1 + 1) % W.length) 0 = rv (W.getD i 0) := by rw [h, rv_rv]
    have w1 := hwalk i hi
    have w2 := hwalk ((i + 1) % W.length) hj1
    rw [ha'] at w2
    rw [Nat.mod_add_mod] at w2
    have w3 := hwalk ((i + 1 + 1) % W.length) hj2
    rw [hc] at w3
    have hpj1 := hPk ((i + 1) % W.length) hj1
    have ha6 := hW6' i hi
    rw [← w2] at w3
    rw [(mv_cancel _ _ hpj1 ha6).1] at w3
    rw [Nat.mod_add_mod] at w3
    have hne : (i + 1 + 1 + 1) % W.length ≠ (i + 1) % W.length := by
      have := mod_shift_ne W.length ((i + 1) % W.length) 2 hj1 (by omega) (by omega)
      rw [Nat.mod_add_mod] at this
      exact this
    have hlt : (i + 1 + 1 + 1) % W.length < P.length := by
      rw [hl]; exact Nat.mod_lt _ (by omega)
    exact nodup_getD_inj P hP _ _ (by rw [hl]; exact hj1) hlt (fun e => hne e.symm) w3
  · exact hnad i hi ha'


/-! ## The occupancy and walk invariant of a state -/

theorem occAt_set (occ : Array Bool) (nx p : Nat) (h : nx < occ.size) :
    occAt (occ.set! nx true) p = true ↔ p = nx ∨ occAt occ p = true := by
  unfold occAt
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  by_cases hp : p = nx
  · subst hp; simp [h]
  · have hne : nx ≠ p := fun e => hp e.symm
    simp [hp, hne, Array.getElem?_setIfInBounds]

theorem occAt_replicate (p : Nat) : occAt (Array.replicate NS false) p = false := by
  unfold occAt
  rw [Array.getD_eq_getD_getElem?]
  rcases Nat.lt_or_ge p NS with h | h
  · simp [Array.getElem?_replicate, h]
  · simp [Array.getElem?_eq_none_iff, h]

theorem headD_eq (tp : List Nat) (hne : tp ≠ []) (a b : Nat) : tp.headD a = tp.headD b := by
  cases tp with
  | nil => exact absurd rfl hne
  | cons x xs => rfl

theorem dropLast_snoc_ORG (tp : List Nat) (h : tp.getLast? = some ORG) : tp.dropLast ++ [ORG] = tp := by
  rcases tp.eq_nil_or_concat with h0 | ⟨L, a, rfl⟩
  · subst h0; simp at h
  · simp at h
    subst h
    simp

theorem reverse_getD_ORG (hp : List Nat) (h : hp.getLast? = some ORG) : hp.reverse.getD 0 0 = ORG := by
  rcases hp.eq_nil_or_concat with h0 | ⟨L, a, rfl⟩
  · subst h0; simp at h
  · simp at h
    subst h
    simp

theorem nodup_ins (A X : List Nat) (x : Nat) (h : (A ++ X).Nodup) (hx : x ∉ A ++ X) :
    (A ++ x :: X).Nodup := by
  obtain ⟨hA, hX, hdisj⟩ := List.nodup_append.mp h
  rw [List.nodup_append]
  refine ⟨hA, List.nodup_cons.mpr ⟨fun hm => hx (List.mem_append.mpr (Or.inr hm)), hX⟩, ?_⟩
  intro a ha b hb heq
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact hx (List.mem_append.mpr (Or.inl (heq ▸ ha)))
  · exact hdisj a ha b hb' heq

theorem chainT_cons : ∀ (tp td : List Nat) (x d : Nat), ChainT tp td → tp ≠ [] → mv x d = tp.headD 0 →
    ChainT (x :: tp) (d :: td)
  | p :: q :: ps, e :: es, x, d, h, _, hm => by
    obtain ⟨h1, h2⟩ : mv p e = q ∧ ChainT (q :: ps) es := h
    show mv x d = p ∧ ChainT (p :: q :: ps) (e :: es)
    exact ⟨by simpa using hm, ⟨h1, h2⟩⟩
  | [p], [], x, d, _, _, hm => by
    show mv x d = p ∧ True
    exact ⟨by simpa using hm, trivial⟩
  | [], _, _, _, _, hne, _ => absurd rfl hne
  | [p], e :: es, _, _, h, _, _ => by
    simp [ChainT] at h
  | p :: q :: ps, [], _, _, h, _, _ => by
    simp [ChainT] at h

theorem chainT_getD : ∀ (P W : List Nat), ChainT P W → ∀ k, k < W.length →
    mv (P.getD k 0) (W.getD k 0) = P.getD (k + 1) 0
  | p :: q :: ps, e :: es, h, k, hk => by
    obtain ⟨h1, h2⟩ : mv p e = q ∧ ChainT (q :: ps) es := h
    cases k with
    | zero => simpa using h1
    | succ k =>
      have := chainT_getD (q :: ps) es h2 k (by simp at hk; omega)
      simpa using this
  | [p], [], _, k, hk => by simp at hk
  | [], W, h, k, hk => by simp [ChainT] at h
  | p :: q :: ps, [], h, _, _ => by simp [ChainT] at h
  | [p], e :: es, h, _, _ => by simp [ChainT] at h

/-- the invariant of a state with its occupancy array: the array marks exactly the placed vertices, the vertices
    `hp ++ tp.dropLast` are distinct (ORG once), all placed vertices are allowed (>= 4096 and < NS), the head walk
    `hp.reverse`/`hd.reverse` and the tail walk `tp`/`td` are forward chains -/
def OInv (occ : Array Bool) (s : St) : Prop :=
  occ.size = NS ∧
  (∀ p, occAt occ p = true ↔ (p ∈ s.hp ∨ p ∈ s.tp)) ∧
  (s.hp ++ s.tp.dropLast).Nodup ∧
  (∀ p ∈ s.hp ++ s.tp, 4096 ≤ p ∧ p < NS) ∧
  ChainT s.hp.reverse s.hd.reverse ∧
  ChainT s.tp s.td

theorem headStep_OInv {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (hI : TInv s) (hO : OInv occ s) (h : headStep occ N s d R pln ap fc = some s') : OInv (occ.set! s'.hdE true) s' := by
  obtain ⟨hf, hH, hT, hhp, hhd, htp, htd, hal⟩ := headStep_spec h
  obtain ⟨hs, hocc, hnd, hbd, hch1, hch2⟩ := hO
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
  have hnx : s'.hdE = mv s.hdE d := by simp [St.hdE, hhp]
  have hlt := allowed_lt _ hal
  have hge := allowed_ge _ hal
  have hnot : ¬ (mv s.hdE d ∈ s.hp ∨ mv s.hdE d ∈ s.tp) := by
    intro hm
    have h1 := (hocc (mv s.hdE d)).2 hm
    unfold occAt at h1
    rw [hf] at h1
    exact Bool.false_ne_true h1
  have hnotA : mv s.hdE d ∉ s.hp ++ s.tp.dropLast := fun hm => by
    rcases List.mem_append.mp hm with h1 | h1
    · exact hnot (Or.inl h1)
    · exact hnot (Or.inr (List.dropLast_subset _ h1))
  rw [hnx]
  unfold OInv
  refine ⟨by rw [Array.size_set!, hs], ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [occAt_set occ _ p (by rw [hs]; exact hlt)]
    rw [hhp, htp, hocc p]
    simp only [List.mem_cons]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl (Or.inl h1)
      · rcases h1 with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h2
    · rintro ((h1 | h1) | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
  · rw [hhp, htp, List.cons_append]
    exact List.nodup_cons.mpr ⟨hnotA, hnd⟩
  · intro p hp
    rw [hhp, htp] at hp
    rcases List.mem_append.mp hp with h1 | h1
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨by omega, hlt⟩
      · exact hbd p (List.mem_append.mpr (Or.inl h2))
    · exact hbd p (List.mem_append.mpr (Or.inr h1))
  · rw [hhp, hhd]
    simp only [List.reverse_cons]
    refine chainT_snoc s.hd.reverse s.hp.reverse d (mv s.hdE d) hch1 (by simp [a1, a3]) ?_
    intro q hq
    rw [List.getLast?_reverse] at hq
    obtain ⟨x, xs, hx⟩ : ∃ x xs, s.hp = x :: xs := by
      cases hpp : s.hp with
      | nil => exact absurd a1 (by simp [hpp])
      | cons x xs => exact ⟨x, xs, rfl⟩
    rw [hx] at hq
    simp only [List.head?_cons, Option.some.injEq] at hq
    have hqE : s.hdE = q := by simp [St.hdE, hx, hq]
    rw [← hqE]
  · rw [htp, htd]; exact hch2

theorem tailStep_OInv {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (hI : TInv s) (hO : OInv occ s) (hd6 : d < 6) (h : tailStep occ N s d R pln ap fc = some s') :
    OInv (occ.set! s'.tlE true) s' := by
  obtain ⟨hf, hH, hT, hhp, hhd, htp, htd, hal⟩ := tailStep_spec h
  obtain ⟨hs, hocc, hnd, hbd, hch1, hch2⟩ := hO
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
  have hnx : s'.tlE = back s.tlE d := by simp [St.tlE, htp]
  have hlt := allowed_lt _ hal
  have hge := allowed_ge _ hal
  have htlne : s.tp ≠ [] := by
    intro e; rw [e] at a2; simp at a2
  have htlmem : s.tlE ∈ s.tp := by
    obtain ⟨x, xs, hx⟩ : ∃ x xs, s.tp = x :: xs := by
      cases hpp : s.tp with
      | nil => exact absurd hpp htlne
      | cons x xs => exact ⟨x, xs, rfl⟩
    simp [St.tlE, hx]
  have htlb := hbd s.tlE (List.mem_append.mpr (Or.inr htlmem))
  have hnot : ¬ (back s.tlE d ∈ s.hp ∨ back s.tlE d ∈ s.tp) := by
    intro hm
    have h1 := (hocc (back s.tlE d)).2 hm
    unfold occAt at h1
    rw [hf] at h1
    exact Bool.false_ne_true h1
  have hnotA : back s.tlE d ∉ s.hp ++ s.tp.dropLast := fun hm => by
    rcases List.mem_append.mp hm with h1 | h1
    · exact hnot (Or.inl h1)
    · exact hnot (Or.inr (List.dropLast_subset _ h1))
  rw [hnx]
  unfold OInv
  refine ⟨by rw [Array.size_set!, hs], ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [occAt_set occ _ p (by rw [hs]; exact hlt)]
    rw [htp, hhp, hocc p]
    simp only [List.mem_cons]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr (Or.inl h1)
      · rcases h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inr h2)
    · rintro (h1 | h1 | h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
  · rw [hhp, htp, List.dropLast_cons_of_ne_nil htlne]
    exact nodup_ins s.hp s.tp.dropLast _ hnd hnotA
  · intro p hp
    rw [hhp, htp] at hp
    rcases List.mem_append.mp hp with h1 | h1
    · exact hbd p (List.mem_append.mpr (Or.inl h1))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨by omega, hlt⟩
      · exact hbd p (List.mem_append.mpr (Or.inr h2))
  · rw [hhp, hhd]
    exact hch1
  · rw [htp, htd]
    refine chainT_cons s.tp s.td _ d hch2 htlne ?_
    have hm : mv (back s.tlE d) d = s.tlE := (mv_cancel s.tlE d (by omega) hd6).2
    rw [hm]
    unfold St.tlE
    exact headD_eq _ htlne _ _ |> fun e => e


theorem getD_app_left' (X Y : List Nat) (k d : Nat) (h : k < X.length) : (X ++ Y).getD k d = X.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem init_OInv : OInv ((Array.replicate NS false).set! ORG true)
    ⟨0, 0, [ORG], [], [ORG], [], ⟨0, 0, 0⟩, [], 0⟩ := by
  have hlt : ORG < (Array.replicate NS false).size := by simp [NS, ORG]
  refine ⟨by simp [NS], ?_, by simp, ?_, trivial, trivial⟩
  · intro p
    rw [occAt_set _ _ _ hlt, occAt_replicate]
    simp
  · intro p hp
    simp at hp
    subst hp
    exact ⟨by simp [ORG], by simp [ORG, NS]⟩

/-- the walk of a leaf: consecutive vertices of `P` are joined by the letters of `W`, cyclically -/
theorem leaf_walk (occ : Array Bool) (s : St) (c : Nat) (hI : TInv s) (hO : OInv occ s)
    (hc : mv s.hdE c = s.tlE) :
    ∀ k < (s.hd.reverse ++ c :: s.td).length,
      mv ((s.hp.reverse ++ s.tp.dropLast).getD k 0) ((s.hd.reverse ++ c :: s.td).getD k 0)
        = (s.hp.reverse ++ s.tp.dropLast).getD ((k + 1) % (s.hd.reverse ++ c :: s.td).length) 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
  obtain ⟨_, _, _, _, hA, hT⟩ := hO
  have htpne : s.tp ≠ [] := by intro e; rw [e] at a2; simp at a2
  have hlenW : (s.hd.reverse ++ c :: s.td).length = s.H + 1 + s.T := by
    simp only [List.length_append, List.length_reverse, List.length_cons, a3, a4]; omega
  have hlenP : (s.hp.reverse ++ s.tp.dropLast).length = s.H + 1 + s.T := by
    simp only [List.length_append, List.length_reverse, List.length_dropLast, a1, a2]; omega
  have hglue : ChainT (s.hp.reverse ++ s.tp) (s.hd.reverse ++ c :: s.td) := by
    refine chainT_glue s.hd.reverse s.hp.reverse s.tp s.td c hA ?_ htpne ?_ hT
    · simp [a1, a3]
    · intro q hq
      rw [List.getLast?_reverse] at hq
      obtain ⟨x, xs, hx⟩ : ∃ x xs, s.hp = x :: xs := by
        cases hpp : s.hp with
        | nil => exact absurd a1 (by simp [hpp])
        | cons x xs => exact ⟨x, xs, rfl⟩
      rw [hx] at hq
      simp only [List.head?_cons, Option.some.injEq] at hq
      have hqE : s.hdE = q := by simp [St.hdE, hx, hq]
      rw [← hqE, hc]
      show s.tp.headD ORG = s.tp.headD 0
      exact headD_eq _ htpne _ _
  have hPext : (s.hp.reverse ++ s.tp.dropLast) ++ [ORG] = s.hp.reverse ++ s.tp := by
    rw [List.append_assoc, dropLast_snoc_ORG s.tp a6]
  intro k hk
  have hch := chainT_getD _ _ hglue k hk
  rw [← hPext] at hch
  rw [hlenW] at hk ⊢
  rcases Nat.lt_or_ge (k + 1) (s.H + 1 + s.T) with hk1 | hk1
  · rw [Nat.mod_eq_of_lt hk1]
    have e0 : ((s.hp.reverse ++ s.tp.dropLast) ++ [ORG]).getD k 0 = (s.hp.reverse ++ s.tp.dropLast).getD k 0 :=
      getD_app_left' _ _ _ _ (by rw [hlenP]; omega)
    have e1 : ((s.hp.reverse ++ s.tp.dropLast) ++ [ORG]).getD (k + 1) 0 = (s.hp.reverse ++ s.tp.dropLast).getD (k + 1) 0 :=
      getD_app_left' _ _ _ _ (by rw [hlenP]; omega)
    rw [e0, e1] at hch
    exact hch
  · have hkn : k + 1 = s.H + 1 + s.T := by omega
    rw [hkn, Nat.mod_self]
    have hP0 : (s.hp.reverse ++ s.tp.dropLast).getD 0 0 = ORG := by
      rw [getD_app_left' _ _ _ _ (by simp [a1])]
      exact reverse_getD_ORG _ a5
    rw [hkn] at hch
    have eORG : ((s.hp.reverse ++ s.tp.dropLast) ++ [ORG]).getD (s.H + 1 + s.T) 0 = ORG := by
      rw [← hlenP]; simp
    rw [eORG] at hch
    have e0 : ((s.hp.reverse ++ s.tp.dropLast) ++ [ORG]).getD k 0 = (s.hp.reverse ++ s.tp.dropLast).getD k 0 :=
      getD_app_left' _ _ _ _ (by rw [hlenP]; omega)
    rw [e0] at hch
    rw [hP0]
    exact hch


/-- a finished word of the search: a leaf occupancy and positions for which `leafOk` holds, the occupancy is exactly the
    positions, and the word has no adjacent reversal and no same-axis U-turn -/
def QL (w : List Nat) : Prop :=
  ∃ (occ : Array Bool) (pos : Array Nat), leafOk occ w pos = true ∧
    (∀ p, occAt occ p = true ↔ p ∈ pos.toList) ∧ NoAdj w ∧ NoSameUTurn w

theorem closeLeaf_QL (N : Nat) (hN3 : 3 ≤ N) (occ : Array Bool) (s : St) (acc : Acc) (w : List Nat)
    (hI : TInv s) (hO : OInv occ s) (hlen : s.H + s.T + 1 = N)
    (h : w ∈ (closeLeaf occ s acc).out) : w ∈ acc.out ∨ QL w := by
  unfold closeLeaf at h
  dsimp only at h
  split at h
  · exact Or.inl h
  · rename_i c hfind
    have hcmem := List.mem_of_find?_eq_some hfind
    have hc6 : c < 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcmem
      rcases hcmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hcm : mv s.hdE c = s.tlE := by
      have := List.find?_some hfind
      simpa using this
    split at h
    · rename_i hok
      simp only [List.mem_cons] at h
      rcases h with h | h
      · subst h
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
        obtain ⟨hsz, hocc, hnd, hbd, hchH, hchT⟩ := hO
        have hlenW : (s.hd.reverse ++ c :: s.td).length = s.H + 1 + s.T := by
          simp only [List.length_append, List.length_reverse, List.length_cons, a3, a4]; omega
        have hlenP : (s.hp.reverse ++ s.tp.dropLast).length = s.H + 1 + s.T := by
          simp only [List.length_append, List.length_reverse, List.length_dropLast, a1, a2]; omega
        have hl : (s.hp.reverse ++ s.tp.dropLast).length = (s.hd.reverse ++ c :: s.td).length := by
          rw [hlenP, hlenW]
        have hP : (s.hp.reverse ++ s.tp.dropLast).Nodup :=
          ((List.Perm.append_right _ (List.reverse_perm _)).nodup_iff).mpr hnd
        have hpos : ∀ x ∈ s.hp.reverse ++ s.tp.dropLast, 4096 ≤ x := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h1
          · exact (hbd x (List.mem_append.mpr (Or.inl (List.mem_reverse.mp h1)))).1
          · exact (hbd x (List.mem_append.mpr (Or.inr (List.dropLast_subset _ h1)))).1
        have hW6 : ∀ x ∈ s.hd.reverse ++ c :: s.td, x < 6 := by
          intro x hx
          simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hx
          rcases hx with h1 | h1 | h1
          · exact a7 x h1
          · rw [h1]; exact hc6
          · exact a8 x h1
        have hL3 : 3 ≤ (s.hd.reverse ++ c :: s.td).length := by rw [hlenW]; omega
        have hwalk := leaf_walk occ s c ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ ⟨hsz, hocc, hnd, hbd, hchH, hchT⟩ hcm
        obtain ⟨hna, hnu⟩ := noAdj_noU _ _ hl hP hpos hW6 hL3 hwalk
        right
        refine ⟨occ, (s.hp.reverse ++ s.tp.dropLast).toArray, hok, ?_, hna, hnu⟩
        intro p
        rw [List.toList_toArray, hocc p]
        have htp' : s.tp = s.tp.dropLast ++ [ORG] := (dropLast_snoc_ORG s.tp a6).symm
        have hORGhp : ORG ∈ s.hp := List.mem_of_getLast? a5
        simp only [List.mem_append, List.mem_reverse]
        constructor
        · rintro (h1 | h1)
          · exact Or.inl h1
          · rw [htp'] at h1
            rcases List.mem_append.mp h1 with h2 | h2
            · exact Or.inr h2
            · rw [List.mem_singleton] at h2
              rw [h2]; exact Or.inl hORGhp
        · rintro (h1 | h1)
          · exact Or.inl h1
          · exact Or.inr (List.dropLast_subset _ h1)
      · exact Or.inl h
    · exact Or.inl h

theorem stepOpt_OInv (cfg : Cfg) (side fuel : Nat) (occ : Array Bool) (s s' : St) (d : Nat)
    (hI : TInv s) (hO : OInv occ s) (hd6 : d < 6) (h : stepOpt cfg side fuel occ s d = some s') :
    OInv (occ.set! (if side == 0 then s'.hdE else s'.tlE) true) s' := by
  unfold stepOpt at h
  by_cases hsd : side == 0
  · rw [if_pos hsd] at h
    rw [if_pos hsd]
    exact headStep_OInv hI hO h
  · rw [if_neg hsd] at h
    rw [if_neg hsd]
    exact tailStep_OInv hI hO hd6 h

theorem stepOpt_len (cfg : Cfg) (side fuel : Nat) (occ : Array Bool) (s s' : St) (d : Nat)
    (h : stepOpt cfg side fuel occ s d = some s') : s'.H + s'.T = s.H + s.T + 1 := by
  unfold stepOpt at h
  by_cases hsd : side == 0
  · rw [if_pos hsd] at h
    obtain ⟨_, hH, hT, _⟩ := headStep_spec h
    omega
  · rw [if_neg hsd] at h
    obtain ⟨_, hH, hT, _⟩ := tailStep_spec h
    omega

/-- the statement of `dfs` at fuel f, for states of length N - f -/
def PQ (cfg : Cfg) (N f : Nat) : Prop :=
  ∀ (occ : Array Bool) (s : St) (acc : Acc) (w : List Nat), TInv s → OInv occ s → s.H + s.T + f = N →
    w ∈ (L42.dfs cfg f occ s acc).2.out → w ∈ acc.out ∨ QL w

theorem childRes_QL (cfg : Cfg) (f N : Nat) (ihP : PQ cfg N f) (occ1 : Array Bool) (s' : St) (acc : Acc)
    (w : List Nat) (hI : TInv s') (hO : OInv occ1 s') (hlen : s'.H + s'.T + f = N)
    (h : w ∈ (TreeL42.childRes cfg f occ1 s' acc).2.out) : w ∈ acc.out ∨ QL w := by
  unfold TreeL42.childRes at h
  unfold PQ at ihP
  split at h
  · dsimp only at h
    split at h
    · exact Or.inl h
    · rcases ihP occ1 s' _ w hI hO hlen h with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
  · rcases ihP occ1 s' acc w hI hO hlen h with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'

theorem dfsStep_QL (cfg : Cfg) (side f N : Nat) (s : St) (ihP : PQ cfg N f) (occ : Array Bool) (acc : Acc)
    (d : Nat) (w : List Nat) (hI : TInv s) (hO : OInv occ s) (hd6 : d < 6) (hlen : s.H + s.T + (f + 1) = N)
    (h : w ∈ (TreeL42.dfsStep cfg side f s (occ, acc) d).2.out) : w ∈ acc.out ∨ QL w := by
  unfold TreeL42.dfsStep at h
  dsimp only at h
  split at h
  · exact Or.inl h
  · next s' hs =>
    have hI' := TreeL42.stepOpt_TInv hI hd6 hs
    have hO' := stepOpt_OInv cfg side f occ s s' d hI hO hd6 hs
    have hlen' : s'.H + s'.T + f = N := by have := stepOpt_len cfg side f occ s s' d hs; omega
    split at h
    · exact Or.inl h
    · exact childRes_QL cfg f N ihP _ s' { acc with nodes := acc.nodes + 1 } w hI' hO' hlen' h

theorem PQ_all (cfg : Cfg) (N : Nat) (hN3 : 3 ≤ N) : ∀ f, PQ cfg N f := by
  intro f
  unfold PQ
  induction f with
  | zero =>
    intro occ s acc w _ _ _ h
    rw [L42.dfs] at h
    exact Or.inl h
  | succ f ih =>
    intro occ s acc w hI hO hlen h
    rw [TreeL42.dfs_succ] at h
    split at h
    · rename_i hf0
      have hlen1 : s.H + s.T + 1 = N := by
        have : f = 0 := by simpa using hf0
        subst this; simpa using hlen
      exact closeLeaf_QL N hN3 occ s acc w hI hO hlen1 h
    · dsimp only at h
      split at h
      · exact Or.inl h
      · rw [TreeL42.mem_fold cfg _ f s (TreeL42.dfs_out_append cfg f) (TreeL42.dfs_occ cfg f)] at h
        rcases h with h | ⟨d, hd, hw⟩
        · exact Or.inl h
        · have hd6 : d < 6 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rcases dfsStep_QL cfg _ f N s ih _ emptyAcc d w hI hO hd6 hlen hw with h' | h'
          · simp [TreeL42.emptyAcc_out] at h'
          · exact Or.inr h'

theorem searchPart_QL (cfg : Cfg) (hN3 : 3 ≤ cfg.N) (w : List Nat) (h : w ∈ (L42.searchPart cfg).out) :
    QL w := by
  unfold L42.searchPart at h
  have hI0 : TInv ⟨0, 0, [ORG], [], [ORG], [], ⟨0, 0, 0⟩, [], 0⟩ := by
    unfold TInv
    refine ⟨rfl, rfl, rfl, rfl, by simp [ORG], by simp [ORG], by simp, by simp, ?_⟩
    intro h0
    exact absurd h0 (by decide)
  rcases PQ_all cfg cfg.N hN3 cfg.N _ _ _ w hI0 init_OInv (by simp) h with h' | h'
  · simp [TreeL42.emptyAcc_out] at h'
  · exact h'


/-- **Task 1 result.** Every word of the L42 search output (with `cfg.N >= 3`) has a leaf occupancy `occ` and
    positions `pos` with `leafOk`, the occupancy is exactly the positions, and the full_ok list model holds
    (DMON4, counts, `NoBack`, and every curtain pair). No named hypotheses. -/
theorem searchPart_model (cfg : Cfg) (hN3 : 3 ≤ cfg.N) (w : List Nat) (h : w ∈ (L42.searchPart cfg).out) :
    ∃ (occ : Array Bool) (pos : Array Nat), leafOk occ w pos = true ∧
      (∀ p, occAt occ p = true ↔ p ∈ pos.toList) ∧
      (w.getD 0 0 < rv (w.getD (w.length - 1) 0) ∧
       (Lean42.Spec.countAxis 2 w ≤ Lean42.Spec.countAxis 1 w ∧ Lean42.Spec.countAxis 1 w ≤ Lean42.Spec.countAxis 0 w) ∧
       NoBack w ∧ ∀ j, j < w.length → PairOk occ w pos j) := by
  obtain ⟨occ, pos, hok, hocc, hna, hnu⟩ := searchPart_QL cfg hN3 w h
  exact ⟨occ, pos, hok, hocc, full_ok_model_of_leafOk occ w pos hok hnu hna⟩

end U2rsLeaf
