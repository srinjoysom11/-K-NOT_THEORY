/-
  L42.Face.Lists -- list and vertex lemmas for words of the form  pre ++ 5 :: (γ ++ 4 :: rest)  ("a block that
  goes down one level, runs along γ and comes back up").  Plain Lean 4, no Mathlib.

  * `swapAt_split`, `removeUturn_split`: the moves of `KnotClass` on a word cut into pieces.
  * `vtx_eq_sumV_take`: the vertex v_k is the sum of the first k letters.
  * `free_corner`: a point one level below the lowest level z0 of the outside part of the word is not a
    vertex of the word unless it is a vertex of the block γ.  This is the "free cell" condition of every
    flip of `L42.Face.Low`: the level z0 - 1 contains no vertex but those of the block.
-/
import L42.Face.Walk

namespace L42.Face
open Lean42.Spec

/-! ## The moves on cut words -/

theorem dir_split0 (pre : List Nat) (a : Nat) (post : List Nat) : dir (pre ++ a :: post) pre.length = a := by
  induction pre with
  | nil => simp [dir]
  | cons x pre ih => simpa [dir] using ih

theorem dir_split1 (pre : List Nat) (a b : Nat) (post : List Nat) :
    dir (pre ++ a :: b :: post) (pre.length + 1) = b := by
  induction pre with
  | nil => simp [dir]
  | cons x pre ih => simpa [dir] using ih

theorem dir_split2 (pre : List Nat) (a b c : Nat) (post : List Nat) :
    dir (pre ++ a :: b :: c :: post) (pre.length + 2) = c := by
  induction pre with
  | nil => simp [dir]
  | cons x pre ih => simpa [dir] using ih

theorem swapAt_split (pre : List Nat) (a b : Nat) (post : List Nat) :
    swapAt (pre ++ a :: b :: post) (pre.length + 1) = pre ++ b :: a :: post := by
  induction pre with
  | nil => simp [swapAt, dir]
  | cons x pre ih =>
    simp only [swapAt, dir, List.length_cons, List.cons_append, Nat.add_sub_cancel,
      List.getD_cons_succ, List.set_cons_succ] at ih ⊢
    rw [ih]

theorem removeUturn_split (pre : List Nat) (a b c : Nat) (post : List Nat) :
    removeUturn (pre ++ a :: b :: c :: post) pre.length = pre ++ b :: post := by
  have h1 : dir (pre ++ a :: b :: c :: post) (pre.length + 1) = b := by
    have := dir_split1 pre a b (c :: post); exact this
  unfold removeUturn
  rw [h1]
  have e1 : (pre ++ a :: b :: c :: post).take pre.length = pre := List.take_left
  have e2 : (pre ++ a :: b :: c :: post).drop (pre.length + 3) = post := by
    rw [List.drop_append_eq_append_drop]
    simp
  rw [e1, e2]
  simp

/-! ## Vertices -/

theorem vtx_eq_sumV_take (w : List Nat) : ∀ k, k ≤ w.length → vtx w k = sumV (w.take k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [vtx_succ w k (by omega), ih (by omega)]
    have hk' : k < w.length := by omega
    rw [List.take_succ, List.getElem?_eq_getElem hk', sumV_append]
    simp [dir, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', v3_add_zero]

theorem vtx_split (pre post : List Nat) : vtx (pre ++ post) pre.length = sumV pre := by
  rw [vtx_eq_sumV_take _ _ (by simp)]
  simp [List.take_left]

theorem unit_horiz_z {d : Nat} (h : d < 4) : (unit d).z = 0 := by
  rw [unit_z]
  have h4 : d ≠ 4 := by omega
  have h5 : ¬ 5 ≤ d := by omega
  simp [h4, h5]

theorem sumV_horiz_z : ∀ {l : List Nat}, (∀ x ∈ l, x < 4) → (sumV l).z = 0
  | [], _ => by simp
  | d :: l, h => by
    have h1 := h d (by simp)
    have h2 : ∀ x ∈ l, x < 4 := fun x hx => h x (by simp [hx])
    simp [sumV_cons, V3.add_z, unit_horiz_z h1, sumV_horiz_z h2]

theorem unit_four_add_five : unit 4 + unit 5 = 0 := by decide

theorem unit_five_add_four : unit 5 + unit 4 = 0 := by decide

/-- the vertices of the word `pre ++ 5 :: (γ ++ 4 :: rest)` -/
theorem vset_block (pre γ rest : List Nat) :
    vset (pre ++ 5 :: (γ ++ 4 :: rest)) =
      vsetFrom 0 pre ++ (sumV pre :: (vsetFrom (sumV pre + unit 5) γ ++
        ((sumV pre + unit 5 + sumV γ) :: vsetFrom (sumV pre + sumV γ) rest))) := by
  rw [vset_eq, vsetFrom_append, v3_zero_add]
  have h1 : vsetFrom (sumV pre) (5 :: (γ ++ 4 :: rest)) =
      sumV pre :: vsetFrom (sumV pre + unit 5) (γ ++ 4 :: rest) := by
    unfold vsetFrom
    rw [vertsFrom, List.dropLast_cons_of_ne_nil (vertsFrom_ne_nil _ _)]
  have h2 : vsetFrom (sumV pre + unit 5 + sumV γ) (4 :: rest) =
      (sumV pre + unit 5 + sumV γ) :: vsetFrom (sumV pre + unit 5 + sumV γ + unit 4) rest := by
    unfold vsetFrom
    rw [vertsFrom, List.dropLast_cons_of_ne_nil (vertsFrom_ne_nil _ _)]
  have h3 : sumV pre + unit 5 + sumV γ + unit 4 = sumV pre + sumV γ := by
    apply V3.ext' <;> simp [unit] <;> omega
  rw [h1, vsetFrom_append, h2, h3]

/-- **Free corners.**  Let z0 be the level of the end of `pre`.  If the vertices of `pre` and of the word
    after the block lie at levels >= z0, then a point at level z0 - 1 is a vertex of the word only if it
    is a vertex of the block walk `γ` (from the point one below the end of `pre`). -/
theorem free_corner {pre γ rest : List Nat} {c : V3}
    (hpre : ∀ x ∈ vsetFrom 0 pre, (sumV pre).z ≤ x.z)
    (hrest : ∀ x ∈ vsetFrom (sumV pre + sumV γ) rest, (sumV pre).z ≤ x.z)
    (hc : c.z + 1 = (sumV pre).z) (hγ : c ∉ vertsFrom (sumV pre + unit 5) γ) :
    c ∉ vset (pre ++ 5 :: (γ ++ 4 :: rest)) := by
  rw [vset_block]
  intro hm
  simp only [List.mem_append, List.mem_cons] at hm
  rcases hm with hm | hm | hm | hm | hm
  · have := hpre c hm; omega
  · rw [hm] at hc; omega
  · apply hγ
    rw [vertsFrom_eq]
    exact List.mem_append_left _ hm
  · apply hγ
    rw [hm]; exact mem_vertsFrom_end _ _
  · have := hrest c hm; omega

end L42.Face
