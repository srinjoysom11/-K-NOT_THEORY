/-
  L42.Face.Steps -- the four moves of the face argument, each as a statement about a class `T` with the
  fields of `KnotClass` (and `UIns`, the inverse of the U-turn removal).

  The words are  `pre ++ 5 :: (γ ++ 4 :: rest)`:  the polygon comes along `pre` to a point A at the lowest
  level z0, goes down one level (letter 5), runs along the horizontal word γ in the level z0 - 1 and
  comes back up (letter 4) to the vertex that A would reach after sumV γ in the original word.
  The level z0 - 1 contains no other vertex of the polygon.
  * `step_in`: the first letter l of the arc is pushed down: l becomes 5, l, 4 (a U-turn insertion).
  * `step_app`: the next letter l of the arc is absorbed into the block when no letter of γ is rev l:
    one flip (4, l) -> (l, 4).
  * `step_bub`: a letter x of γ is moved to the right end of γ by flips (x, y) -> (y, x).
  * `step_cancel`: if the next letter of the arc is l and γ ends with rev l, the U-turn (rev l, 4, l)
    is removed.
  Every flip has a free corner by `free_corner` (L42.Face.Lists) and `corner_append`, `corner_swap`
  (L42.Face.Walk): the corner is a point of the level z0 - 1, and the only vertices of that level are
  those of γ, which a geodesic word never hits there.
-/
import L42.Face.Lists

namespace L42.Face
open Lean42.Spec

/-- a word along which no letter is the reverse of another: a geodesic of the lattice (all letters
    horizontal) -/
def Geo (γ : List Nat) : Prop := ∀ p ∈ γ, p < 4 ∧ ∀ q ∈ γ, q ≠ rev p

theorem Geo.congr {γ γ' : List Nat} (h : Geo γ) (e : ∀ p, p ∈ γ' ↔ p ∈ γ) : Geo γ' := by
  intro p hp
  have h1 := h p ((e p).1 hp)
  exact ⟨h1.1, fun q hq => h1.2 q ((e q).1 hq)⟩

theorem rev_rev {l : Nat} (hl : l < 6) : rev (rev l) = l := by
  rcases six l hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rev_lt {l : Nat} (hl : l < 6) : rev l < 6 := by
  rcases six l hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem axis_eq_iff {a b : Nat} (ha : a < 6) (hb : b < 6) : axis a = axis b ↔ a = b ∨ a = rev b := by
  rcases six a ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases six b hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- the inverse of `KnotClass.uturn`: inserting a U-turn into a word of the class gives a word of the
    class, when the longer word is a polygon -/
def UIns (T : List Nat → Prop) : Prop :=
  ∀ (pre post : List Nat) (a b : Nat), T (pre ++ b :: post) → IsPolygon (pre ++ a :: b :: rev a :: post) →
    axis a ≠ axis b → T (pre ++ a :: b :: rev a :: post)

/-- `UIns` is the field `insertUturn` of `KnotClass` -/
theorem uins_of {T : List Nat → Prop} (hT : KnotClass T) : UIns T := by
  intro pre post a b h hp hax
  have hd : dir (pre ++ b :: post) pre.length = b := dir_split0 pre b post
  have e : insertUturn (pre ++ b :: post) pre.length a = pre ++ a :: b :: rev a :: post := by
    unfold insertUturn
    rw [hd, List.take_left]
    have : (pre ++ b :: post).drop (pre.length + 1) = post := by
      rw [List.drop_append_eq_append_drop]; simp
    rw [this]
  have := hT.insertUturn (pre ++ b :: post) pre.length a h (by simp)
    (by rw [hd]; exact hax) (by rw [e]; exact hp)
  rwa [e] at this

/-! ## Absorbing a letter that does not turn back -/

theorem step_app {T : List Nat → Prop} (hT : KnotClass T) {pre γ R : List Nat} {l : Nat} (hl : l < 4)
    (hγ : ∀ x ∈ γ, x < 4) (hrv : rev l ∉ γ)
    (hpre : ∀ x ∈ vsetFrom 0 pre, (sumV pre).z ≤ x.z)
    (hrest : ∀ x ∈ vsetFrom (sumV pre + sumV γ) (l :: R), (sumV pre).z ≤ x.z)
    (h : T (pre ++ 5 :: (γ ++ 4 :: l :: R))) :
    T (pre ++ 5 :: ((γ ++ [l]) ++ 4 :: R)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = pre ++ 5 :: γ := ⟨_, rfl⟩
  have hW : pre ++ 5 :: (γ ++ 4 :: l :: R) = X ++ 4 :: l :: R := by simp [hX]
  rw [hW] at h
  have hsX : sumV X = sumV pre + unit 5 + sumV γ := by simp [hX, sumV_append, v3_add_assoc]
  have hlen : X.length + 1 < (X ++ 4 :: l :: R).length := by simp
  have key := hT.flip _ (X.length + 1) h (by omega) hlen
    (by
      rw [Nat.add_sub_cancel, dir_split0 X 4 (l :: R), dir_split1 X 4 l R]
      show 4 / 2 ≠ l / 2
      omega)
    (by
      rw [Nat.add_sub_cancel, vtx_split, dir_split1 X 4 l R, hsX]
      have hfc := free_corner (pre := pre) (γ := γ) (rest := l :: R)
        (c := sumV pre + unit 5 + sumV γ + unit l) hpre hrest
        (by
          simp only [V3.add_z, sumV_horiz_z hγ, unit_horiz_z hl]
          have : (unit 5).z = -1 := by decide
          omega)
        (corner_append (by omega) (fun x hx => ⟨by have := hγ x hx; omega, fun e => hrv (e ▸ hx)⟩) _)
      rw [← hW]
      exact hfc)
  rw [swapAt_split] at key
  have e2 : X ++ l :: 4 :: R = pre ++ 5 :: ((γ ++ [l]) ++ 4 :: R) := by simp [hX]
  rw [e2] at key
  exact key

/-! ## Moving a letter to the right end of the block -/

theorem step_bub {T : List Nat → Prop} (hT : KnotClass T) {pre rest : List Nat} {x : Nat}
    (hpre : ∀ y ∈ vsetFrom 0 pre, (sumV pre).z ≤ y.z) :
    ∀ (γ2 γ1 : List Nat), Geo (γ1 ++ x :: γ2) → x ∉ γ2 →
      (∀ y ∈ vsetFrom (sumV pre + sumV (γ1 ++ x :: γ2)) rest, (sumV pre).z ≤ y.z) →
      T (pre ++ 5 :: ((γ1 ++ x :: γ2) ++ 4 :: rest)) →
      T (pre ++ 5 :: (((γ1 ++ γ2) ++ [x]) ++ 4 :: rest)) := by
  intro γ2
  induction γ2 with
  | nil =>
    intro γ1 _ _ _ h
    simpa using h
  | cons y γ2' ih =>
    intro γ1 hg hx hrest h
    have hxy : x ≠ y := fun e => hx (by simp [e])
    have hyg : y ∈ γ1 ++ x :: y :: γ2' := by simp
    have hxg : x ∈ γ1 ++ x :: y :: γ2' := by simp
    have hgx := hg x hxg
    have hgy := hg y hyg
    have hyr : y ≠ rev x := hgx.2 y hyg
    have hhor : ∀ p ∈ γ1 ++ x :: y :: γ2', p < 4 := fun p hp => (hg p hp).1
    have hγ1 : ∀ p ∈ γ1, p < 4 := fun p hp => hhor p (by simp [hp])
    obtain ⟨X, hX⟩ : ∃ X, X = pre ++ 5 :: γ1 := ⟨_, rfl⟩
    have hW : pre ++ 5 :: ((γ1 ++ x :: y :: γ2') ++ 4 :: rest) = X ++ x :: y :: (γ2' ++ 4 :: rest) := by
      simp [hX]
    rw [hW] at h
    have hsX : sumV X = sumV pre + unit 5 + sumV γ1 := by simp [hX, sumV_append, v3_add_assoc]
    have key := hT.flip _ (X.length + 1) h (by omega) (by simp)
      (by
        rw [Nat.add_sub_cancel, dir_split0 X x _, dir_split1 X x y _]
        show x / 2 ≠ y / 2
        have : ¬ (x = y ∨ x = rev y) := by
          intro hh
          rcases hh with hh | hh
          · exact hxy hh
          · apply hyr
            rw [hh, rev_rev (by omega)]
        exact fun e => this ((axis_eq_iff (a := x) (b := y) (by omega) (by omega)).1 e))
      (by
        rw [Nat.add_sub_cancel, vtx_split, dir_split1 X x y _, hsX]
        have hfc := free_corner (pre := pre) (γ := γ1 ++ x :: y :: γ2') (rest := rest)
          (c := sumV pre + unit 5 + sumV γ1 + unit y) hpre hrest
          (by
            simp only [V3.add_z, sumV_horiz_z hγ1, unit_horiz_z (hhor y hyg)]
            have : (unit 5).z = -1 := by decide
            omega)
          (corner_swap (a := y) (b := x) (by have := hhor y hyg; omega) (by have := hhor x hxg; omega)
            (fun e => hxy e.symm) hyr
            (fun p hp => ⟨by have := hhor p hp; omega, hgy.2 p hp⟩)
            (fun p hp => ⟨by have := hhor p hp; omega, hgx.2 p hp⟩) _)
        rw [← hW]
        exact hfc)
    rw [swapAt_split] at key
    have e2 : X ++ y :: x :: (γ2' ++ 4 :: rest) =
        pre ++ 5 :: (((γ1 ++ [y]) ++ x :: γ2') ++ 4 :: rest) := by simp [hX]
    rw [e2] at key
    have hmem : ∀ p, p ∈ (γ1 ++ [y]) ++ x :: γ2' ↔ p ∈ γ1 ++ x :: y :: γ2' := by
      intro p; simp only [List.mem_append, List.mem_cons, List.mem_singleton]; grind
    have hg' : Geo ((γ1 ++ [y]) ++ x :: γ2') := hg.congr hmem
    have es : sumV ((γ1 ++ [y]) ++ x :: γ2') = sumV (γ1 ++ x :: y :: γ2') := by
      apply V3.ext' <;> simp [sumV_append] <;> omega
    have hrest' : ∀ q ∈ vsetFrom (sumV pre + sumV ((γ1 ++ [y]) ++ x :: γ2')) rest, (sumV pre).z ≤ q.z := by
      rw [es]; exact hrest
    have := ih (γ1 ++ [y]) hg' (fun hm => hx (List.mem_cons_of_mem _ hm)) hrest' key
    simpa using this

/-! ## Cancelling a letter against the end of the block -/

theorem step_cancel {T : List Nat → Prop} (hT : KnotClass T) {pre γ R : List Nat} {l : Nat} (hl : l < 4)
    (hlen : 6 ≤ (pre ++ 5 :: ((γ ++ [rev l]) ++ 4 :: l :: R)).length)
    (h : T (pre ++ 5 :: ((γ ++ [rev l]) ++ 4 :: l :: R))) :
    T (pre ++ 5 :: (γ ++ 4 :: R)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = pre ++ 5 :: γ := ⟨_, rfl⟩
  have hW : pre ++ 5 :: ((γ ++ [rev l]) ++ 4 :: l :: R) = X ++ rev l :: 4 :: l :: R := by simp [hX]
  rw [hW] at h hlen
  have hr : rev (rev l) = l := rev_rev (by omega)
  have hrl : rev l < 4 := by
    have : l < 6 := by omega
    unfold rev; split <;> omega
  have key := hT.uturn _ X.length h hlen (by simp) (by
      rw [dir_split1 X (rev l) 4 (l :: R), dir_split0 X (rev l) (4 :: l :: R)]
      show 4 / 2 ≠ rev l / 2
      omega)
    (by
      rw [dir_split2 X (rev l) 4 l R, dir_split0 X (rev l) (4 :: l :: R), hr])
  rw [removeUturn_split] at key
  have e : X ++ 4 :: R = pre ++ 5 :: (γ ++ 4 :: R) := by simp [hX]
  rw [e] at key
  exact key

end L42.Face
