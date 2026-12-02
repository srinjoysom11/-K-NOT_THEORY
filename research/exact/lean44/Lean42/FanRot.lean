/-
  Lean42.FanRot -- rotating the edge list of a polygon does not change its colouring counts.

  `gevs_rotate` says that rotating the edge list by one rotates the Gauss code; a rotated Gauss code has the same
  colouring counts (`colEq_rotate`).  Iterating gives `colEq_gevs_swap`: the edge lists `A ++ B` and `B ++ A` have
  the same colouring counts.  The fan uses it to bring the two edges of a merge to the front of the list.
-/
import Lean42.FanMerge

set_option autoImplicit false

namespace Lean42

variable {α β : ℚ}

theorem pd_perm {L L' : List Edge} (h : L.Perm L') (hd : ParDistinct α β L) : ParDistinct α β L' := by
  intro e he
  have := hd e (h.mem_iff.2 he)
  unfold evOn at this ⊢
  exact ((h.filterMap _).map Prod.fst).nodup_iff.1 this

theorem colEq_gevs_rotN (es : List Edge) (hd : ParDistinct α β es) :
    ∀ n : ℕ, ColEq (gevs α β es) (gevs α β (es.rotate n))
  | 0 => by simp only [List.rotate_zero]; exact ColEq.refl _
  | n + 1 => by
    have ih := colEq_gevs_rotN es hd n
    have hd' : ParDistinct α β (es.rotate n) := pd_perm (List.rotate_perm es n).symm hd
    obtain ⟨k, hk⟩ := gevs_rotate α β (es.rotate n) hd'
    rw [List.rotate_rotate] at hk
    rw [hk]
    exact ih.trans (colEq_rotate _ k)

/-- **Swapping the two parts of an edge list.** -/
theorem colEq_gevs_swap (A B : List Edge) (hd : ParDistinct α β (A ++ B)) :
    ColEq (gevs α β (A ++ B)) (gevs α β (B ++ A)) := by
  have := colEq_gevs_rotN (A ++ B) hd A.length
  rwa [List.rotate_append_length_eq] at this

end Lean42
