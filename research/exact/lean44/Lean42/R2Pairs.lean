/-
  Lean42.R2Pairs -- R2 for two pairs of adjacent events, in either order (DELTA_TO_R.md, 2.1, cyclic wrappers).
-/
import Lean42.Rm

namespace Lean42
open Quandles

section r2
variable {ν : Type} [DecidableEq ν]

/-- **R2 with the over pair first or second.** -/
theorem colEq_R2_two (U V W : List (GEv ν)) (a1 a2 b1 b2 : GEv ν)
    (hover : (a1.over = true ∧ a2.over = true ∧ b1.over = false ∧ b2.over = false) ∨
      (a1.over = false ∧ a2.over = false ∧ b1.over = true ∧ b2.over = true))
    (hc12 : a1.cid ≠ a2.cid)
    (hb : (b1.cid = a1.cid ∧ b2.cid = a2.cid) ∨ (b1.cid = a2.cid ∧ b2.cid = a1.cid))
    (hsa : a1.pos ≠ a2.pos) (hsb : b1.pos ≠ b2.pos)
    (hrest : ∀ e ∈ U ++ (V ++ W), e.cid ≠ a1.cid ∧ e.cid ≠ a2.cid) :
    ColEq (U ++ a1 :: a2 :: (V ++ b1 :: b2 :: W)) (U ++ (V ++ W)) := by
  rcases hover with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact colEq_R2 U V W a1 a2 b1 b2 h1 h2 h3 h4 hc12 hb hsb hrest
  · -- the pair `b` is the over pair: rotate it to the front
    have hc12' : b1.cid ≠ b2.cid := by
      rcases hb with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact hc12
      · rw [e1, e2]; exact fun h => hc12 h.symm
    have hb' : (a1.cid = b1.cid ∧ a2.cid = b2.cid) ∨ (a1.cid = b2.cid ∧ a2.cid = b1.cid) := by
      rcases hb with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨e1.symm, e2.symm⟩
      · exact Or.inr ⟨e2.symm, e1.symm⟩
    have hrest' : ∀ e ∈ [] ++ ((W ++ U) ++ V), e.cid ≠ b1.cid ∧ e.cid ≠ b2.cid := by
      intro e he
      have he' : e ∈ U ++ (V ++ W) := by
        simp only [List.nil_append, List.mem_append] at he ⊢
        tauto
      obtain ⟨n1, n2⟩ := hrest e he'
      rcases hb with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨by rw [e1]; exact n1, by rw [e2]; exact n2⟩
      · exact ⟨by rw [e1]; exact n2, by rw [e2]; exact n1⟩
    have hG : (U ++ a1 :: a2 :: (V ++ b1 :: b2 :: W)).rotate (U.length + 2 + V.length) =
        [] ++ b1 :: b2 :: ((W ++ U) ++ a1 :: a2 :: V) := by
      have : U ++ a1 :: a2 :: (V ++ b1 :: b2 :: W) = (U ++ a1 :: a2 :: V) ++ (b1 :: b2 :: W) := by simp
      rw [this]
      have hl : (U ++ a1 :: a2 :: V).length = U.length + 2 + V.length := by simp; omega
      rw [← hl, List.rotate_append_length_eq]
      simp
    have hr := colEq_R2_cyc (U ++ a1 :: a2 :: (V ++ b1 :: b2 :: W)) [] (W ++ U) V (U.length + 2 + V.length) b1 b2 a1 a2
      hG h3 h4 h1 h2 hc12' hb' hsa hrest'
    refine hr.trans ?_
    have : (W ++ U) ++ V = (U ++ (V ++ W)).rotate (U.length + V.length) := by
      rw [show U ++ (V ++ W) = (U ++ V) ++ W by simp]
      rw [← List.length_append]
      rw [List.rotate_append_length_eq]
      simp
    rw [this]
    exact (colEq_rotate _ _).symm

end r2

end Lean42
