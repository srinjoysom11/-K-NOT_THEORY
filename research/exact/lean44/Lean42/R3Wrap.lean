/-
  Lean42.R3Wrap -- the R3 move for three pairs of adjacent events placed anywhere in the cyclic code
  (DELTA_TO_R.md, 2.1, cyclic wrappers; used by the step FX).

  `R3Hyp a1 a2 b1 b2 c1 c2 x y z` collects the hypotheses of `R3a`/`R3b` of `Gauss.lean` for the top pair `a`, the middle
  pair `b` and the bottom pair `c`.  `colEq_R3_any`: if the three pairs occur in the code in any order, exchanging the two
  events of each pair does not change the number of colourings.  The code is rotated so that the top pair comes first;
  then the order of the other two pairs decides between `R3a` and `R3b`.
-/
import Lean42.R2Pairs

namespace Lean42
open Quandles

section r3
variable {ν : Type} [DecidableEq ν]

/-- the hypotheses of an R3 move (top pair `a`, middle pair `b`, bottom pair `c`) -/
structure R3Hyp (a1 a2 b1 b2 c1 c2 : GEv ν) (x y z : ν) : Prop where
  hxy : x ≠ y
  hxz : x ≠ z
  hyz : y ≠ z
  hA1 : a1.over = true
  hA2 : a2.over = true
  hA : (a1.cid = x ∧ a2.cid = y) ∨ (a1.cid = y ∧ a2.cid = x)
  hB : (b1.over = false ∧ b1.cid = x ∧ b2.over = true ∧ b2.cid = z) ∨
    (b1.over = true ∧ b1.cid = z ∧ b2.over = false ∧ b2.cid = x)
  hC1 : c1.over = false
  hC2 : c2.over = false
  hC : (c1.cid = y ∧ c2.cid = z) ∨ (c1.cid = z ∧ c2.cid = y)
  hsign : ((if b1.over = false then b1.pos else b2.pos) = (if c1.cid = y then c1.pos else c2.pos)) ↔
    (decide (b1.over = false) = decide (c1.cid = y))

/-- the code with three pairs at given places -/
def code3 (L1 L2 L3 L4 : List (GEv ν)) (u1 u2 v1 v2 w1 w2 : GEv ν) : List (GEv ν) :=
  L1 ++ u1 :: u2 :: (L2 ++ v1 :: v2 :: (L3 ++ w1 :: w2 :: L4))

omit [DecidableEq ν] in
theorem code3_rotate (L1 L2 L3 L4 : List (GEv ν)) (u1 u2 v1 v2 w1 w2 : GEv ν) :
    (code3 L1 L2 L3 L4 u1 u2 v1 v2 w1 w2).rotate (L1.length + 2 + L2.length) =
      code3 [] L3 (L4 ++ L1) L2 v1 v2 w1 w2 u1 u2 := by
  have : code3 L1 L2 L3 L4 u1 u2 v1 v2 w1 w2 = (L1 ++ u1 :: u2 :: L2) ++ (v1 :: v2 :: (L3 ++ w1 :: w2 :: L4)) := by
    simp [code3]
  rw [this]
  have hl : (L1 ++ u1 :: u2 :: L2).length = L1.length + 2 + L2.length := by simp; omega
  rw [← hl, List.rotate_append_length_eq]
  simp [code3]

/-- rotation: an R3 move with the second pair in front gives the R3 move -/
theorem colEq_code3_rot (L1 L2 L3 L4 : List (GEv ν)) (u1 u2 v1 v2 w1 w2 : GEv ν)
    (h : ColEq (code3 [] L3 (L4 ++ L1) L2 v1 v2 w1 w2 u1 u2) (code3 [] L3 (L4 ++ L1) L2 v2 v1 w2 w1 u2 u1)) :
    ColEq (code3 L1 L2 L3 L4 u1 u2 v1 v2 w1 w2) (code3 L1 L2 L3 L4 u2 u1 v2 v1 w2 w1) := by
  have h1 := colEq_rotate (code3 L1 L2 L3 L4 u1 u2 v1 v2 w1 w2) (L1.length + 2 + L2.length)
  have h2 := colEq_rotate (code3 L1 L2 L3 L4 u2 u1 v2 v1 w2 w1) (L1.length + 2 + L2.length)
  rw [code3_rotate] at h1 h2
  exact h1.trans (h.trans h2.symm)

theorem colEq_R3a (X Y Z W : List (GEv ν)) (a1 a2 b1 b2 c1 c2 : GEv ν) (x y z : ν) (h : R3Hyp a1 a2 b1 b2 c1 c2 x y z)
    (hrest : ∀ e ∈ X ++ (Y ++ (Z ++ W)), e.cid ≠ x ∧ e.cid ≠ y ∧ e.cid ≠ z) :
    ColEq (code3 X Y Z W a1 a2 b1 b2 c1 c2) (code3 X Y Z W a2 a1 b2 b1 c2 c1) :=
  fun _ => R3a X Y Z W a1 a2 b1 b2 c1 c2 x y z h.hxy h.hxz h.hyz h.hA1 h.hA2 h.hA h.hB h.hC1 h.hC2 h.hC h.hsign hrest

theorem colEq_R3b (X Y Z W : List (GEv ν)) (a1 a2 b1 b2 c1 c2 : GEv ν) (x y z : ν) (h : R3Hyp a1 a2 b1 b2 c1 c2 x y z)
    (hrest : ∀ e ∈ X ++ (Y ++ (Z ++ W)), e.cid ≠ x ∧ e.cid ≠ y ∧ e.cid ≠ z) :
    ColEq (code3 X Y Z W a1 a2 c1 c2 b1 b2) (code3 X Y Z W a2 a1 c2 c1 b2 b1) :=
  fun _ => R3b X Y Z W a1 a2 b1 b2 c1 c2 x y z h.hxy h.hxz h.hyz h.hA1 h.hA2 h.hA h.hB h.hC1 h.hC2 h.hC h.hsign hrest

/-- **R3 anywhere.**  Three pairs `p`, `q`, `s` in this order in the code, with the roles top, middle, bottom in any
    assignment. -/
theorem colEq_R3_any (L1 L2 L3 L4 : List (GEv ν)) (p1 p2 q1 q2 s1 s2 : GEv ν) (x y z : ν)
    (hrest : ∀ e ∈ L1 ++ (L2 ++ (L3 ++ L4)), e.cid ≠ x ∧ e.cid ≠ y ∧ e.cid ≠ z)
    (h : R3Hyp p1 p2 q1 q2 s1 s2 x y z ∨ R3Hyp p1 p2 s1 s2 q1 q2 x y z ∨ R3Hyp q1 q2 s1 s2 p1 p2 x y z ∨
      R3Hyp q1 q2 p1 p2 s1 s2 x y z ∨ R3Hyp s1 s2 p1 p2 q1 q2 x y z ∨ R3Hyp s1 s2 q1 q2 p1 p2 x y z) :
    ColEq (code3 L1 L2 L3 L4 p1 p2 q1 q2 s1 s2) (code3 L1 L2 L3 L4 p2 p1 q2 q1 s2 s1) := by
  have hr1 : ∀ e ∈ [] ++ (L3 ++ ((L4 ++ L1) ++ L2)), e.cid ≠ x ∧ e.cid ≠ y ∧ e.cid ≠ z := by
    intro e he; apply hrest; simp only [List.nil_append, List.mem_append] at he ⊢; tauto
  have hr2 : ∀ e ∈ [] ++ ((L4 ++ L1) ++ ((L2 ++ []) ++ L3)), e.cid ≠ x ∧ e.cid ≠ y ∧ e.cid ≠ z := by
    intro e he; apply hrest; simp only [List.nil_append, List.mem_append] at he ⊢; tauto
  rcases h with h | h | h | h | h | h
  · exact colEq_R3a L1 L2 L3 L4 _ _ _ _ _ _ x y z h hrest
  · exact colEq_R3b L1 L2 L3 L4 _ _ _ _ _ _ x y z h hrest
  · exact colEq_code3_rot _ _ _ _ _ _ _ _ _ _ (colEq_R3a [] L3 (L4 ++ L1) L2 _ _ _ _ _ _ x y z h hr1)
  · exact colEq_code3_rot _ _ _ _ _ _ _ _ _ _ (colEq_R3b [] L3 (L4 ++ L1) L2 _ _ _ _ _ _ x y z h hr1)
  · refine colEq_code3_rot _ _ _ _ _ _ _ _ _ _ (colEq_code3_rot _ _ _ _ _ _ _ _ _ _ ?_)
    exact colEq_R3a [] (L4 ++ L1) (L2 ++ []) L3 _ _ _ _ _ _ x y z h hr2
  · refine colEq_code3_rot _ _ _ _ _ _ _ _ _ _ (colEq_code3_rot _ _ _ _ _ _ _ _ _ _ ?_)
    exact colEq_R3b [] (L4 ++ L1) (L2 ++ []) L3 _ _ _ _ _ _ x y z h hr2

end r3

end Lean42
