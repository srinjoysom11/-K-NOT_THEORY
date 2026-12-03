/-
  L42.Face.Insert -- the first step of the face argument: the first letter l of the arc is pushed down.

  The word  pre ++ l :: rest  becomes  pre ++ 5 :: l :: 4 :: rest  (go down, do l one level lower, come
  back up).  This is the inverse of a U-turn removal, so it needs `UIns` (the class is closed under it)
  and the proof that the longer word is a polygon.  It is a polygon because its two new vertices lie in
  the level z0 - 1 below the lowest level z0 of the old polygon.
-/
import L42.Face.Steps

namespace L42.Face
open Lean42.Spec

theorem nodup_ins2 {A Y : List V3} {a p q : V3} (h : (A ++ a :: Y).Nodup) (hp : p ∉ A ++ a :: Y)
    (hq : q ∉ A ++ a :: Y) (hpq : p ≠ q) : (A ++ a :: p :: q :: Y).Nodup := by
  have e1 : (A ++ [a] ++ p :: q :: Y).Perm (p :: (A ++ [a] ++ q :: Y)) := List.perm_middle
  have e2 : (A ++ [a] ++ q :: Y).Perm (q :: (A ++ [a] ++ Y)) := List.perm_middle
  have e : A ++ a :: p :: q :: Y = A ++ [a] ++ p :: q :: Y := by simp
  have e' : A ++ a :: Y = A ++ [a] ++ Y := by simp
  rw [e, e1.nodup_iff, List.nodup_cons]
  rw [e'] at h hp hq
  refine ⟨fun hm => ?_, ?_⟩
  · have := e2.subset hm
    simp only [List.mem_cons] at this
    rcases this with this | this
    · exact hpq this
    · exact hp this
  · rw [e2.nodup_iff, List.nodup_cons]
    exact ⟨hq, h⟩

theorem polygon_in {pre rest : List Nat} {l : Nat} (hl : l < 4)
    (hw : IsPolygon (pre ++ l :: rest))
    (hpre : ∀ x ∈ vsetFrom 0 pre, (sumV pre).z ≤ x.z)
    (hrest : ∀ x ∈ vsetFrom (sumV pre + unit l) rest, (sumV pre).z ≤ x.z) :
    IsPolygon (pre ++ 5 :: l :: rev 5 :: rest) := by
  obtain ⟨h4, hlet, hc, hnd⟩ := hw
  have r5 : rev 5 = 4 := by decide
  rw [r5]
  have hW : pre ++ 5 :: l :: 4 :: rest = pre ++ 5 :: ([l] ++ 4 :: rest) := by simp
  refine ⟨by simp at h4 ⊢; omega, ?_, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_append, List.mem_cons] at hd
    rcases hd with hd | hd | hd | hd | hd
    · exact hlet d (by simp [hd])
    · omega
    · omega
    · omega
    · exact hlet d (by simp [hd])
  · rw [vtx_eq_sumV_take _ _ (Nat.le_refl _), List.take_length]
    have hc' : sumV (pre ++ l :: rest) = 0 := by
      rw [vtx_eq_sumV_take _ _ (Nat.le_refl _), List.take_length] at hc
      exact hc
    apply V3.ext'
    · have := congrArg V3.x hc'
      simp [sumV_append, unit] at this ⊢
      omega
    · have := congrArg V3.y hc'
      simp [sumV_append, unit] at this ⊢
      omega
    · have := congrArg V3.z hc'
      simp [sumV_append, unit] at this ⊢
      omega
  · rw [hW, vset_block]
    have hv : vset (pre ++ l :: rest) = vsetFrom 0 pre ++ (sumV pre :: vsetFrom (sumV pre + unit l) rest) := by
      rw [vset_eq, vsetFrom_append, v3_zero_add]
      have : vsetFrom (sumV pre) (l :: rest) = sumV pre :: vsetFrom (sumV pre + unit l) rest := by
        unfold vsetFrom
        rw [vertsFrom, List.dropLast_cons_of_ne_nil (vertsFrom_ne_nil _ _)]
      rw [this]
    rw [hv] at hnd
    have e1 : vsetFrom (sumV pre + unit 5) [l] = [sumV pre + unit 5] := by
      simp [vsetFrom, vertsFrom]
    have e2 : sumV [l] = unit l := by simp [v3_add_zero]
    rw [e1, e2]
    have hz5 : (unit 5).z = -1 := by decide
    have hzl : (unit l).z = 0 := unit_horiz_z hl
    have hall : ∀ x ∈ vsetFrom 0 pre ++ sumV pre :: vsetFrom (sumV pre + unit l) rest,
        (sumV pre).z ≤ x.z := by
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | hx | hx
      · exact hpre x hx
      · rw [hx]; omega
      · exact hrest x hx
    have := nodup_ins2 (p := sumV pre + unit 5) (q := sumV pre + unit 5 + unit l) hnd
      (fun hm => by have := hall _ hm; simp only [V3.add_z] at this; omega)
      (fun hm => by have := hall _ hm; simp only [V3.add_z] at this; omega)
      (by
        intro hh
        have := congrArg (fun p => dot l p) hh
        simp only [dot_add, dot_unit_self (by omega : l < 6)] at this
        omega)
    simpa using this

theorem step_in {T : List Nat → Prop} (hT : KnotClass T) (hU : UIns T) {pre rest : List Nat} {l : Nat}
    (hl : l < 4) (hpre : ∀ x ∈ vsetFrom 0 pre, (sumV pre).z ≤ x.z)
    (hrest : ∀ x ∈ vsetFrom (sumV pre + unit l) rest, (sumV pre).z ≤ x.z)
    (h : T (pre ++ l :: rest)) : T (pre ++ 5 :: ([l] ++ 4 :: rest)) := by
  have hpoly := polygon_in hl (hT.polygon _ h) hpre hrest
  have := hU pre rest 5 l h hpoly (by show 5 / 2 ≠ l / 2; omega)
  have e5 : rev 5 = 4 := rfl
  simpa [e5] using this

end L42.Face
