/- A test that the statements about polygons are not empty: a polygon with 14 edges (not knotted) that has a
`Full` chain of two cells. -/
import Lattice.PolygonBound

namespace Lattice.Polygon

theorem next_eq {n : ℕ} [NeZero n] (P : Polygon n) (c d : P.Cell') (k : ℕ) (e : d.1 = c.1 + 1 + k)
    (v : ∀ j < k, ¬P.hor (c.1+1+j)) : P.next c = d := by
  refine Subtype.ext ?_
  have l : P.len c.1 = k := by
    unfold len
    exact (Nat.find_eq_iff _).2 ⟨e ▸ d.2, v⟩
  change c.1 + 1 + P.len c.1 = d.1
  rw [l, e]

/-- `eeneesuwwnwwsd` -/
def example14 : Polygon 14 where
  w := ![0,0,2,0,0,3,4,1,1,2,1,1,3,5]
  two_lt := by omega
  closes := by decide
  simple := by decide +kernel
  uturn := by decide
  box := by decide +kernel

private def E (i : ZMod 14) (h : (example14.w i).val < 4 := by decide) : example14.Cell' := ⟨i, h⟩

private theorem nx (a b : ZMod 14) (ha : (example14.w a).val < 4) (hb : (example14.w b).val < 4)
    (h : b = a + 1) : example14.next ⟨a, ha⟩ = ⟨b, hb⟩ :=
  next_eq _ _ _ 0 (by rw [Nat.cast_zero, add_zero]; exact h) (fun j hj => absurd hj (Nat.not_lt_zero j))

private theorem n0 : example14.next (E 0) = E 1 := nx _ _ _ _ (by decide)
private theorem n1 : example14.next (E 1) = E 2 := nx _ _ _ _ (by decide)
private theorem n2 : example14.next (E 2) = E 3 := nx _ _ _ _ (by decide)
private theorem n7 : example14.next (E 7) = E 8 := nx _ _ _ _ (by decide)
private theorem n8 : example14.next (E 8) = E 9 := nx _ _ _ _ (by decide)
private theorem n9 : example14.next (E 9) = E 10 := nx _ _ _ _ (by decide)

/-- the chain that starts at the cells of the edges 1 and 8 has two cells, and its strands separate at both
ends -/
theorem example14_full : example14.Full (E 1, E 8, true) := by
  set x : example14.State := (E 1, E 8, true) with hx
  have s1 : example14.shift x = (E 2, E 9, true) := Prod.ext n1 (Prod.ext n8 rfl)
  have s0 : example14.shift.symm x = (E 0, E 7, true) := by
    rw [Equiv.symm_apply_eq]
    refine Eq.symm (show example14.shift (E 0, E 7, true) = x from ?_)
    exact Prod.ext n0 (Prod.ext n7 rfl)
  have above : ∀ a b : example14.Cell', (example14.site a = example14.site b ∧
      2 ≤ (example14.zin b + example14.z (example14.next b).1) - (example14.zin a + example14.z (example14.next a).1) ∧
      (example14.zin b + example14.z (example14.next b).1) - (example14.zin a + example14.z (example14.next a).1) ≤ 3)
      → example14.Above a b := fun a b h => h
  have a1 : example14.Above (E 1) (E 8) := above _ _ (by rw [n1, n8]; decide +kernel)
  have a2 : example14.Above (E 2) (E 9) := above _ _ (by rw [n2, n9]; decide +kernel)
  have ahead : example14.Ahead x := by
    change example14.w (example14.next (E 1)).1 = example14.w (example14.next (E 8)).1
    rw [n1, n8]; decide
  have nb : ¬example14.Behind x := by
    change ¬((example14.w 1).opp = (example14.w 8).opp)
    decide
  have l0 : example14.Link x := ⟨a1, ahead, by rw [s1]; exact a2⟩
  have na : ¬example14.Ahead (example14.shift x) := by
    rw [s1]
    change ¬(example14.w (example14.next (E 2)).1 = example14.w (example14.next (E 9)).1)
    rw [n2, n9]; decide
  have l1 : ¬example14.Link (example14.shift x) := fun l => na l.2.1
  have size : example14.size x = 2 := by
    unfold size
    have : Nat.find (example14.exists_end x) = 1 := by
      refine (Nat.find_eq_iff _).2 ⟨by rwa [pow_one], fun j hj => ?_⟩
      have : j = 0 := by omega
      subst this
      simpa using l0
    rw [this]
  refine ⟨⟨⟨a1, Or.inl ahead⟩, fun l => ?_⟩, nb, ?_⟩
  · rw [s0] at l
    have : example14.fout (E 0) = example14.fo true (E 7) := l.2.1
    change example14.w (example14.next (E 0)).1 = example14.w (example14.next (E 7)).1 at this
    rw [n0, n7] at this
    have nb' : ¬(example14.w 1 = example14.w 8) := by decide
    exact nb' this
  · rw [size]
    have : example14.st x (2-1) = example14.shift x := by
      change (example14.shift ^ 1) x = _; rw [pow_one]
    rw [this]; exact na

/-- so the chain of the model that it gives is valid and its payments are at least 30 -/
theorem example14_chain : (example14.toChain (E 1, E 8, true)).Valid :=
  example14.toChain_valid example14_full

end Lattice.Polygon
