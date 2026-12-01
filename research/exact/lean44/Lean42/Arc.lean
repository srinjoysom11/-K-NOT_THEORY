/-
  Lean42.Arc -- the events on the path edge seen from the strand (DELTA_TO_R.md, 2.5, SL').

  The crossing of a strand `e` with a path edge `e'` produces two events: one on `e` (parameter `x.s`) and one on `e'`
  (parameter `x.t`).  They have the same name and the same sign; the strand is over in one iff it is under in the other.
-/
import Lean42.Passive

namespace Lean42

theorem pd_den_swap (a b : ℚ) (e e' : Edge) :
    (pd a b e' e).2.2.1 = -(pd a b e e').2.2.1 := by
  simp only [pd]; ring

theorem prms_swap (a b : ℚ) (e e' : Edge) (h : (pd a b e e').2.2.1 ≠ 0) :
    prms a b e' e = ((prms a b e e').2, (prms a b e e').1) := by
  have h'' : (pd a b e' e).2.2.1 ≠ 0 := by rw [pd_den_swap]; exact neg_ne_zero.2 h
  have hA := h
  have hB := h''
  simp only [pd] at hA hB
  unfold prms
  simp only [pd]
  ext
  · simp only
    rw [div_eq_div_iff hB hA]
    ring
  · simp only
    rw [div_eq_div_iff hB hA]
    ring

/-- **The crossing seen from the other edge.** -/
theorem xing_swap (a b : ℚ) (e e' : Edge) (x : Xing) (h : xing a b e e' = some x)
    (hz : e.1 2 + x.s * (e.2 2 - e.1 2) ≠ e'.1 2 + x.t * (e'.2 2 - e'.1 2)) :
    ∃ y : Xing, xing a b e' e = some y ∧ y.s = x.t ∧ y.t = x.s ∧ y.eOver = !x.eOver := by
  rw [xing_unfold'] at h
  have hden : (pd a b e e').2.2.1 ≠ 0 := by
    intro h0; rw [if_pos h0] at h; simp at h
  rw [if_neg hden] at h
  have hc : 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1 ∧ 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 := by
    by_contra hn; rw [if_neg hn] at h; simp at h
  rw [if_pos hc] at h
  rw [xing_unfold', if_neg (by rw [pd_den_swap]; exact neg_ne_zero.2 hden), prms_swap a b e e' hden]
  simp only
  rw [if_pos ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩]
  by_cases hlt : e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2) < e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2)
  · rw [if_pos hlt] at h
    have hx := Option.some.inj h
    subst hx
    have hn : ¬ (e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2) <
        e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2)) := not_lt.2 hlt.le
    rw [if_neg hn]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rw [if_neg hlt] at h
    have hx := Option.some.inj h
    subst hx
    have hn : e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2) <
        e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2) := by
      rcases lt_trichotomy (e.1 2 + (prms a b e e').1 * (e.2 2 - e.1 2))
          (e'.1 2 + (prms a b e e').2 * (e'.2 2 - e'.1 2)) with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hz
      · exact absurd h1 hlt
    rw [if_pos hn]
    exact ⟨_, rfl, rfl, rfl, rfl⟩


theorem nonAdj_symm (e e' : Edge) : nonAdj e' e = nonAdj e e' := by
  unfold nonAdj
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => h1 h.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => h1 h.symm, h3, h2⟩

/-- **The event on the other edge of a crossing.** -/
theorem ev1_swap (a b : ℚ) (e e' : Edge) (hna : nonAdj e e' = true) (x : Xing) (hx : xing a b e e' = some x)
    (hz : e.1 2 + x.s * (e.2 2 - e.1 2) ≠ e'.1 2 + x.t * (e'.2 2 - e'.1 2)) :
    ev1 a b e' e = some (x.t, ⟨if x.eOver then (e, e') else (e', e), !x.eOver, x.pos⟩) := by
  obtain ⟨y, hy, hys, hyt, hyo⟩ := xing_swap a b e e' x hx hz
  have hna' : nonAdj e' e = true := by rw [nonAdj_symm]; exact hna
  rw [ev1_of_xing a b e' e hna' y hy, hys]
  have hdx := (xing_data a b e e' x hx).2
  have hdy := (xing_data a b e' e y hy).2
  have hden : (pd a b e e').2.2.1 ≠ 0 := by
    intro h0
    rw [xing_unfold', if_pos h0] at hx
    simp at hx
  have hden' : (pd a b e' e).2.2.1 = -(pd a b e e').2.2.1 := pd_den_swap a b e e'
  have hpos : y.pos = x.pos := by
    rw [hdx, hdy, hyo, hden']
    rcases lt_or_gt_of_ne hden with h | h
    · cases x.eOver <;> simp [h, not_lt.2 h.le, neg_pos.2 h]
    · cases x.eOver <;> simp [h, not_lt.2 h.le, neg_pos, not_lt.2 (neg_nonpos.2 h.le)]
  rw [hpos, hyo]
  cases x.eOver <;> rfl

end Lean42
