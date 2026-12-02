/-
  Lean42.FanMerge -- the merge step, the inverse of the bisection step `Lean42.stepBisect`.

  Two consecutive edges `(w, c)` and `(c, z')` with `c = w + μ (z' - w)` are merged into the single edge `(w, z')`.
  The merge does not change the code `gevs`: `stepBisect` gives the equality for the bisection, and `merge_bis` is
  its symmetric form.  The only hypothesis that `stepBisect` needs and that is not given directly is `hstr`: for
  every other edge `e`, either `e` misses the edge `(w, z')` and both halves (no crossing), or `e` crosses `(w, z')`
  in an interior point that is not the point `c` and not an end point of the halves.
-/
import Lean42.FanX
import Lean42.StepBisect

set_option autoImplicit false

namespace Lean42

section merge
variable {α β : ℚ} {w z' : Pt} {μ : ℚ}

/-- the meeting parameter of an interior crossing of `e` and `f` is a meeting of the drawings: `dpt e x.s = dpt f x.t` -/
theorem xing_dpt_eq (α β : ℚ) (e e' : Edge) (x : Xing) (h : xing α β e e' = some x) :
    dpt α β e x.s = dpt α β e' x.t := by
  unfold dpt; exact xing_point α β e e' x h

/-- the first half `(w, c)` of the edge `(w, z')` is the subsegment `[0, μ]` of it -/
theorem dpt_half_left (t : ℚ) :
    dpt α β (w, lerp3 w z' μ) t = dpt α β (w, z') (t * μ) := by
  have hwc : (w, lerp3 w z' μ) = sub (w, z') 0 μ := by simp [sub, lerp3_zero']
  rw [hwc, dpt_sub]
  congr 1
  ring

/-- the second half `(c, z')` of the edge `(w, z')` is the subsegment `[μ, 1]` of it -/
theorem dpt_half_right (t : ℚ) :
    dpt α β (lerp3 w z' μ, z') t = dpt α β (w, z') (μ + t * (1 - μ)) := by
  have hcz : (lerp3 w z' μ, z') = sub (w, z') μ 1 := by simp [sub, lerp3_one']
  rw [hcz, dpt_sub]

/-- the first half `(w, c)` meets no edge that the whole edge `(w, z')` misses -/
theorem xing_half_left (h0 : 0 < μ) (h1 : μ < 1) {e : Edge} (hG : GM α β e (w, z'))
    (hB : xing α β e (w, z') = none) : xing α β e (w, lerp3 w z' μ) = none := by
  cases hy : xing α β e (w, lerp3 w z' μ) with
  | none => rfl
  | some y =>
    exfalso
    obtain ⟨-, -, hb⟩ := xing_params α β e _ y hy
    have hm : dpt α β e y.s = dpt α β (w, z') (y.t * μ) := by
      rw [xing_dpt_eq α β e _ y hy, dpt_half_left]
    rcases hG y.s (y.t * μ) hb.1.le hb.2.1.le (mul_pos hb.2.2.1 h0).le (by nlinarith [hb.2.2.2]) hm with
      ⟨-, a1, a2, a3, a4, hd⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
    · obtain ⟨x', hx', -, -⟩ := xing_of_meet α β e (w, z') hd y.s (y.t * μ) ⟨a1, a2⟩ ⟨a3, a4⟩ hm
      rw [hB] at hx'
      simp at hx'
    · linarith [hb.2.1]
    · linarith [hb.1]

/-- the second half `(c, z')` meets no edge that the whole edge `(w, z')` misses -/
theorem xing_half_right (h0 : 0 < μ) (h1 : μ < 1) {e : Edge} (hG : GM α β e (w, z'))
    (hB : xing α β e (w, z') = none) : xing α β e (lerp3 w z' μ, z') = none := by
  cases hy : xing α β e (lerp3 w z' μ, z') with
  | none => rfl
  | some y =>
    exfalso
    obtain ⟨-, -, hb⟩ := xing_params α β e _ y hy
    have hm : dpt α β e y.s = dpt α β (w, z') (μ + y.t * (1 - μ)) := by
      rw [xing_dpt_eq α β e _ y hy, dpt_half_right]
    have hp : 0 < 1 - μ := by linarith
    rcases hG y.s (μ + y.t * (1 - μ)) hb.1.le hb.2.1.le
        (by nlinarith [mul_pos hb.2.2.1 hp]) (by nlinarith [mul_nonneg (sub_nonneg.2 hb.2.2.2.le) hp.le]) hm with
      ⟨-, a1, a2, a3, a4, hd⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
    · obtain ⟨x', hx', -, -⟩ := xing_of_meet α β e (w, z') hd y.s (μ + y.t * (1 - μ)) ⟨a1, a2⟩ ⟨a3, a4⟩ hm
      rw [hB] at hx'
      simp at hx'
    · linarith [hb.2.1]
    · linarith [hb.1]

/-- the hypotheses of `stepBisect` for the edge list `post`, with the bisected edge `(w, z')` -/
theorem merge_hstr (post : List Edge) (h0 : 0 < μ) (h1 : μ < 1)
    (hRn : (lerp3 w z' μ, z') ∉ (w, z') :: post) (hLn : (w, lerp3 w z' μ) ∉ (w, z') :: post)
    (hgm : ∀ e ∈ post, GM α β e (w, z'))
    (hz : ∀ e ∈ post, ∀ r : ℚ, 0 ≤ r → r ≤ 1 → dpt α β e r ≠ dpt α β (w, z') μ)
    (hh : ∀ e ∈ post, ∀ x : Xing, xing α β e (w, z') = some x →
      e.1 2 + x.s * (e.2 2 - e.1 2) ≠ (w, z').1 2 + x.t * ((w, z').2 2 - (w, z').1 2)) :
    ∀ e ∈ post,
      (ev1 α β e (w, z') = none ∧ ev1 α β e (w, lerp3 w z' μ) = none ∧ ev1 α β e (lerp3 w z' μ, z') = none) ∨
      (nonAdj e (w, z') = true ∧ nonAdj e (w, lerp3 w z' μ) = true ∧ nonAdj e (lerp3 w z' μ, z') = true ∧
        ∃ x : Xing, xing α β e (w, z') = some x ∧ x.t ≠ μ ∧
          e.1 2 + x.s * (e.2 2 - e.1 2) ≠ (w, z').1 2 + x.t * ((w, z').2 2 - (w, z').1 2)) := by
  intro e he
  have hG : GM α β e (w, z') := hgm e he
  have hdB : dpt α β (w, z') μ = prj α β (lerp3 w z' μ) := dpt_eq_prj (w, z') μ
  -- the point `c` is not an end point of `e`: otherwise `e` would meet `(w, z')` at the parameter `μ`
  have hc1 : lerp3 w z' μ ≠ e.1 := fun h =>
    hz e he 0 le_rfl zero_le_one (by rw [dpt_zero', hdB, h])
  have hc2 : e.2 ≠ lerp3 w z' μ := fun h =>
    hz e he 1 zero_le_one le_rfl (by rw [dpt_one', hdB, h])
  cases hx : xing α β e (w, z') with
  | none =>
    left
    exact ⟨ev1_none_of_xing _ _ _ _ hx, ev1_none_of_xing _ _ _ _ (xing_half_left h0 h1 hG hx),
      ev1_none_of_xing _ _ _ _ (xing_half_right h0 h1 hG hx)⟩
  | some x =>
    right
    obtain ⟨-, -, hb⟩ := xing_params α β e _ x hx
    have hm : dpt α β e x.s = dpt α β (w, z') x.t := xing_dpt_eq α β e _ x hx
    have hn : nonAdj e (w, z') = true := by
      rcases hG x.s x.t hb.1.le hb.2.1.le hb.2.2.1.le hb.2.2.2.le hm with
        ⟨hn, -, -, -, -, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
      · exact hn
      · exfalso; linarith [hb.2.1]
      · exfalso; linarith [hb.1]
    have hnB := hn
    unfold nonAdj at hnB
    rw [decide_eq_true_eq] at hnB
    obtain ⟨hne, hA, hB2⟩ := hnB
    have hLe : e ≠ (w, lerp3 w z' μ) := fun h => hLn (by rw [← h]; exact List.mem_cons_of_mem _ he)
    have hRe : e ≠ (lerp3 w z' μ, z') := fun h => hRn (by rw [← h]; exact List.mem_cons_of_mem _ he)
    have hnL : nonAdj e (w, lerp3 w z' μ) = true := by
      unfold nonAdj; rw [decide_eq_true_eq]; exact ⟨hLe, hA, hc1⟩
    have hnR : nonAdj e (lerp3 w z' μ, z') = true := by
      unfold nonAdj; rw [decide_eq_true_eq]; exact ⟨hRe, hc2, hB2⟩
    refine ⟨hn, hnL, hnR, x, rfl, ?_, hh e he x hx⟩
    intro hxt
    exact hz e he x.s hb.1.le hb.2.1.le (by rw [xing_dpt_eq α β e _ x hx, hxt])

end merge

/-- **Merge.** Replacing the two consecutive edges `(w, c)`, `(c, z')` by the single edge `(w, z')`, where
`c = w + μ (z' - w)` with `0 < μ < 1`, does not change the signed Gauss code up to colouring. -/
theorem merge_bis {α β : ℚ} {w z' : Pt} {μ : ℚ} (h0 : 0 < μ) (h1 : μ < 1) (hab : w ≠ z') (post : List Edge)
    (hnd : ((w, z') :: post).Nodup)
    (hRn : (lerp3 w z' μ, z') ∉ (w, z') :: post) (hLn : (w, lerp3 w z' μ) ∉ (w, z') :: post)
    (hpd : ParDistinct α β ((w, z') :: post))
    (hpd' : ParDistinct α β ((w, lerp3 w z' μ) :: (lerp3 w z' μ, z') :: post))
    (hgm : ∀ e ∈ post, GM α β e (w, z'))
    (hz : ∀ e ∈ post, ∀ r : ℚ, 0 ≤ r → r ≤ 1 → dpt α β e r ≠ dpt α β (w, z') μ)
    (hh : ∀ e ∈ post, ∀ x : Xing, xing α β e (w, z') = some x →
      e.1 2 + x.s * (e.2 2 - e.1 2) ≠ (w, z').1 2 + x.t * ((w, z').2 2 - (w, z').1 2)) :
    ColEq (gevs α β ((w, lerp3 w z' μ) :: (lerp3 w z' μ, z') :: post)) (gevs α β ((w, z') :: post)) := by
  have cfg : BisCfg α β w z' μ post :=
    { h0 := h0, h1 := h1, hab := hab, hnd := hnd, hRn := hRn, hLn := hLn, hpd := hpd, hpd' := hpd'
      hstr := merge_hstr post h0 h1 hRn hLn hgm hz hh }
  exact (stepBisect cfg).symm

end Lean42
