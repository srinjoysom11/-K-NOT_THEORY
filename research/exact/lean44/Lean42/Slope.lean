/-
  Lean42.Slope -- the choice of the next fan slope (ideation/FAN_PLAN.md, "States").

  `K` is the finite list of critical slopes, containing the slope `s` of the corner `c`.  From the current slope
  `θ` the next slope `θ'` is chosen below `θ` so that
  * at most one critical slope lies strictly between `θ'` and `θ` (the fan triangle has at most one critical point),
  * `θ'` is not critical, except `θ' = s` (the fan point is the corner `c`),
  * the interval `(θ', θ)` does not contain `s` (the fan triangle has its side `L` on one side of `T`),
  * fewer critical slopes lie below `θ'` than below `θ` (the measure of the recursion).
  Rule: let `κ` be the largest critical slope below `θ`.  If `κ = s`, take `θ' = s`.  Otherwise take the midpoint of
  `κ` and the next critical slope below it, or `κ - 1` if there is none.
-/
import Lean42.Prelude

set_option autoImplicit false

namespace Lean42

/-- the critical slopes below `θ` -/
def below (K : List ℚ) (θ : ℚ) : List ℚ := K.filter (fun κ => decide (κ < θ))

theorem below_length_lt (K : List ℚ) (θ' θ κ : ℚ) (hle : θ' ≤ θ) (hκ : κ ∈ K) (h1 : κ < θ) (h2 : θ' ≤ κ) :
    (below K θ').length < (below K θ).length := by
  unfold below
  induction K with
  | nil => simp at hκ
  | cons x t ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.1 hκ with hx | hm
    · rw [hx] at h1 h2
      have hn : ¬ x < θ' := not_lt.2 h2
      simp only [hn, h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have : (t.filter (fun κ => decide (κ < θ'))).length ≤ (t.filter (fun κ => decide (κ < θ))).length := by
        apply List.Sublist.length_le
        apply List.monotone_filter_right
        intro y hy
        simp only [decide_eq_true_eq] at hy ⊢
        exact lt_of_lt_of_le hy hle
      omega
    · have := ih hm
      by_cases hx' : x < θ'
      · have hx : x < θ := lt_of_lt_of_le hx' hle
        simp [hx', hx]; omega
      · by_cases hx : x < θ
        · simp [hx', hx]; omega
        · simp [hx', hx]; omega

/-- **The next fan slope.** -/
theorem next_slope (K : List ℚ) (s θ : ℚ) (hs : s ∈ K) (hne : ∃ κ ∈ K, κ < θ) :
    ∃ θ' : ℚ, θ' < θ ∧ (below K θ').length < (below K θ).length ∧
      (∀ κ ∈ K, ∀ κ' ∈ K, θ' < κ → κ < θ → θ' < κ' → κ' < θ → κ = κ') ∧
      (θ' ∈ K → θ' = s) ∧ ¬ (θ' < s ∧ s < θ) := by
  classical
  -- the largest critical slope below θ
  set L := below K θ with hL
  have hLne : L ≠ [] := by
    obtain ⟨κ, hκ, hlt⟩ := hne
    intro h
    have : κ ∈ L := by rw [hL]; unfold below; simp [hκ, hlt]
    rw [h] at this; simp at this
  set κ := L.maximum_of_length_pos (List.length_pos_iff.2 hLne) with hκdef
  have hκL : κ ∈ L := List.maximum_of_length_pos_mem _
  have hκK : κ ∈ K := (List.mem_filter.1 hκL).1
  have hκθ : κ < θ := by simpa using (List.mem_filter.1 hκL).2
  have hmax : ∀ y ∈ K, y < θ → y ≤ κ := by
    intro y hy hyθ
    have hyL : y ∈ L := by rw [hL]; unfold below; simp [hy, hyθ]
    exact List.le_maximum_of_length_pos_of_mem hyL _
  by_cases hκs : κ = s
  · refine ⟨s, hκs ▸ hκθ, below_length_lt K s θ κ (hκs ▸ hκθ.le) hκK hκθ (hκs ▸ le_rfl), ?_, fun _ => rfl, ?_⟩
    · intro y hy y' hy' h1 h2 _ _
      exact absurd (hmax y hy h2) (not_le.2 (hκs ▸ h1))
    · rintro ⟨h, -⟩; exact lt_irrefl s h
  · set M := below K κ with hM
    by_cases hMe : M = []
    · -- no critical slope below κ: take κ - 1
      have hnone : ∀ y ∈ K, ¬ y < κ := by
        intro y hy hyk
        have : y ∈ M := by rw [hM]; unfold below; simp [hy, hyk]
        rw [hMe] at this; simp at this
      refine ⟨κ - 1, by linarith, below_length_lt K (κ - 1) θ κ (by linarith) hκK hκθ (by linarith), ?_, ?_, ?_⟩
      · intro y hy y' hy' h1 h2 h1' h2'
        have e1 : y = κ := le_antisymm (hmax y hy h2) (not_lt.1 (hnone y hy))
        have e2 : y' = κ := le_antisymm (hmax y' hy' h2') (not_lt.1 (hnone y' hy'))
        rw [e1, e2]
      · intro h; exact absurd (by linarith : κ - 1 < κ) (hnone _ h)
      · rintro ⟨h1, h2⟩
        have : s ≤ κ := hmax s hs h2
        have hsk : ¬ s < κ := hnone s hs
        exact hκs (le_antisymm (not_lt.1 hsk) this).symm.symm
    · set μ := M.maximum_of_length_pos (List.length_pos_iff.2 hMe) with hμdef
      have hμM : μ ∈ M := List.maximum_of_length_pos_mem _
      have hμK : μ ∈ K := (List.mem_filter.1 hμM).1
      have hμκ : μ < κ := by simpa using (List.mem_filter.1 hμM).2
      have hmax2 : ∀ y ∈ K, y < κ → y ≤ μ := by
        intro y hy hyk
        have hyM : y ∈ M := by rw [hM]; unfold below; simp [hy, hyk]
        exact List.le_maximum_of_length_pos_of_mem hyM _
      refine ⟨(μ + κ) / 2, by linarith, below_length_lt K _ θ κ (by linarith) hκK hκθ (by linarith), ?_, ?_, ?_⟩
      · intro y hy y' hy' h1 h2 h1' h2'
        have a1 := hmax y hy h2
        have a2 := hmax y' hy' h2'
        have b1 : ¬ y < κ := fun h => by have := hmax2 y hy h; linarith
        have b2 : ¬ y' < κ := fun h => by have := hmax2 y' hy' h; linarith
        linarith [not_lt.1 b1, not_lt.1 b2]
      · intro h
        exfalso
        rcases lt_or_ge ((μ + κ) / 2) κ with h1 | h1
        · have := hmax2 _ h h1; linarith
        · linarith
      · rintro ⟨h1, h2⟩
        have a := hmax s hs h2
        rcases lt_or_eq_of_le a with h3 | h3
        · have := hmax2 s hs h3; linarith
        · exact hκs h3.symm

end Lean42
