/-
  Lean42.FanRec -- the fan walk over all critical slopes, and the Delta-move theorem.

  The critical slopes form a finite set `S`.  The walk goes from the first ray (no critical slope above it) to the
  last one (none below it), and each step crosses exactly one critical slope.  We order the induction by the
  number of critical slopes below the current ray.
-/
import Lean42.FanWalk
import Lean42.FanChoice

set_option autoImplicit false

namespace Lean42

open Classical

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

theorem tau_lt_one_gt {l : ℚ} (hs0 : 0 < s) (h0 : 0 < l) (h1 : l < 1) : s < tau s (bpc l) := by
  rw [tau_bpc_ac h1.le, lt_div_iff₀ h0]; nlinarith

theorem tau_ge_one_le {l : ℚ} (hs1 : s < 1) (h1 : 1 ≤ l) (h2 : l < 2) : tau s (bpc l) ≤ s := by
  rw [tau_bpc_cb h1, div_le_iff₀ (by linarith)]; nlinarith

/-- the slope of the ray to `bp l` decreases strictly with `l` -/
theorem tau_anti {l l' : ℚ} (hs0 : 0 < s) (hs1 : s < 1) (h0 : 0 < l) (hll : l < l') (h2 : l' < 2) :
    tau s (bpc l') < tau s (bpc l) := by
  by_cases hl' : l' ≤ 1
  · rw [tau_bpc_ac hl', tau_bpc_ac (by linarith)]; exact div_lt_div_of_pos_left hs0 h0 hll
  · push_neg at hl'
    by_cases hl : 1 ≤ l
    · rw [tau_bpc_cb hl'.le, tau_bpc_cb hl, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · push_neg at hl
      have e1 : tau s (bpc l') < s := by
        rw [tau_bpc_cb hl'.le, div_lt_iff₀ (by linarith)]; nlinarith
      linarith [tau_lt_one_gt hs0 h0 hl]

/-- every slope is the slope of a ray to the boundary path, on `ac` for slopes at least `s` -/
theorem lam_ac {θ : ℚ} (hs0 : 0 < s) (h : s ≤ θ) : ∃ l, 0 < l ∧ l ≤ 1 ∧ tau s (bpc l) = θ := by
  have hθ : 0 < θ := lt_of_lt_of_le hs0 h
  refine ⟨s / θ, div_pos hs0 hθ, (div_le_one hθ).2 h, ?_⟩
  rw [tau_bpc_ac ((div_le_one hθ).2 h)]; field_simp

theorem lam_cb {θ : ℚ} (hs1 : s < 1) (h : θ < s) : ∃ l, 1 < l ∧ l < 2 ∧ tau s (bpc l) = θ := by
  have h1 : 0 < 1 - θ := by linarith
  have hq : 0 < (s - θ) / (1 - θ) := div_pos (by linarith) h1
  have hq1 : (s - θ) / (1 - θ) < 1 := (div_lt_one h1).2 (by linarith)
  refine ⟨1 + (s - θ) / (1 - θ), by linarith, by linarith, ?_⟩
  rw [tau_bpc_cb (by linarith)]
  have e : (2 : ℚ) - (1 + (s - θ) / (1 - θ)) = (1 - s) / (1 - θ) := by field_simp; ring
  have e' : s - (1 + (s - θ) / (1 - θ) - 1) = θ * (1 - s) / (1 - θ) := by field_simp; ring
  have hs' : (1 : ℚ) - s ≠ 0 := by linarith
  rw [e, e']; field_simp

theorem crit_c : Crit α β a b c R (0, 1) := Or.inl rfl

theorem tau_c : tau s ((0 : ℚ), (1 : ℚ)) = s := by simp [tau]

/-- two critical points with the same slope are equal -/
theorem FanCtx.crit_eq (F : FanCtx α β a b c R s) {Y Y' : ℚ × ℚ} (hY : Crit α β a b c R Y)
    (hY' : Crit α β a b c R Y') (h : tau s Y = tau s Y') : Y = Y' := by
  apply F.hcrit Y Y' hY hY'
  have p := crit_pos α β a b c R hY
  have p' := crit_pos α β a b c R hY'
  unfold tau at h
  rw [div_eq_div_iff p.ne' p'.ne'] at h
  linarith

/-- the critical slopes as a finite set -/
theorem FanCtx.critSlopes (F : FanCtx α β a b c R s) :
    ∃ S : Finset ℚ, ∀ θ, θ ∈ S ↔ ∃ Y, Crit α β a b c R Y ∧ tau s Y = θ := by
  obtain ⟨Kp, hKp⟩ := crit_finite F.hO F.hnd F.hG'
  refine ⟨((Kp.filter (fun Y => decide (Crit α β a b c R Y))).map (tau s)).toFinset, fun θ => ?_⟩
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨Y, ⟨-, hY⟩, rfl⟩; exact ⟨Y, hY, rfl⟩
  · rintro ⟨Y, hY, rfl⟩; exact ⟨Y, ⟨hKp Y hY, hY⟩, rfl⟩

/-- **The walk from any admissible ray to the end.** -/
theorem FanCtx.walk_rest (F : FanCtx α β a b c R s)
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (hH : ∀ e ∈ Ech a b R, ∀ f ∈ Ech a b R, ∀ x : Xing, xing α β e f = some x →
      e.1 2 + x.s * (e.2 2 - e.1 2) ≠ f.1 2 + x.t * (f.2 2 - f.1 2))
    (S : Finset ℚ) (hS : ∀ θ, θ ∈ S ↔ ∃ Y, Crit α β a b c R Y ∧ tau s Y = θ) :
    ∀ n : ℕ, ∀ l, GoodPt F l → (S.filter (· < tau s (bpc l))).card ≤ n →
      ColEq (gevs α β (FSt a b c R s l)) (gevs α β (edges (a :: c :: b :: R))) := by
  have hs0 := F.hs0
  have hs1 := F.hs1
  have hsS : s ∈ S := (hS s).2 ⟨(0, 1), crit_c, tau_c⟩
  intro n
  induction n with
  | zero =>
    intro l hl hm
    obtain ⟨hl0, hl2, hz⟩ := hl
    have hA : ∀ Y, Crit α β a b c R Y → ¬ tau s Y < tau s (bpc l) := by
      intro Y hY hlt
      have hmem : tau s Y ∈ S.filter (· < tau s (bpc l)) := Finset.mem_filter.2 ⟨(hS _).2 ⟨Y, hY, rfl⟩, hlt⟩
      have := Finset.card_pos.2 ⟨_, hmem⟩
      omega
    have h1 : 1 ≤ l := by
      by_contra h
      push_neg at h
      exact hA (0, 1) crit_c (by rw [tau_c]; exact tau_lt_one_gt hs0 hl0 h)
    exact F.walk_last hF3 ⟨hl0, hl2, hz⟩ h1 hA
  | succ n ih =>
    intro l hl hm
    set θ := tau s (bpc l) with hθ
    set T := S.filter (· < θ) with hT
    by_cases hTe : T.Nonempty
    swap
    · -- nothing below: the last step
      obtain ⟨hl0, hl2, hz⟩ := hl
      have hA : ∀ Y, Crit α β a b c R Y → ¬ tau s Y < θ := fun Y hY hlt =>
        hTe ⟨_, Finset.mem_filter.2 ⟨(hS _).2 ⟨Y, hY, rfl⟩, hlt⟩⟩
      have h1 : 1 ≤ l := by
        by_contra h
        push_neg at h
        exact hA (0, 1) crit_c (by rw [tau_c]; exact tau_lt_one_gt hs0 hl0 h)
      exact F.walk_last hF3 ⟨hl0, hl2, hz⟩ h1 hA
    set κ := T.max' hTe with hκ
    have hκT : κ ∈ T := Finset.max'_mem T hTe
    have hκS : κ ∈ S := (Finset.mem_filter.1 hκT).1
    have hκθ : κ < θ := (Finset.mem_filter.1 hκT).2
    have hκmax : ∀ y ∈ S, y < θ → y ≤ κ := fun y hy hyθ => Finset.le_max' T y (Finset.mem_filter.2 ⟨hy, hyθ⟩)
    obtain ⟨hl0, hl2, hz⟩ := hl
    have hcardT : T.card ≤ n + 1 := hm
    -- the step to `l'`, once `l'` is chosen
    have fin : ∀ l', GoodPt F l' → l < l' → (l' ≤ 1 ∨ 1 ≤ l) →
        (∀ y ∈ S, tau s (bpc l') < y → y < θ → y = κ) → ¬ κ < tau s (bpc l') →
        ColEq (gevs α β (FSt a b c R s l)) (gevs α β (edges (a :: c :: b :: R))) := by
      intro l' hl' hll hside hbtw hκl'
      have hU : ∀ Y Y', Crit α β a b c R Y → Crit α β a b c R Y' → tau s (bpc l') < tau s Y →
          tau s Y < tau s (bpc l) → tau s (bpc l') < tau s Y' → tau s Y' < tau s (bpc l) → Y = Y' := by
        intro Y Y' hY hY' h1 h2 h3 h4
        have e1 := hbtw _ ((hS _).2 ⟨Y, hY, rfl⟩) h1 h2
        have e2 := hbtw _ ((hS _).2 ⟨Y', hY', rfl⟩) h3 h4
        exact F.crit_eq hY hY' (e1.trans e2.symm)
      refine (F.walk_step hF3 hH ⟨hl0, hl2, hz⟩ hl' hll hside hU).trans (ih l' hl' ?_)
      have hθl' : tau s (bpc l') < θ := tau_anti hs0 hs1 hl0 hll hl'.2.1
      have hsub : S.filter (· < tau s (bpc l')) ⊆ T.erase κ := by
        intro y hy
        obtain ⟨hyS, hyl⟩ := Finset.mem_filter.1 hy
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hyS, lt_trans hyl hθl'⟩⟩
        rintro rfl; exact hκl' hyl
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hκT] at this
      omega
    by_cases hκs : κ = s
    · -- `κ = s`: the next ray goes to the corner `c`
      have hl1 : l < 1 := by
        by_contra h; push_neg at h
        have := tau_ge_one_le hs1 h hl2; rw [← hθ] at this; linarith
      have hτ1 : tau s (bpc 1) = s := by rw [tau_bpc_ac le_rfl]; simp
      refine fin 1 ⟨one_pos, by norm_num, Or.inr bp_one⟩ hl1 (Or.inl le_rfl) ?_ (by rw [hτ1, hκs]; exact lt_irrefl _)
      intro y hy h1 h2
      rw [hτ1] at h1
      have := hκmax y hy h2; linarith
    -- `κ ≠ s`: the next ray lies just below `κ`, above all lower critical slopes
    set U := S.filter (· < κ) with hU
    obtain ⟨θ', hθ'κ, hfree, hθ'S, hsθ'⟩ : ∃ θ', θ' < κ ∧ (∀ y ∈ S, θ' < y → y < κ → False) ∧ θ' ∉ S ∧
        (s < κ → s < θ') := by
      by_cases hUe : U.Nonempty
      · have hm := Finset.max'_mem U hUe
        have hmk : U.max' hUe < κ := (Finset.mem_filter.1 hm).2
        have hle : ∀ y ∈ S, y < κ → y ≤ U.max' hUe := fun y hy hyk =>
          Finset.le_max' U y (Finset.mem_filter.2 ⟨hy, hyk⟩)
        refine ⟨(κ + U.max' hUe) / 2, by linarith, ?_, ?_, ?_⟩
        · intro y hy h1 h2; have := hle y hy h2; linarith
        · intro h; have := hle _ h (by linarith); linarith
        · intro h; have := hle s hsS h; linarith
      · have hnone : ∀ y ∈ S, ¬ y < κ := fun y hy hyk => hUe ⟨y, Finset.mem_filter.2 ⟨hy, hyk⟩⟩
        refine ⟨κ - 1, by linarith, fun y hy _ h2 => hnone y hy h2, fun h => hnone _ h (by linarith), ?_⟩
        intro h; exact absurd h (hnone s hsS)
    have hbtw : ∀ y ∈ S, θ' < y → y < θ → y = κ := by
      intro y hy h1 h2
      rcases lt_or_eq_of_le (hκmax y hy h2) with h | h
      · exact (hfree y hy h1 h).elim
      · exact h
    have hNC : ∀ l', tau s (bpc l') = θ' → RayOK α β a b c R s (bp a b c l') := by
      intro l' hl'
      left
      intro Y hY hY'
      rw [ch_bp F.hO, hl'] at hY'
      exact hθ'S ((hS _).2 ⟨Y, hY, hY'⟩)
    have hlt : ∀ l', 0 < l' → l' < 2 → tau s (bpc l') = θ' → l < l' := by
      intro l' h0 h2 he
      by_contra h; push_neg at h
      rcases lt_or_eq_of_le h with h | h
      · have := tau_anti hs0 hs1 h0 h hl2; rw [he, ← hθ] at this; linarith
      · subst h; rw [← hθ] at he; linarith
    rcases lt_or_gt_of_ne hκs with hk | hk
    · -- below `s`: both rays on `cb`
      have hθ's : θ' < s := by linarith
      obtain ⟨l', h1, h2, he⟩ := lam_cb hs1 hθ's
      have hl1 : 1 ≤ l := by
        by_contra h; push_neg at h
        have := hκmax s hsS (by rw [hθ]; exact tau_lt_one_gt hs0 hl0 h); linarith
      exact fin l' ⟨by linarith, h2, hNC l' he⟩ (hlt l' (by linarith) h2 he) (Or.inr hl1)
        (by rw [he]; exact hbtw) (by rw [he]; exact not_lt.2 hθ'κ.le)
    · -- above `s`: the new ray on `ac`
      obtain ⟨l', h0, h1, he⟩ := lam_ac hs0 (hsθ' hk).le
      exact fin l' ⟨h0, by linarith, hNC l' he⟩ (hlt l' h0 (by linarith) he) (Or.inl h1)
        (by rw [he]; exact hbtw) (by rw [he]; exact not_lt.2 hθ'κ.le)

/-- **The Delta-move theorem for a generic fan.** Replacing the edge `(a, b)` by the two edges `(a, c)`, `(c, b)`
keeps the colouring counts, when the context `F` exists, `E` meets the closed triangle only at `a` and `b`, and the
heights differ at every crossing of two edges of `E`. -/
theorem FanCtx.delta (F : FanCtx α β a b c R s)
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (hH : ∀ e ∈ Ech a b R, ∀ f ∈ Ech a b R, ∀ x : Xing, xing α β e f = some x →
      e.1 2 + x.s * (e.2 2 - e.1 2) ≠ f.1 2 + x.t * (f.2 2 - f.1 2)) :
    ColEq (gevs α β (edges (a :: b :: R))) (gevs α β (edges (a :: c :: b :: R))) := by
  have hs0 := F.hs0
  have hs1 := F.hs1
  obtain ⟨S, hS⟩ := F.critSlopes
  have hsS : s ∈ S := (hS s).2 ⟨(0, 1), crit_c, tau_c⟩
  have hSe : S.Nonempty := ⟨s, hsS⟩
  set κ := S.max' hSe with hκ
  have hle : ∀ Y, Crit α β a b c R Y → tau s Y ≤ κ := fun Y hY => S.le_max' _ ((hS _).2 ⟨Y, hY, rfl⟩)
  have hsk : s ≤ κ := S.le_max' s hsS
  have rest := F.walk_rest hF3 hH S hS S.card
  refine (F.walk_bisect hF3).trans ?_
  rcases eq_or_lt_of_le hsk with hk | hk
  · -- the first ray goes to `c`
    have hτ1 : tau s (bpc 1) = s := by rw [tau_bpc_ac le_rfl]; simp
    have g1 : GoodPt F 1 := ⟨one_pos, by norm_num, Or.inr bp_one⟩
    refine (F.walk_first hF3 g1 le_rfl ?_).trans (rest 1 g1 (Finset.card_filter_le _ _))
    intro Y hY h; rw [hτ1] at h; have := hle Y hY; linarith
  · obtain ⟨l', h0, h1, he⟩ := lam_ac (θ := κ + 1) hs0 (by linarith)
    have g : GoodPt F l' := by
      refine ⟨h0, by linarith, Or.inl ?_⟩
      intro Y hY hY'
      rw [ch_bp F.hO, he] at hY'
      have := hle Y hY; linarith
    refine (F.walk_first hF3 g h1 ?_).trans (rest l' g (Finset.card_filter_le _ _))
    intro Y hY h; rw [he] at h; have := hle Y hY; linarith

end fan

end Lean42
