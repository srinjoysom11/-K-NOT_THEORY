/-
  Lean42.FanCase -- one fan step, whatever the critical point between the rays.

  If at most one critical point has slope strictly between the rays of a step, the step is one of the cases A0
  (none), A1 (a crossing of `E` with `L`), V (a vertex of `E` inside) or X (a crossing of two edges of `E` inside).
  The corner `c` is never strictly between the rays.  `GStep.step` dispatches to the four case lemmas.
-/
import Lean42.FanLast

set_option autoImplicit false

namespace Lean42

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}
variable {F : FanCtx α β a b c R s} {z z' : Pt} {onAC : Bool} {θ θ' : ℚ}

/-- a point drawn in the open triangle with slope strictly between the rays is strictly inside the fan triangle -/
theorem GStep.inside_of_btw (St : GStep F z z' onAC θ θ') {X : Pt} (ho : OpenT (ch α β a b c X))
    (h1 : θ' < tau s (ch α β a b c X)) (h2 : tau s (ch α β a b c X) < θ) :
    ∀ k : Fin 3, 0 < cd α β z (lerp3 a b s) z' k X :=
  (St.inside_iff X).2 ((inside_iff_btw s onAC (some θ) (some θ') _ ho).2
    ⟨fun t ht => Option.some.inj ht ▸ h2, fun t ht => Option.some.inj ht ▸ h1⟩)

/-- the corner `c` is never strictly between the rays -/
theorem GStep.c_not_btw (St : GStep F z z' onAC θ θ') (h1 : θ' < tau s (0, 1)) (h2 : tau s (0, 1) < θ) :
    False := by
  have ht : tau s (0, 1) = s := by simp [tau]
  rw [ht] at h1 h2
  have hsh := St.hsh
  cases onAC <;> simp only [FanShape] at hsh <;> linarith [hsh.2.2.1]

/-- **One fan step.** -/
theorem GStep.step (St : GStep F z z' onAC θ θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (hH : ∀ e ∈ Ech a b R, ∀ f ∈ Ech a b R, ∀ x : Xing, xing α β e f = some x →
      e.1 2 + x.s * (e.2 2 - e.1 2) ≠ f.1 2 + x.t * (f.2 2 - f.1 2))
    (hbdx : ∀ e ∈ Ech a b R, ∀ r : ℚ, 0 ≤ r → r ≤ 1 → OnBd (cp α β a b c e r) →
      θ' < tau s (cp α β a b c e r) → tau s (cp α β a b c e r) < θ →
      ∃ x : Xing, xing α β e (z, z') = some x ∧ x.s = r)
    (T : List Edge)
    (hpwB : (T ++ [(z, lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkB : ∀ h ∈ T ++ [(z, lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hpwA : (T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkA : ∀ h ∈ T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hTo : ∀ f ∈ (lerp3 a b s, b) :: T, ∀ r : ℚ, 0 < r → r < 1 → ¬ OpenT (cp α β a b c f r))
    (hU : ∀ Y Y', Crit α β a b c R Y → Crit α β a b c R Y' → θ' < tau s Y → tau s Y < θ →
      θ' < tau s Y' → tau s Y' < θ → Y = Y') :
    ColEq (gevs α β ((z, lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ T)))
      (gevs α β ((z, z') :: (z', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ T))) := by
  by_cases hex : ∃ Y, Crit α β a b c R Y ∧ θ' < tau s Y ∧ tau s Y < θ
  · obtain ⟨Y0, hc0, h1, h2⟩ := hex
    have hY : ∀ Y, Crit α β a b c R Y → θ' < tau s Y → tau s Y < θ → Y = Y0 :=
      fun Y hc a1 a2 => hU Y Y0 hc hc0 a1 a2 h1 h2
    rcases hc0 with rfl | ⟨ho, e, he, f, hf, hef, r, t, hr0, hr1, ht0, ht1, hre, hft⟩ |
        ⟨hbd, e, he, r, hr0, hr1, hre⟩
    · exact (St.c_not_btw h1 h2).elim
    · have hm : dpt α β e r = dpt α β f t := (dpt_iff_cp F.hO e f r t).2 (hre.trans hft.symm)
      rcases gm_of_gen F.hG' (F.memE' he) (F.memE' hf) hef r t hr0 hr1 ht0 ht1 hm with
        ⟨-, r0, r1', t0, t1', hden⟩ | ⟨hV, rfl, rfl⟩ | ⟨hV, rfl, rfl⟩
      · -- case X
        obtain ⟨x, hx, hxs, hxt⟩ := xing_of_meet α β e f hden r t ⟨r0, r1'⟩ ⟨t0, t1'⟩ hm
        cases hov : x.eOver with
        | true =>
          have hin : ∀ k : Fin 3, 0 < cd α β z (lerp3 a b s) z' k (lerp3 e.1 e.2 x.s) := by
            rw [hxs]
            exact St.inside_of_btw (by rw [show ch α β a b c (lerp3 e.1 e.2 r) = Y0 from hre]; exact ho)
              (by rw [show ch α β a b c (lerp3 e.1 e.2 r) = Y0 from hre]; exact h1)
              (by rw [show ch α β a b c (lerp3 e.1 e.2 r) = Y0 from hre]; exact h2)
          exact St.stepX hF3 T hpwB hkB hpwA hkA hTo he hf hx hov hin
            (fun Y hc a1 a2 => by rw [hY Y hc a1 a2, hxs, hre])
        | false =>
          obtain ⟨y, hy, hys, hyt, hyo⟩ := xing_swap α β e f x hx (hH e he f hf x hx)
          rw [hov] at hyo
          have hin : ∀ k : Fin 3, 0 < cd α β z (lerp3 a b s) z' k (lerp3 f.1 f.2 y.s) := by
            rw [hys, hxt]
            exact St.inside_of_btw (by rw [show ch α β a b c (lerp3 f.1 f.2 t) = Y0 from hft]; exact ho)
              (by rw [show ch α β a b c (lerp3 f.1 f.2 t) = Y0 from hft]; exact h1)
              (by rw [show ch α β a b c (lerp3 f.1 f.2 t) = Y0 from hft]; exact h2)
          exact St.stepX hF3 T hpwB hkB hpwA hkA hTo hf he hy (by simpa using hyo) hin
            (fun Y hc a1 a2 => by rw [hY Y hc a1 a2, hys, hxt, hft])
      · -- case V at the end of `e`
        have hc1 : ch α β a b c e.2 = Y0 := by rw [← cp_one]; exact hre
        refine St.stepV hF3 T hpwB hkB hpwA hkA hTo he ?_ (fun Y hc a1 a2 => by rw [hY Y hc a1 a2, hc1])
        exact St.inside_of_btw (by rw [hc1]; exact ho) (by rw [hc1]; exact h1) (by rw [hc1]; exact h2)
      · -- case V at the end of `f`
        have hc1 : ch α β a b c f.2 = Y0 := by rw [← cp_one]; exact hft
        refine St.stepV hF3 T hpwB hkB hpwA hkA hTo hf ?_ (fun Y hc a1 a2 => by rw [hY Y hc a1 a2, hc1])
        exact St.inside_of_btw (by rw [hc1]; exact ho) (by rw [hc1]; exact h1) (by rw [hc1]; exact h2)
    · -- case A1
      subst hre
      obtain ⟨x, hx, hxs⟩ := hbdx e he r hr0 hr1 hbd h1 h2
      exact St.stepA1 hF3 T hpwB hkB hpwA hkA hTo he hx (fun Y hc a1 a2 => by rw [hY Y hc a1 a2, hxs])
  · exact St.stepA0 hF3 T hpwB hkB hpwA hkA hTo (fun Y hc hb => hex ⟨Y, hc, hb⟩)

end fan

end Lean42
