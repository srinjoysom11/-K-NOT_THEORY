/-
  Lean42.FanBd -- a critical point on the boundary of `T` between the rays of a step is a crossing of `E` with `L`.

  A point of an edge `e` of `E` drawn on the side `ac` or `cb` of `T`, with slope strictly between the two rays of a
  fan step, lies on the open side `L = (z, z')` of the fan triangle.  By genericity of `P'` it is a crossing of `e`
  with `ac` (or `cb`) interior to `e`; since `L` lies on the same side, the drawings of `e` and `L` are not parallel,
  so `e` crosses `L` there.
-/
import Lean42.FanCase

set_option autoImplicit false

namespace Lean42

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

theorem FanCtx.cp_ac (F : FanCtx α β a b c R s) (u : ℚ) : cp α β a b c (a, c) u = (0, u) := by
  simp only [cp, ch_lerp, ch_a, ch_c F.hO]; ext <;> simp

theorem FanCtx.cp_cb (F : FanCtx α β a b c R s) (u : ℚ) : cp α β a b c (c, b) u = (u, 1 - u) := by
  simp only [cp, ch_lerp, ch_c F.hO, ch_b F.hO]; ext <;> simp; ring

/-- a meeting of an edge of `E` with an interior point of a side of `P'` is a crossing interior to the edge -/
theorem FanCtx.meet_side (F : FanCtx α β a b c R s) {e σ : Edge} (he : e ∈ Ech a b R)
    (hσ : σ ∈ edges (a :: c :: b :: R)) (hne : e ≠ σ) {r u : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu0 : 0 < u)
    (hu1 : u < 1) (h : cp α β a b c e r = cp α β a b c σ u) :
    0 < r ∧ r < 1 ∧ (pd α β e σ).2.2.1 ≠ 0 := by
  have hm := (dpt_iff_cp F.hO e σ r u).2 h
  rcases gm_of_gen F.hG' (F.memE' he) hσ hne r u hr0 hr1 hu0.le hu1.le hm with
    ⟨-, h1, h2, -, -, hd⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩
  · exact ⟨h1, h2, hd⟩
  · linarith
  · linarith

variable {F : FanCtx α β a b c R s} {z z' : Pt} {onAC : Bool} {θ θ' : ℚ}

theorem GStep.xing_finish (_St : GStep F z z' onAC θ θ') {e σ : Edge} (he : e ∈ Ech a b R)
    (hσ : σ ∈ edges (a :: c :: b :: R)) (hne : e ≠ σ) {r u t k : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu0 : 0 < u)
    (hu1 : u < 1) (hcs : cp α β a b c e r = cp α β a b c σ u) (ht0 : 0 < t) (ht1 : t < 1)
    (hcz : cp α β a b c e r = cp α β a b c (z, z') t) (hk : k ≠ 0)
    (hdir : cdir α β a b c (z, z') = (k * (cdir α β a b c σ).1, k * (cdir α β a b c σ).2)) :
    ∃ x : Xing, xing α β e (z, z') = some x ∧ x.s = r := by
  obtain ⟨r0, r1, hd⟩ := F.meet_side he hσ hne hr0 hr1 hu0 hu1 hcs
  have hd' : (pd α β e (z, z')).2.2.1 ≠ 0 := by
    rw [den_ne_iff F.hO] at hd ⊢
    have hx : det2 (cdir α β a b c e) (cdir α β a b c (z, z')) =
        k * det2 (cdir α β a b c e) (cdir α β a b c σ) := by
      rw [hdir]; simp only [det2]; ring
    rw [hx]; exact mul_ne_zero hk hd
  obtain ⟨x, hx, hxs, -⟩ := xing_of_meet α β e (z, z') hd' r t ⟨r0, r1⟩ ⟨ht0, ht1⟩
    ((dpt_iff_cp F.hO _ _ _ _).2 hcz)
  exact ⟨x, hx, hxs⟩

/-- **A boundary critical point between the rays is a crossing with `L`.** -/
theorem GStep.xing_of_bd (St : GStep F z z' onAC θ θ') {e : Edge} (he : e ∈ Ech a b R) {r : ℚ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hbd : OnBd (cp α β a b c e r))
    (h1 : θ' < tau s (cp α β a b c e r)) (h2 : tau s (cp α β a b c e r) < θ) :
    ∃ x : Xing, xing α β e (z, z') = some x ∧ x.s = r := by
  have hs0 := F.hs0
  have hs1 := F.hs1
  have hθθ : θ' < θ := by
    have := St.hsh; cases onAC <;> simp only [FanShape] at this <;> exact this.2.2.2
  obtain ⟨y1, y2, hY⟩ : ∃ y1 y2 : ℚ, cp α β a b c e r = (y1, y2) := ⟨_, _, rfl⟩
  obtain ⟨z1, z2, hZ⟩ : ∃ z1 z2 : ℚ, ch α β a b c z = (z1, z2) := ⟨_, _, rfl⟩
  obtain ⟨w1, w2, hW⟩ : ∃ w1 w2 : ℚ, ch α β a b c z' = (w1, w2) := ⟨_, _, rfl⟩
  have hzb := St.hzb; have hzb' := St.hzb'; have hτ := St.hτ; have hτ' := St.hτ'; have hside := St.hside
  rw [hZ] at hzb hτ hside; rw [hW] at hzb' hτ' hside
  rw [hY] at hbd h1 h2
  obtain ⟨hz2, ⟨a1, a2, a3⟩, -⟩ := hzb
  obtain ⟨hw2, ⟨b1, b2, b3⟩, -⟩ := hzb'
  obtain ⟨hy2, ⟨c1, c2, c3⟩, hyb⟩ := hbd
  simp only [tau] at hτ hτ' h1 h2 hz2 hw2 hy2 a1 a2 a3 b1 b2 b3 c1 c2 c3 hyb hside
  rw [div_eq_iff hz2.ne'] at hτ
  rw [div_eq_iff hw2.ne'] at hτ'
  rw [lt_div_iff₀ hy2] at h1
  rw [div_lt_iff₀ hy2] at h2
  have hcz : ∀ t : ℚ, cp α β a b c (z, z') t = (z1 + t * (w1 - z1), z2 + t * (w2 - z2)) := by
    intro t; rw [cp_eq (e := (z, z')) t]; simp only [cp_zero, cp_one]; rw [hZ, hW]
  have hdz : cdir α β a b c (z, z') = (w1 - z1, w2 - z2) := by simp only [cdir]; rw [hZ, hW]
  have hac : (a, c) ∈ edges (a :: c :: b :: R) := by rw [edges_P']; simp
  have hcb : (c, b) ∈ edges (a :: c :: b :: R) := by rw [edges_P']; simp
  have hneac : e ≠ (a, c) := fun h => F.fst_ne_a he (by rw [h])
  have hnecb : e ≠ (c, b) := fun h => (F.c_notin he).1 (by rw [h])
  rcases hside with ⟨hz1, hw1⟩ | ⟨hz1, hw1⟩
  · -- both ends on `ac`
    subst hz1 hw1
    have hθp : 0 < θ := by nlinarith
    have hθ'p : 0 < θ' := by nlinarith
    rcases hyb with hy1 | hy1
    · subst hy1
      have l1 : z2 < y2 := by nlinarith
      have l2 : y2 < w2 := by nlinarith
      refine St.xing_finish he hac hneac hr0 hr1 (u := y2) (t := (y2 - z2) / (w2 - z2)) (k := w2 - z2)
        (by linarith) (by linarith) (by rw [hY, F.cp_ac]) (div_pos (by linarith) (by linarith))
        ((div_lt_one (by linarith)).2 (by linarith)) ?_ (by linarith) ?_
      · rw [hY, hcz]
        have : w2 - z2 ≠ 0 := by linarith
        ext <;> simp <;> field_simp <;> ring
      · rw [hdz]; simp only [cdir, ch_a, ch_c F.hO]; ext <;> simp
    · exfalso
      have hθs : s ≤ θ' := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hθs c2]
  · -- both ends on `cb`
    have hθ1 : θ < 1 := by nlinarith
    rcases hyb with hy1 | hy1
    · exfalso
      subst hy1
      have hθs : θ ≤ s := by nlinarith
      rcases le_or_gt θ 0 with h | h
      · nlinarith
      · nlinarith
    · have l1 : z1 < y1 := by nlinarith
      have l2 : y1 < w1 := by nlinarith
      refine St.xing_finish he hcb hnecb hr0 hr1 (u := y1) (t := (y1 - z1) / (w1 - z1)) (k := w1 - z1)
        (by linarith) (by linarith) (by rw [hY, F.cp_cb]; ext <;> simp; linarith)
        (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)) ?_ (by linarith) ?_
      · rw [hY, hcz]
        have : w1 - z1 ≠ 0 := by linarith
        ext <;> simp
        · field_simp; ring
        · rw [show y2 = 1 - y1 by linarith, show z2 = 1 - z1 by linarith, show w2 = 1 - w1 by linarith]
          field_simp; ring
      · rw [hdz]; simp only [cdir, ch_c F.hO, ch_b F.hO]; ext <;> simp; linarith

/-- **One fan step**, with the boundary case discharged. -/
theorem GStep.step' (St : GStep F z z' onAC θ θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (hH : ∀ e ∈ Ech a b R, ∀ f ∈ Ech a b R, ∀ x : Xing, xing α β e f = some x →
      e.1 2 + x.s * (e.2 2 - e.1 2) ≠ f.1 2 + x.t * (f.2 2 - f.1 2))
    (T : List Edge)
    (hpwB : (T ++ [(z, lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkB : ∀ h ∈ T ++ [(z, lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hpwA : (T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkA : ∀ h ∈ T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hTo : ∀ f ∈ (lerp3 a b s, b) :: T, ∀ r : ℚ, 0 < r → r < 1 → ¬ OpenT (cp α β a b c f r))
    (hU : ∀ Y Y', Crit α β a b c R Y → Crit α β a b c R Y' → θ' < tau s Y → tau s Y < θ →
      θ' < tau s Y' → tau s Y' < θ → Y = Y') :
    ColEq (gevs α β ((z, lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ T)))
      (gevs α β ((z, z') :: (z', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ T))) :=
  St.step hF3 hH (fun _ he _ hr0 hr1 hbd h1 h2 => St.xing_of_bd he hr0 hr1 hbd h1 h2) T hpwB hkB hpwA hkA hTo hU

end fan

end Lean42
