/-
  Lean42.FanLast -- the last step of the fan: the triangle `(z, b*, b)` whose corner `b` is the first vertex of `E`.

  `GLast` collects the data of the last step: the ray of slope `θ` from `b*` ends at the point `z` of `cb`.  If no
  critical point has slope below `θ`, no edge of `E` other than the first edge `g = (b, r1)` meets the triangle.  If
  `g` crosses the side `(z, b*)` the step is the move C-last; otherwise `g` is inert and the step is A0 (on the
  triangle `(z, b, b*)`, read backwards).
-/
import Lean42.FanFirst

set_option autoImplicit false

namespace Lean42

/-- a point of the closed last fan triangle (ray of slope `θ`, side `cb`, side `ab`) -/
theorem fan_loc_last {s θ : ℚ} (hsh : FanShape s false (some θ) none) (Y : ℚ × ℚ) :
    (fL false Y < 0 ∨ fB s (some θ) Y < 0 ∨ fR s none Y < 0) ∨
    (0 < fL false Y ∧ 0 < fB s (some θ) Y ∧ 0 < fR s none Y) ∨
    (OpenT Y ∧ tau s Y = θ) ∨
    (OnBd Y ∧ tau s Y ≤ θ) ∨
    (Y.2 = 0 ∧ s ≤ Y.1 ∧ Y.1 ≤ 1) := by
  obtain ⟨hs0, hs1, hts⟩ := hsh
  obtain ⟨y1, y2⟩ := Y
  simp only [fL, fB, fR, gs, Bool.false_eq_true, if_false]
  by_cases hout : 1 - y1 - y2 < 0 ∨ -((s - y1) - θ * y2) < 0 ∨ y2 < 0
  · exact Or.inl hout
  right
  push_neg at hout
  obtain ⟨c1, c2, c3⟩ := hout
  rcases eq_or_lt_of_le c3 with h2 | h2
  · right; right; right
    subst h2
    exact ⟨rfl, by linarith, by linarith⟩
  have hy1 : 0 ≤ y1 := by
    rcases le_or_gt θ 0 with h | h
    · nlinarith
    · nlinarith
  have htau : tau s (y1, y2) ≤ θ := by
    show (s - y1) / y2 ≤ θ
    rw [div_le_iff₀ h2]; linarith
  rcases eq_or_lt_of_le c1 with h1 | h1
  · right; right; left
    exact ⟨⟨h2, ⟨hy1, h2.le, by simp only; linarith⟩, Or.inr (by simp only; linarith)⟩, htau⟩
  rcases eq_or_lt_of_le c2 with h3 | h3
  · right; left
    have hy1' : 0 < y1 := by
      rcases le_or_gt θ 0 with h | h
      · nlinarith
      · nlinarith
    refine ⟨⟨hy1', h2, by simp only; linarith⟩, ?_⟩
    show (s - y1) / y2 = θ
    rw [div_eq_iff h2.ne']; linarith
  · left
    exact ⟨h1, h3, h2⟩

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

/-- the data of the last fan step: the ray of slope `θ` ends at `z` on `cb` -/
structure GLast (F : FanCtx α β a b c R s) (z : Pt) (θ : ℚ) : Prop where
  hsh : FanShape s false (some θ) none
  hcd : FanCd α β a b c z (lerp3 a b s) b s false (some θ) none
  hz : RayOK α β a b c R s z
  hzb : OnBd (ch α β a b c z)
  hτ : tau s (ch α β a b c z) = θ
  hzT : z ∈ tri a b c
  hside : (ch α β a b c z).1 + (ch α β a b c z).2 = 1

variable {F : FanCtx α β a b c R s} {z : Pt} {θ : ℚ}

theorem GLast.hOt (Sl : GLast F z θ) : Odet α β z (lerp3 a b s) b ≠ 0 := Sl.hcd.1

theorem GLast.inside_btw (Sl : GLast F z θ) {X : Pt}
    (h : ∀ k : Fin 3, 0 < cd α β z (lerp3 a b s) b k X) :
    OpenT (ch α β a b c X) ∧ tau s (ch α β a b c X) < θ := by
  have h' := (fanCd_inside Sl.hcd X).1 h
  obtain ⟨hs0, hs1, hts⟩ := Sl.hsh
  generalize ch α β a b c X = Y at h' ⊢
  obtain ⟨y1, y2⟩ := Y
  obtain ⟨q1, q2, q3⟩ := h'
  simp only [fL, fB, fR, gs, Bool.false_eq_true, if_false] at q1 q2 q3
  have hy1 : 0 < y1 := by
    rcases le_or_gt θ 0 with h | h
    · nlinarith
    · nlinarith
  refine ⟨⟨hy1, q3, by simp only; linarith⟩, ?_⟩
  show (s - y1) / y2 < θ
  rw [div_lt_iff₀ q3]; linarith

theorem FanCtx.cp_bsb (F : FanCtx α β a b c R s) (t : ℚ) :
    cp α β a b c (lerp3 a b s, b) t = (s + t * (1 - s), 0) := by
  simp only [cp, ch_lerp, ch_bs F.hO, ch_b F.hO]; ext <;> simp

theorem FanCtx.cp_bbs (F : FanCtx α β a b c R s) (t : ℚ) :
    cp α β a b c (b, lerp3 a b s) t = (1 + t * (s - 1), 0) := by
  simp only [cp, ch_lerp, ch_bs F.hO, ch_b F.hO]; ext <;> simp

/-- `E` does not cross the drawn segment from `b*` to `b` -/
theorem FanCtx.xing_bsb (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R) :
    xing α β e (lerp3 a b s, b) = none ∧ xing α β e (b, lerp3 a b s) = none := by
  have hs1 := F.hs1
  constructor
  · cases hx : xing α β e (lerp3 a b s, b) with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨-, -, x1, x2, x3, x4⟩ := xing_params α β e _ x hx
      have hp : dpt α β e x.s = dpt α β (lerp3 a b s, b) x.t := xing_point α β e _ x hx
      rw [dpt_iff_cp F.hO, F.cp_bsb] at hp
      rcases F.hab e he x.s _ x1.le x2.le hp with h | h <;> nlinarith
  · cases hx : xing α β e (b, lerp3 a b s) with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨-, -, x1, x2, x3, x4⟩ := xing_params α β e _ x hx
      have hp : dpt α β e x.s = dpt α β (b, lerp3 a b s) x.t := xing_point α β e _ x hx
      rw [dpt_iff_cp F.hO, F.cp_bbs] at hp
      rcases F.hab e he x.s _ x1.le x2.le hp with h | h <;> nlinarith

/-- the only edge of `E` starting at `b` is the first one -/
theorem FanCtx.start_b (F : FanCtx α β a b c R s) {e g : Edge} (he : e ∈ Ech a b R) (hg : g ∈ Ech a b R)
    (he1 : e.1 = b) (hg1 : g.1 = b) : e = g := by
  by_contra hne
  have hm : dpt α β e 0 = dpt α β g 0 := by
    rw [dpt_iff_cp F.hO, cp_zero, cp_zero, he1, hg1]
  rcases gm_of_gen F.hG' (F.memE' he) (F.memE' hg) hne 0 0 le_rfl zero_le_one le_rfl zero_le_one hm with
    ⟨-, h1, -⟩ | ⟨-, h3, -⟩ | ⟨-, -, h3⟩
  · exact lt_irrefl (0 : ℚ) h1
  · norm_num at h3
  · norm_num at h3

/-- an edge of `E` meets the drawn point `b` only at its start -/
theorem FanCtx.meet_b (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R) {r : ℚ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (h : cp α β a b c e r = (1, 0)) : e.1 = b ∧ r = 0 := by
  have hne : e ≠ (a, b) := fun h' => F.ab_notin (h' ▸ he)
  have hm := (dpt_iff_cp F.hO e (a, b) r 1).2 (h.trans (F.cp_ab 1).symm)
  rcases gm_of_gen F.hG (F.memE he) F.ab_mem hne r 1 hr0 hr1 zero_le_one le_rfl hm with
    ⟨-, -, -, -, h4, -⟩ | ⟨-, -, h5⟩ | ⟨h5, h6, -⟩
  · exact absurd h4 (lt_irrefl _)
  · norm_num at h5
  · exact ⟨h5.symm, h6⟩

/-- an end of an edge of `E` is outside the last fan triangle, critical with slope below `θ`, or the corner `b` -/
theorem GLast.E_end (Sl : GLast F z θ) {e : Edge} (he : e ∈ Ech a b R) {r : ℚ} (hr : r = 0 ∨ r = 1) :
    (∃ k : Fin 3, cd α β z (lerp3 a b s) b k (lerp3 e.1 e.2 r) < 0) ∨
      (Crit α β a b c R (cp α β a b c e r) ∧ tau s (cp α β a b c e r) < θ) ∨ (e.1 = b ∧ r = 0) := by
  have hr0 : 0 ≤ r := by rcases hr with rfl | rfl <;> norm_num
  have hr1 : r ≤ 1 := by rcases hr with rfl | rfl <;> norm_num
  have hcritO : OpenT (cp α β a b c e r) → Crit α β a b c R (cp α β a b c e r) := by
    intro ho
    rcases hr with rfl | rfl
    · exact F.crit_vtx0 he ho
    · exact F.crit_vtx1 he ho
  rcases fan_loc_last Sl.hsh (cp α β a b c e r) with h | h | ⟨ho, h⟩ | ⟨hb, h1⟩ | ⟨h2, h3, h4⟩
  · left; exact (fanCd_outside Sl.hcd _).2 h
  · have h' := (fanCd_inside Sl.hcd (lerp3 e.1 e.2 r)).2 h
    obtain ⟨ho, hb⟩ := Sl.inside_btw h'
    exact Or.inr (Or.inl ⟨hcritO ho, hb⟩)
  · exfalso
    exact F.no_crit_on Sl.hz (hcritO ho) ho (by rw [h, Sl.hτ])
  · have hc : Crit α β a b c R (cp α β a b c e r) := Or.inr (Or.inr ⟨hb, e, he, r, hr0, hr1, rfl⟩)
    rcases eq_or_lt_of_le h1 with h1 | h1
    · exfalso
      have := onBd_slope_inj F.hs0 F.hs1 hb Sl.hzb (by rw [h1, Sl.hτ])
      exact F.noE_z Sl.hz Sl.hzb he r hr0 hr1 this
    exact Or.inr (Or.inl ⟨hc, h1⟩)
  · right; right
    have hY : cp α β a b c e r = ((cp α β a b c e r).1, 0) := Prod.ext rfl h2
    rcases F.hab e he r _ hr0 hr1 hY with h5 | h5
    · linarith
    · have h6 : (cp α β a b c e r).1 = 1 := le_antisymm h4 h5
      rw [h6] at hY
      exact F.meet_b he hr0 hr1 hY

/-- a crossing of `E` with the side `(z, b)` is critical with slope below `θ` -/
theorem GLast.xingL (Sl : GLast F z θ) {e : Edge} (he : e ∈ Ech a b R) {x : Xing}
    (hx : xing α β e (z, b) = some x) :
    Crit α β a b c R (cp α β a b c e x.s) ∧ tau s (cp α β a b c e x.s) < θ := by
  obtain ⟨-, -, x1, x2, x3, x4⟩ := xing_params α β e (z, b) x hx
  have hp : dpt α β e x.s = dpt α β (z, b) x.t := xing_point α β e (z, b) x hx
  rw [dpt_iff_cp F.hO, cp_eq (e := (z, b))] at hp
  simp only [cp_zero, cp_one, ch_b F.hO] at hp
  obtain ⟨z1, z2, hZ⟩ : ∃ z1 z2 : ℚ, ch α β a b c z = (z1, z2) := ⟨_, _, rfl⟩
  have hzb := Sl.hzb; have hτ := Sl.hτ; have hside := Sl.hside
  rw [hZ] at hzb hτ hside hp
  simp only at hp hside
  obtain ⟨hz2, ⟨a1, -, -⟩, -⟩ := hzb
  simp only at hz2 a1
  set Y := cp α β a b c e x.s with hY
  have y1 : Y.1 = z1 + x.t * (1 - z1) := by rw [hp]
  have y2 : Y.2 = z2 + x.t * (0 - z2) := by rw [hp]
  have hY2 : 0 < Y.2 := by rw [y2]; nlinarith
  have hbd : OnBd Y := by
    refine ⟨hY2, ⟨by rw [y1]; nlinarith, hY2.le, by rw [y1, y2]; nlinarith⟩, Or.inr ?_⟩
    rw [y1, y2]; linear_combination (1 - x.t) * hside
  refine ⟨Or.inr (Or.inr ⟨hbd, e, he, x.s, x1.le, x2.le, rfl⟩), ?_⟩
  rw [← hτ]
  simp only [tau]
  rw [div_lt_div_iff₀ hY2 hz2, y1, y2]
  have hs1 := F.hs1
  nlinarith [mul_pos x3 hz2]

/-- an edge of `E` passes through no corner of the last fan triangle -/
theorem GLast.noCorner (Sl : GLast F z θ) {e : Edge} (he : e ∈ Ech a b R) :
    NoCorner α β z (lerp3 a b s) b e.1 e.2 := by
  intro t ht0 ht1 j k hjk hj hk
  have hcp : ∀ x : Pt, prj α β (lerp3 e.1 e.2 t) = prj α β x → cp α β a b c e t = ch α β a b c x :=
    fun x h => ch_of_prj h
  rcases corner_of_two Sl.hOt _ hjk hj hk with h | h | h
  · exact F.noE_z Sl.hz Sl.hzb he t ht0.le ht1.le (hcp _ h)
  · have := hcp _ h
    rw [ch_bs F.hO] at this
    rcases F.hab e he t s ht0.le ht1.le this with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  · have := hcp _ h
    rw [ch_b F.hO] at this
    have := (F.meet_b he ht0.le ht1.le this).2
    linarith

/-- an edge of `E` not starting at `b` does not meet the last fan triangle -/
theorem GLast.quiet (Sl : GLast F z θ) (hA : ∀ Y, Crit α β a b c R Y → ¬ tau s Y < θ) {e : Edge}
    (he : e ∈ Ech a b R) (he1 : e.1 ≠ b) :
    xing α β e (z, lerp3 a b s) = none ∧ xing α β e (z, b) = none ∧
      ∀ r : ℚ, 0 < r → r < 1 → ¬ ∀ k : Fin 3, 0 < cd α β z (lerp3 a b s) b k (lerp3 e.1 e.2 r) := by
  have hL : xing α β e (z, b) = none := by
    cases hx : xing α β e (z, b) with
    | none => rfl
    | some x => exact absurd (Sl.xingL he hx).2 (hA _ (Sl.xingL he hx).1)
  have hR := (F.xing_bsb he).2
  have o : ∀ r : ℚ, (r = 0 ∨ r = 1) → ∃ k : Fin 3, cd α β z (lerp3 a b s) b k (lerp3 e.1 e.2 r) < 0 := by
    intro r hr
    rcases Sl.E_end he hr with h | ⟨hc, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (hA _ hc)
    · exact absurd h he1
  have o0 := o 0 (Or.inl rfl)
  have o1 := o 1 (Or.inr rfl)
  rw [lerp3_zero''] at o0; rw [lerp3_one''] at o1
  have hnc : NoCorner α β z (lerp3 a b s) b e.1 e.2 := Sl.noCorner he
  have hR' : xing α β (e.1, e.2) (sideE z (lerp3 a b s) b 0) = none := by simpa [sideE] using hR
  have hL' : xing α β (e.1, e.2) (sideE z (lerp3 a b s) b 1) = none := by simpa [sideE] using hL
  have hB : xing α β (e.1, e.2) (sideE z (lerp3 a b s) b 2) = none := by
    rcases two_sides (α := α) (β := β) (a := z) (b := lerp3 a b s) (c := b) Sl.hOt e.1 e.2 o0 o1 hnc with
      h0 | ⟨i, j, hij, hi, hj, -⟩
    · exact Option.not_isSome_iff_eq_none.1 (h0 2)
    · exfalso
      have side : ∀ k : Fin 3, (xing α β (e.1, e.2) (sideE z (lerp3 a b s) b k)).isSome → k = 2 := by
        intro k hk
        match k, hk with
        | 0, hk => rw [hR'] at hk; exact absurd hk (by simp)
        | 1, hk => rw [hL'] at hk; exact absurd hk (by simp)
        | 2, _ => rfl
      exact hij ((side i hi).trans (side j hj).symm)
  refine ⟨by simpa [sideE] using hB, hL, fun r h0 h1 hin => ?_⟩
  obtain ⟨i, hi⟩ := inside_cross (α := α) (β := β) (a := z) (b := lerp3 a b s) (c := b) Sl.hOt e.1 e.2 r h0 h1.le
    hin o0 hnc
  match i, hi with
  | 0, hi => rw [hR'] at hi; exact absurd hi (by simp)
  | 1, hi => rw [hL'] at hi; exact absurd hi (by simp)
  | 2, hi => rw [hB] at hi; exact absurd hi (by simp)

/-- two points with the same drawing and the same height are equal -/
theorem pt_eq_of_prj {x y : Pt} (hp : prj α β x = prj α β y) (h2 : x 2 = y 2) : x = y := by
  have h0 := congrArg Prod.fst hp
  have h1 := congrArg Prod.snd hp
  simp only [prj] at h0 h1
  funext i
  match i with
  | 0 => rw [h2] at h0; linarith
  | 1 => rw [h2] at h1; linarith
  | 2 => exact h2

theorem FanCtx.b_mem_tri (_F : FanCtx α β a b c R s) : b ∈ tri a b c := by
  simpa [lerp3] using lerp3_mem_tri_ab (a := a) (b := b) (c := c) 1 zero_le_one le_rfl

/-- **The last step.** -/
theorem GLast.stepLast (Sl : GLast F z θ)
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (T : List Edge)
    (hpwB : (T ++ [(z, lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkB : ∀ h ∈ T ++ [(z, lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hpwA : (T ++ [(z, b)]).Pairwise (NX α β))
    (hkA : ∀ h ∈ T ++ [(z, b)], FK α β a b c R s h)
    (hTo : ∀ f ∈ T, ∀ r : ℚ, 0 < r → r < 1 → ¬ OpenT (cp α β a b c f r))
    (hA : ∀ Y, Crit α β a b c R Y → ¬ tau s Y < θ) :
    ColEq (gevs α β ((z, lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ T)))
      (gevs α β ((z, b) :: (Ech a b R ++ T))) := by
  set bs := lerp3 a b s with hbs
  set post := Ech a b R ++ T with hpost
  have pB : (T ++ [(z, bs), (bs, b)] ++ Ech a b R).Perm ((z, bs) :: (bs, b) :: post) := by
    rw [List.append_assoc]; refine List.perm_append_comm.trans ?_
    simp only [hpost, List.cons_append, List.nil_append]; exact List.Perm.refl _
  have pA : (T ++ [(z, b)] ++ Ech a b R).Perm ((z, b) :: post) := by
    rw [List.append_assoc]; refine List.perm_append_comm.trans ?_
    simp only [hpost, List.cons_append, List.nil_append]; exact List.Perm.refl _
  have gB := gen_perm pB (F.gen_fan _ hpwB hkB)
  have gA := gen_perm pA (F.gen_fan _ hpwA hkA)
  have nB := pB.nodup_iff.1 (F.nodup_fan _ hpwB hkB)
  have nA := pA.nodup_iff.1 (F.nodup_fan _ hpwA hkA)
  have nxA := nx_all hpwA
  have nxB := nx_all hpwB
  have nB1 : (z, bs) ∉ (bs, b) :: post := (List.nodup_cons.1 nB).1
  have nB2 : (bs, b) ∉ post := (List.nodup_cons.1 (List.nodup_cons.1 nB).2).1
  have nA1 : (z, b) ∉ post := (List.nodup_cons.1 nA).1
  have hOt := Sl.hOt
  -- the first edge `g = (b, r1)` of `E`
  obtain ⟨r1, R', hR⟩ : ∃ r1 : Pt, ∃ R' : List Pt, R = r1 :: R' := by
    cases R with
    | nil => exact absurd rfl F.hR
    | cons r1 R' => exact ⟨r1, R', rfl⟩
  have hE : Ech a b R = (b, r1) :: chain (r1 :: (R' ++ [a])) := by
    rw [hR]; simp [Ech, chain]
  have hg : (b, r1) ∈ Ech a b R := by rw [hE]; simp
  have hE''E : ∀ e ∈ chain (r1 :: (R' ++ [a])), e ∈ Ech a b R := fun e he => by rw [hE]; simp [he]
  have hgE : (b, r1) ∉ chain (r1 :: (R' ++ [a])) := by
    have := chain_nodup F.ndE
    rw [← Ech, hE] at this
    exact (List.nodup_cons.1 this).1
  have hE''1 : ∀ e ∈ chain (r1 :: (R' ++ [a])), e.1 ≠ b :=
    fun e he h => hgE (F.start_b (hE''E e he) hg h rfl ▸ he)
  have hpost' : post = (b, r1) :: (chain (r1 :: (R' ++ [a])) ++ T) := by rw [hpost, hE]; simp
  have mem_or : ∀ e ∈ chain (r1 :: (R' ++ [a])) ++ T, e ∈ Ech a b R ∨ e ∈ T := by
    intro e he
    rcases List.mem_append.1 he with h | h
    · exact Or.inl (hE''E e h)
    · exact Or.inr h
  have hTp : ∀ f ∈ T, f ∈ post := fun f hf => by simp [hpost, hf]
  -- the fan edges are quiet
  have fanQ : ∀ f ∈ T, ev1 α β f (z, bs) = none ∧ ev1 α β f (bs, b) = none ∧ ev1 α β f (z, b) = none ∧
      ∀ r : ℚ, 0 < r → r < 1 → ¬ ∀ k : Fin 3, 0 < cd α β z bs b k (lerp3 f.1 f.2 r) := by
    intro f hf
    refine ⟨ev1_none_of_NX (nxB f (by simp [hf]) _ (by simp [hbs]) (fun h => nB1 (h ▸ List.mem_cons_of_mem _ (hTp f hf)))),
      ev1_none_of_NX (nxB f (by simp [hf]) _ (by simp [hbs]) (fun h => nB2 (h ▸ hTp f hf))),
      ev1_none_of_NX (nxA f (by simp [hf]) _ (by simp) (fun h => nA1 (h ▸ hTp f hf))), ?_⟩
    intro r h0 h1 hin
    exact hTo f hf r h0 h1 (Sl.inside_btw hin).1
  -- the other edges of `E` are quiet
  have EQ : ∀ e ∈ chain (r1 :: (R' ++ [a])), ev1 α β e (z, bs) = none ∧ ev1 α β e (bs, b) = none ∧
      ev1 α β e (z, b) = none ∧ ∀ r : ℚ, 0 < r → r < 1 → ¬ ∀ k : Fin 3, 0 < cd α β z bs b k (lerp3 e.1 e.2 r) := by
    intro e he
    obtain ⟨q1, q2, q3⟩ := Sl.quiet hA (hE''E e he) (hE''1 e he)
    exact ⟨ev1_none_of_xing α β _ _ q1, ev1_none_of_xing α β _ _ (F.xing_bsb (hE''E e he)).1,
      ev1_none_of_xing α β _ _ q2, q3⟩
  -- no two edges share a point inside the triangle
  have hNFg : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → ∀ r r' : ℚ, 0 < r → r < 1 → 0 < r' → r' < 1 →
      prj α β (lerp3 e.1 e.2 r) = prj α β (lerp3 f.1 f.2 r') →
      ¬ ∀ k : Fin 3, 0 < cd α β z bs b k (lerp3 e.1 e.2 r) := by
    intro e he f hf hef r r' h0 h1 h0' h1' hm hin
    have hinf : ∀ k : Fin 3, 0 < cd α β z bs b k (lerp3 f.1 f.2 r') := by
      intro k
      have := hin k
      fin_cases k <;> simpa [cd, la, lb, lc, hm] using this
    rcases List.mem_append.1 he with he' | he'
    · rcases List.mem_append.1 hf with hf' | hf'
      · obtain ⟨ho, hb⟩ := Sl.inside_btw hin
        have hef' : cp α β a b c e r = cp α β a b c f r' := ch_of_prj hm
        have hc : Crit α β a b c R (cp α β a b c e r) :=
          Or.inr (Or.inl ⟨ho, e, he', f, hf', hef, r, r', h0.le, h1.le, h0'.le, h1'.le, rfl, hef'.symm⟩)
        exact hA _ hc hb
      · exact hTo f hf' r' h0' h1' (Sl.inside_btw hinf).1
    · exact hTo e he' r h0 h1 (Sl.inside_btw hin).1
  have conj_all : ∀ X : Pt, (0 < la α β z bs b X ∧ 0 < lb α β z bs b X ∧ 0 < lc α β z bs b X) →
      ∀ k : Fin 3, 0 < cd α β z bs b k X := by
    intro X h k; fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have gL : xing α β (b, r1) (z, b) = none := by
    cases hx : xing α β (b, r1) (z, b) with
    | none => rfl
    | some x => exact absurd (Sl.xingL hg hx).2 (hA _ (Sl.xingL hg hx).1)
  have gR := F.xing_bsb hg
  have hzb : z ≠ b := by
    intro h; have := Sl.hzb.1; rw [h, ch_b F.hO] at this; exact lt_irrefl _ this
  have hbsb : bs ≠ b := by
    intro h
    have := congrArg Prod.fst (ch_bs (α := α) (β := β) (a := a) (b := b) (c := c) (s := s) F.hO)
    rw [← hbs, h, ch_b F.hO] at this
    simp at this; linarith [F.hs1]
  by_cases hgB : (xing α β (b, r1) (z, bs)).isSome = true
  · -- C-last
    have hn : nonAdj (b, r1) (z, bs) = true := by
      have h2 : r1 ≠ z := by
        intro h; apply F.noE_z Sl.hz Sl.hzb hg 1 zero_le_one le_rfl; rw [cp_one]; simp [h]
      have h3 : (b, r1) ≠ (z, bs) := fun h => hzb (congrArg Prod.fst h).symm
      simp [nonAdj, h2, h3, hbsb]
    have hzB : ∀ x : Xing, xing α β (b, r1) (z, bs) = some x →
        (b, r1).1 2 + x.s * ((b, r1).2 2 - (b, r1).1 2) ≠ (z, bs).1 2 + x.t * ((z, bs).2 2 - (z, bs).1 2) := by
      intro x hx heq
      obtain ⟨-, -, x1, x2, x3, x4⟩ := xing_params α β (b, r1) (z, bs) x hx
      have hp : dpt α β (b, r1) x.s = dpt α β (z, bs) x.t := xing_point α β (b, r1) (z, bs) x hx
      rw [dpt_eq_prj, dpt_eq_prj] at hp
      have hPQ : lerp3 b r1 x.s = lerp3 z bs x.t :=
        pt_eq_of_prj hp (by rw [lerp3_apply, lerp3_apply]; simpa using heq)
      have hQ : lerp3 z bs x.t ∈ tri a b c :=
        tri_sub Sl.hzT (lerp3_mem_tri_ab s F.hs0.le F.hs1.le) F.b_mem_tri
          (lerp3_mem_tri_ab (c := b) x.t x3.le x4.le)
      rcases hF3 (b, r1) hg x.s x1.le x2.le (by simpa [hPQ] using hQ) with h | h
      · have hc : ch α β a b c (lerp3 z bs x.t) = (0, 0) := by
          simp only at h; rw [← hPQ, h, ch_a]
        have h2 := congrArg Prod.snd hc
        rw [ch_lerp, hbs, ch_bs F.hO] at h2
        simp only at h2
        have := Sl.hzb.1
        nlinarith
      · have hc : cp α β a b c (b, r1) x.s = cp α β a b c (b, r1) 0 := by
          simp only at h; simp only [cp]; rw [h, lerp3_zero'']
        exact F.cp_ne hg (ne_of_gt x1) hc
    rw [hpost'] at nB gB gA ⊢
    exact stepCLast
      { hO := hOt, hnd := nB, hpd := gB.pdist, hpd' := gA.pdist, hg1 := rfl, hgB := ⟨hn, hgB⟩, hzB := hzB,
        hstr := fun e he => by
          rcases List.mem_append.1 he with h | h
          · exact ⟨(EQ e h).1, (EQ e h).2.1, (EQ e h).2.2.1⟩
          · exact ⟨(fanQ e h).1, (fanQ e h).2.1, (fanQ e h).2.2.1⟩,
        hNF := fun f hf hgf r r' h0 h1 h0' h1' hm hin =>
          hNFg (b, r1) (by rw [hpost']; simp) f (by rw [hpost']; simp [hf]) hgf r r' h0 h1 h0' h1' hm
            (conj_all _ hin) }
  · -- A0 on the triangle `(z, b, b*)`
    have hgB' : xing α β (b, r1) (z, bs) = none := by simpa using hgB
    have hO' : Odet α β z b bs ≠ 0 := by rw [odet_swap]; exact neg_ne_zero.2 hOt
    have sw : ∀ X : Pt, (∀ k : Fin 3, 0 < cd α β z b bs k X) ↔ (∀ k : Fin 3, 0 < cd α β z bs b k X) :=
      fun X => inside_swap (a := z) (b := bs) (c := b) X
    have gIn : ∀ r : ℚ, 0 < r → r < 1 → ¬ ∀ k : Fin 3, 0 < cd α β z bs b k (lerp3 b r1 r) := by
      intro r h0 h1 hin
      have hout : ∃ k : Fin 3, cd α β z bs b k r1 < 0 := by
        rcases Sl.E_end hg (Or.inr rfl) with h | ⟨hc, h⟩ | ⟨-, h⟩
        · rw [lerp3_one''] at h; exact h
        · exact absurd h (hA _ hc)
        · norm_num at h
      have hin' : ∀ k : Fin 3, 0 < cd α β z bs b k (lerp3 r1 b (1 - r)) := by
        rw [lerp3_rev, sub_sub_cancel]; exact hin
      have hnc := Sl.noCorner hg
      have hnc' := noCorner_rev (α := α) (β := β) _ _ hnc
      obtain ⟨i, hi⟩ := inside_cross (α := α) (β := β) (a := z) (b := bs) (c := b) hOt r1 b (1 - r)
        (by linarith) (by linarith) hin' hout hnc'
      rw [xing_isSome_rev] at hi
      match i, hi with
      | 0, hi => rw [show sideE z bs b 0 = (b, bs) from rfl, gR.2] at hi; exact absurd hi (by simp)
      | 1, hi => rw [show sideE z bs b 1 = (z, b) from rfl, gL] at hi; exact absurd hi (by simp)
      | 2, hi => rw [show sideE z bs b 2 = (z, bs) from rfl, hgB'] at hi; exact absurd hi (by simp)
    have cfg := localA0 hO' post nA (fun h => by
        rcases List.mem_cons.1 h with h | h
        · have h1 : bs = z := congrArg Prod.fst h
          have := Sl.hzb.1
          rw [← h1, hbs, ch_bs F.hO] at this
          exact lt_irrefl _ this
        · exact nB2 h) gA.pdist gB.pdist ?_ ?_
    · exact (Lean42.stepA0 (pre := []) cfg).symm
    · intro e he
      left
      rw [hpost'] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨ev1_none_of_xing α β _ _ hgB', ev1_none_of_xing α β _ _ gL, ev1_none_of_xing α β _ _ gR.1,
          fun r h0 h1 hin => gIn r h0 h1 ((sw _).1 hin)⟩
      · rcases mem_or e he with he' | he'
        · rcases List.mem_append.1 he with h | h
          · obtain ⟨q1, q2, q3, q4⟩ := EQ e h
            exact ⟨q1, q3, q2, fun r h0 h1 hin => q4 r h0 h1 ((sw _).1 hin)⟩
          · obtain ⟨q1, q2, q3, q4⟩ := fanQ e h
            exact ⟨q1, q3, q2, fun r h0 h1 hin => q4 r h0 h1 ((sw _).1 hin)⟩
        · obtain ⟨q1, q2, q3, q4⟩ := fanQ e he'
          exact ⟨q1, q3, q2, fun r h0 h1 hin => q4 r h0 h1 ((sw _).1 hin)⟩
    · intro e he f hf hef r r' h0 h1 h0' h1' hm hin
      have hin2 : ∀ k : Fin 3, 0 < cd α β z b bs k (lerp3 e.1 e.2 r) := by
        intro k; fin_cases k
        · exact hin.1
        · exact hin.2.1
        · exact hin.2.2
      exact hNFg e he f hf hef r r' h0 h1 h0' h1' hm ((sw _).1 hin2)

end fan

end Lean42
