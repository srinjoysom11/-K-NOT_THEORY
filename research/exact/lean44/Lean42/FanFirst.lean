/-
  Lean42.FanFirst -- the first step of the fan: the triangle `(a, b*, z1)` whose corner `a` is the last vertex of `E`.

  `GFirst` collects the data of the first step: the ray of slope `θ'` from `b*` ends at the point `z1` of `ac`.
  If no critical point has slope above `θ'`, the last edge `g = (r, a)` of `E` is a corner edge at `a` and every other
  edge of `E` is a passing strand; the local lemma `localCF` turns the step into Reidemeister moves.
-/
import Lean42.FanX

set_option autoImplicit false

namespace Lean42

/-- the last edge of a chain -/
theorem chain_snoc : ∀ (l : List Pt) (x y : Pt), chain (l ++ [x, y]) = chain (l ++ [x]) ++ [(x, y)]
  | [], x, y => by simp [chain]
  | [w], x, y => by simp [chain]
  | w :: u :: l, x, y => by
    have ih := chain_snoc (u :: l) x y
    simp only [List.cons_append] at ih ⊢
    simp only [chain, ih, List.cons_append]

/-- a point of the closed first fan triangle (rays `ab` and slope `θ'`, side `ac`) -/
theorem fan_loc_first {s θ' : ℚ} (hsh : FanShape s true none (some θ')) (Y : ℚ × ℚ) :
    (fL true Y < 0 ∨ fB s none Y < 0 ∨ fR s (some θ') Y < 0) ∨
    (0 < fL true Y ∧ 0 < fB s none Y ∧ 0 < fR s (some θ') Y) ∨
    (OpenT Y ∧ tau s Y = θ') ∨
    (OnBd Y ∧ θ' ≤ tau s Y) ∨
    (Y.2 = 0 ∧ 0 ≤ Y.1 ∧ Y.1 ≤ s) := by
  obtain ⟨hs0, hs1, hst⟩ := hsh
  obtain ⟨y1, y2⟩ := Y
  simp only [fL, fB, fR, gs, if_true]
  by_cases hout : y1 < 0 ∨ y2 < 0 ∨ (s - y1) - θ' * y2 < 0
  · exact Or.inl hout
  right
  push_neg at hout
  obtain ⟨c1, c2, c3⟩ := hout
  have hθ0 : 0 < θ' := lt_of_lt_of_le hs0 hst
  rcases eq_or_lt_of_le c2 with h2 | h2
  · right; right; right
    subst h2
    exact ⟨rfl, c1, by linarith⟩
  have hy21 : y2 ≤ 1 := by nlinarith
  have htau : θ' ≤ tau s (y1, y2) := by
    show θ' ≤ (s - y1) / y2
    rw [le_div_iff₀ h2]; linarith
  rcases eq_or_lt_of_le c1 with h1 | h1
  · right; right; left
    subst h1
    exact ⟨⟨h2, ⟨le_rfl, h2.le, by simp only; linarith⟩, Or.inl rfl⟩, htau⟩
  rcases eq_or_lt_of_le c3 with h3 | h3
  · right; left
    have hy2 : y2 < 1 := by
      rcases eq_or_lt_of_le hy21 with h | h
      · subst h; nlinarith
      · exact h
    refine ⟨⟨h1, h2, by simp only; nlinarith⟩, ?_⟩
    show (s - y1) / y2 = θ'
    rw [div_eq_iff h2.ne']; linarith
  · left
    exact ⟨h1, h2, h3⟩

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

/-- the data of the first fan step: the ray of slope `θ'` ends at `z'` on `ac` -/
structure GFirst (F : FanCtx α β a b c R s) (z' : Pt) (θ' : ℚ) : Prop where
  hsh : FanShape s true none (some θ')
  hcd : FanCd α β a b c a (lerp3 a b s) z' s true none (some θ')
  hz' : RayOK α β a b c R s z'
  hzb' : OnBd (ch α β a b c z')
  hτ' : tau s (ch α β a b c z') = θ'
  hz'T : z' ∈ tri a b c
  hside : (ch α β a b c z').1 = 0

variable {F : FanCtx α β a b c R s} {z' : Pt} {θ' : ℚ}

theorem GFirst.hOt (Sf : GFirst F z' θ') : Odet α β a (lerp3 a b s) z' ≠ 0 := Sf.hcd.1

theorem GFirst.inside_btw (Sf : GFirst F z' θ') {X : Pt}
    (h : ∀ k : Fin 3, 0 < cd α β a (lerp3 a b s) z' k X) :
    OpenT (ch α β a b c X) ∧ θ' < tau s (ch α β a b c X) := by
  have h' := (fanCd_inside Sf.hcd X).1 h
  obtain ⟨hs0, hs1, hst⟩ := Sf.hsh
  generalize ch α β a b c X = Y at h' ⊢
  obtain ⟨y1, y2⟩ := Y
  obtain ⟨q1, q2, q3⟩ := h'
  simp only [fL, fB, fR, gs, if_true] at q1 q2 q3
  have hθ0 : 0 < θ' := lt_of_lt_of_le hs0 hst
  refine ⟨⟨q1, q2, by simp only; nlinarith⟩, ?_⟩
  show θ' < (s - y1) / y2
  rw [lt_div_iff₀ q2]; linarith

theorem GFirst.b_out (Sf : GFirst F z' θ') : ∃ k : Fin 3, cd α β a (lerp3 a b s) z' k b < 0 := by
  rw [fanCd_outside Sf.hcd, ch_b F.hO]
  right; right
  simp [fR, gs]; linarith [F.hs1]

/-- the edge `(a, b)` of `P` -/
theorem FanCtx.ab_mem (F : FanCtx α β a b c R s) : (a, b) ∈ edges (a :: b :: R) := by
  rw [edges_P]; simp

theorem FanCtx.cp_ab (F : FanCtx α β a b c R s) (t : ℚ) : cp α β a b c (a, b) t = (t, 0) := ch_ab F.hO t

/-- an edge of `E` meets the drawn side `ab` only at its end `a` (as the end of the edge) -/
theorem FanCtx.meet_ab (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R) {r t : ℚ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1) (h : cp α β a b c e r = (t, 0)) :
    (0 < r ∧ r < 1 ∧ nonAdj e (a, b) = true) ∨ (e.2 = a ∧ r = 1 ∧ t = 0) := by
  have hne : e ≠ (a, b) := fun h' => F.ab_notin (h' ▸ he)
  have hm := (dpt_iff_cp F.hO e (a, b) r t).2 (h.trans (F.cp_ab t).symm)
  rcases gm_of_gen F.hG (F.memE he) F.ab_mem hne r t hr0 hr1 ht0 ht1.le hm with
    ⟨hn, h1, h2, -⟩ | ⟨h3, h4, h5⟩ | ⟨-, -, h5⟩
  · exact Or.inl ⟨h1, h2, hn⟩
  · exact Or.inr ⟨h3, h4, h5⟩
  · linarith

/-- an end of an edge of `E` is outside the first fan triangle, critical with slope above `θ'`, or the corner `a` -/
theorem GFirst.E_end (Sf : GFirst F z' θ') {e : Edge} (he : e ∈ Ech a b R) {r : ℚ} (hr : r = 0 ∨ r = 1) :
    (∃ k : Fin 3, cd α β a (lerp3 a b s) z' k (lerp3 e.1 e.2 r) < 0) ∨
      (Crit α β a b c R (cp α β a b c e r) ∧ θ' < tau s (cp α β a b c e r)) ∨ (e.2 = a ∧ r = 1) := by
  have hr0 : 0 ≤ r := by rcases hr with rfl | rfl <;> norm_num
  have hr1 : r ≤ 1 := by rcases hr with rfl | rfl <;> norm_num
  have hcritO : OpenT (cp α β a b c e r) → Crit α β a b c R (cp α β a b c e r) := by
    intro ho
    rcases hr with rfl | rfl
    · exact F.crit_vtx0 he ho
    · exact F.crit_vtx1 he ho
  rcases fan_loc_first Sf.hsh (cp α β a b c e r) with h | h | ⟨ho, h⟩ | ⟨hb, h1⟩ | ⟨h2, h3, h4⟩
  · left; exact (fanCd_outside Sf.hcd _).2 h
  · have h' := (fanCd_inside Sf.hcd (lerp3 e.1 e.2 r)).2 h
    obtain ⟨ho, hb⟩ := Sf.inside_btw h'
    exact Or.inr (Or.inl ⟨hcritO ho, hb⟩)
  · exfalso
    exact F.no_crit_on Sf.hz' (hcritO ho) ho (by rw [h, Sf.hτ'])
  · have hc : Crit α β a b c R (cp α β a b c e r) := Or.inr (Or.inr ⟨hb, e, he, r, hr0, hr1, rfl⟩)
    rcases eq_or_lt_of_le h1 with h1 | h1
    · exfalso
      have := onBd_slope_inj F.hs0 F.hs1 hb Sf.hzb' (by rw [← h1, Sf.hτ'])
      exact F.noE_z Sf.hz' Sf.hzb' he r hr0 hr1 this
    exact Or.inr (Or.inl ⟨hc, h1⟩)
  · right; right
    have hY : cp α β a b c e r = ((cp α β a b c e r).1, 0) := Prod.ext rfl h2
    rcases F.meet_ab he hr0 hr1 h3 (lt_of_le_of_lt h4 F.hs1) hY with ⟨h5, h6, -⟩ | ⟨h5, h6, -⟩
    · exfalso; rcases hr with rfl | rfl <;> linarith
    · exact ⟨h5, h6⟩

/-- a crossing of `E` with the side `(a, z')` is critical with slope above `θ'` -/
theorem GFirst.xingL (Sf : GFirst F z' θ') {e : Edge} (he : e ∈ Ech a b R) {x : Xing}
    (hx : xing α β e (a, z') = some x) :
    Crit α β a b c R (cp α β a b c e x.s) ∧ θ' < tau s (cp α β a b c e x.s) := by
  obtain ⟨-, -, x1, x2, x3, x4⟩ := xing_params α β e (a, z') x hx
  have hp : dpt α β e x.s = dpt α β (a, z') x.t := xing_point α β e (a, z') x hx
  rw [dpt_iff_cp F.hO, cp_eq (e := (a, z'))] at hp
  simp only [cp_zero, cp_one, ch_a] at hp
  obtain ⟨w1, w2, hW⟩ : ∃ w1 w2 : ℚ, ch α β a b c z' = (w1, w2) := ⟨_, _, rfl⟩
  have hzb' := Sf.hzb'; have hτ' := Sf.hτ'; have hside := Sf.hside
  rw [hW] at hzb' hτ' hside hp
  simp only at hp hside
  subst hside
  obtain ⟨hw2, ⟨-, -, b3⟩, -⟩ := hzb'
  simp only at hw2 b3
  set Y := cp α β a b c e x.s with hY
  have y1 : Y.1 = 0 := by rw [hp]; ring
  have y2 : Y.2 = x.t * w2 := by rw [hp]; ring
  have hY2 : 0 < Y.2 := by rw [y2]; positivity
  have hbd : OnBd Y := by
    refine ⟨hY2, ⟨by rw [y1], hY2.le, ?_⟩, Or.inl y1⟩
    rw [y1, y2]; nlinarith
  refine ⟨Or.inr (Or.inr ⟨hbd, e, he, x.s, x1.le, x2.le, rfl⟩), ?_⟩
  rw [← hτ']
  simp only [tau]
  rw [y1, y2]
  have hs0 := F.hs0
  rw [div_lt_div_iff₀ hw2 (by positivity)]
  simp only [sub_zero]
  nlinarith [mul_pos hs0 hw2]

/-- an edge of `E` passes through no corner of the first fan triangle -/
theorem GFirst.noCorner (Sf : GFirst F z' θ') {e : Edge} (he : e ∈ Ech a b R) :
    NoCorner α β a (lerp3 a b s) z' e.1 e.2 := by
  intro t ht0 ht1 j k hjk hj hk
  have hcp : ∀ x : Pt, prj α β (lerp3 e.1 e.2 t) = prj α β x → cp α β a b c e t = ch α β a b c x :=
    fun x h => ch_of_prj h
  rcases corner_of_two Sf.hOt _ hjk hj hk with h | h | h
  · have := hcp _ h
    rw [ch_a] at this
    rcases F.meet_ab he ht0.le ht1.le le_rfl zero_lt_one this with ⟨-, -, -⟩ | ⟨-, h6, -⟩
    · -- an interior meeting with `ab` at the end `a` of `ab` is excluded by genericity
      have hne : e ≠ (a, b) := fun h' => F.ab_notin (h' ▸ he)
      have hm := (dpt_iff_cp F.hO e (a, b) t 0).2 (this.trans (F.cp_ab 0).symm)
      rcases gm_of_gen F.hG (F.memE he) F.ab_mem hne t 0 ht0.le ht1.le le_rfl zero_le_one hm with
        ⟨-, -, -, h7, -⟩ | ⟨-, h7, -⟩ | ⟨-, h7, -⟩
      · exact lt_irrefl _ h7
      · linarith
      · linarith
    · linarith
  · have := hcp _ h
    rw [ch_bs F.hO] at this
    rcases F.hab e he t s ht0.le ht1.le this with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  · exact F.noE_z Sf.hz' Sf.hzb' he t ht0.le ht1.le (hcp _ h)

/-- the only edge of `E` ending at `a` is the last one -/
theorem FanCtx.end_a (F : FanCtx α β a b c R s) {e g : Edge} (he : e ∈ Ech a b R) (hg : g ∈ Ech a b R)
    (he2 : e.2 = a) (hg2 : g.2 = a) : e = g := by
  by_contra hne
  have hm : dpt α β e 1 = dpt α β g 1 := by
    rw [dpt_iff_cp F.hO, cp_one, cp_one, he2, hg2]
  rcases gm_of_gen F.hG' (F.memE' he) (F.memE' hg) hne 1 1 zero_le_one le_rfl zero_le_one le_rfl hm with
    ⟨-, -, h1, -⟩ | ⟨-, -, h3⟩ | ⟨-, h3, -⟩
  · exact lt_irrefl (1 : ℚ) h1
  · norm_num at h3
  · norm_num at h3

/-- no edge of `E` starts at `a` -/
theorem FanCtx.fst_ne_a (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R) : e.1 ≠ a := by
  intro h
  have h1 : e.1 ∈ (b :: (R ++ [a])).dropLast := by
    rw [← chain_fst]; exact List.mem_map_of_mem he
  rw [h] at h1
  have hnd := F.ndE
  have hdl : (b :: (R ++ [a])).dropLast = b :: R := by
    rw [← List.cons_append, List.dropLast_concat]
  rw [hdl] at h1
  rw [← List.cons_append] at hnd
  exact (List.nodup_append.1 hnd).2.2 _ h1 _ (List.mem_singleton_self a) rfl

/-- an edge of `E` not ending at `a` is free for the first fan triangle -/
theorem GFirst.free (Sf : GFirst F z' θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    {e : Edge} (he : e ∈ Ech a b R) (he2 : e.2 ≠ a) : Free α β a (lerp3 a b s) z' e.1 e.2 := by
  apply free_of_notin Sf.hOt
  intro t h0 h1 hin
  have hsub := tri_sub (a := a) (b := b) (c := c) (lerp3_mem_tri_ab 0 le_rfl zero_le_one |> fun h => by
      simpa [lerp3] using h) (lerp3_mem_tri_ab s F.hs0.le F.hs1.le) Sf.hz'T
  have hd := indrawn_of_mem_tri Sf.hOt hin
  rcases hF3 e he t h0 h1 (hsub hin) with h | h
  · -- the point `a`: only the end of the last edge
    have hc : cp α β a b c e t = (0, 0) := by simp only [cp, h, ch_a]
    rcases F.meet_ab he h0 h1 le_rfl zero_lt_one hc with ⟨h5, h6, -⟩ | ⟨h5, -, -⟩
    · have hne : e ≠ (a, b) := fun h' => F.ab_notin (h' ▸ he)
      have hm := (dpt_iff_cp F.hO e (a, b) t 0).2 (hc.trans (F.cp_ab 0).symm)
      rcases gm_of_gen F.hG (F.memE he) F.ab_mem hne t 0 h0 h1 le_rfl zero_le_one hm with
        ⟨-, -, -, h7, -⟩ | ⟨-, h7, -⟩ | ⟨-, h7, -⟩
      · exact lt_irrefl _ h7
      · linarith
      · linarith
    · exact he2 h5
  · rw [h] at hd
    obtain ⟨k, hk⟩ := Sf.b_out
    obtain ⟨d1, d2, d3⟩ := hd
    fin_cases k <;> simp [cd] at hk <;> linarith

/-- the last edge of `E` is free at its interior points -/
theorem GFirst.freeOpen (Sf : GFirst F z' θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    {g : Edge} (hg : g ∈ Ech a b R) (hg2 : g.2 = a) : FreeOpen α β a (lerp3 a b s) z' g.1 g.2 := by
  intro t h0 h1 hin h0'
  have hsub := tri_sub (a := a) (b := b) (c := c) (lerp3_mem_tri_ab 0 le_rfl zero_le_one |> fun h => by
      simpa [lerp3] using h) (lerp3_mem_tri_ab s F.hs0.le F.hs1.le) Sf.hz'T
  have hT := H0 Sf.hOt _ hin h0'
  rcases hF3 g hg t h0.le h1.le (hsub hT) with h | h
  · have hc : cp α β a b c g t = cp α β a b c g 1 := by
      simp only [cp, h]; rw [lerp3_one'', hg2]
    exact F.cp_ne hg (ne_of_lt h1) hc
  · rw [h] at hin
    obtain ⟨k, hk⟩ := Sf.b_out
    obtain ⟨d1, d2, d3⟩ := hin
    fin_cases k <;> simp [cd] at hk <;> linarith

theorem GFirst.nonAdjR (Sf : GFirst F z' θ') {e : Edge} (he : e ∈ Ech a b R) :
    nonAdj e (z', lerp3 a b s) = true := by
  have h1 : e.2 ≠ z' := by
    intro h; apply F.noE_z Sf.hz' Sf.hzb' he 1 zero_le_one le_rfl; rw [cp_one, h]
  have h2 : lerp3 a b s ≠ e.1 := by
    intro h
    rcases F.hab e he 0 s le_rfl zero_le_one (by rw [cp_zero, ← h, ch_bs F.hO]) with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  have h3 : e ≠ (z', lerp3 a b s) := by
    intro h
    rcases F.hab e he 1 s zero_le_one le_rfl (by rw [cp_one, h, ch_bs F.hO]) with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  simp [nonAdj, h1, h2, h3]

theorem GFirst.nonAdjB (_Sf : GFirst F z' θ') {e : Edge} (he : e ∈ Ech a b R) (he2 : e.2 ≠ a) :
    nonAdj e (a, lerp3 a b s) = true := by
  have h2 : lerp3 a b s ≠ e.1 := by
    intro h
    rcases F.hab e he 0 s le_rfl zero_le_one (by rw [cp_zero, ← h, ch_bs F.hO]) with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  have h3 : e ≠ (a, lerp3 a b s) := fun h => F.fst_ne_a he (by rw [h])
  simp [nonAdj, he2, h2, h3]

/-- the last edge of `E` is `(r, a)` -/
theorem FanCtx.E_last (F : FanCtx α β a b c R s) :
    ∃ E' : List Edge, ∃ r : Pt, Ech a b R = E' ++ [(r, a)] := by
  rcases List.eq_nil_or_concat R with h | ⟨R', r, h⟩
  · exact absurd h F.hR
  · refine ⟨chain (b :: R' ++ [r]), r, ?_⟩
    have := chain_snoc (b :: R') r a
    simp only [List.concat_eq_append] at h
    simp only [Ech, h, List.cons_append, List.append_assoc, List.singleton_append] at this ⊢
    exact this

/-- **The first step.** -/
theorem GFirst.stepFirst (Sf : GFirst F z' θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (hpwB : [(a, lerp3 a b s), (lerp3 a b s, b)].Pairwise (NX α β))
    (hkB : ∀ h ∈ [(a, lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hpwA : [(a, z'), (z', lerp3 a b s), (lerp3 a b s, b)].Pairwise (NX α β))
    (hkA : ∀ h ∈ [(a, z'), (z', lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hTo : ∀ r : ℚ, 0 < r → r < 1 → ¬ OpenT (cp α β a b c (lerp3 a b s, b) r))
    (hA : ∀ Y, Crit α β a b c R Y → ¬ θ' < tau s Y) :
    ColEq (gevs α β ((a, lerp3 a b s) :: (lerp3 a b s, b) :: Ech a b R))
      (gevs α β ((a, z') :: (z', lerp3 a b s) :: (lerp3 a b s, b) :: Ech a b R)) := by
  set bs := lerp3 a b s with hbs
  have gB : Gen α β ((a, bs) :: (bs, b) :: Ech a b R) := by simpa using F.gen_fan _ hpwB hkB
  have gA : Gen α β ((a, z') :: (z', bs) :: (bs, b) :: Ech a b R) := by simpa using F.gen_fan _ hpwA hkA
  have nB : ((a, bs) :: (bs, b) :: Ech a b R).Nodup := by simpa using F.nodup_fan _ hpwB hkB
  have nA : ((a, z') :: (z', bs) :: (bs, b) :: Ech a b R).Nodup := by simpa using F.nodup_fan _ hpwA hkA
  have nA1 : (a, z') ∉ (z', bs) :: (bs, b) :: Ech a b R := (List.nodup_cons.1 nA).1
  have nA2 : (z', bs) ∉ (bs, b) :: Ech a b R := (List.nodup_cons.1 (List.nodup_cons.1 nA).2).1
  have nxAL : NX α β (a, z') (bs, b) := List.rel_of_pairwise_cons hpwA (by simp)
  have nxAR : NX α β (z', bs) (bs, b) := List.rel_of_pairwise_cons hpwA.of_cons (by simp)
  have nxBB : NX α β (a, bs) (bs, b) := List.rel_of_pairwise_cons hpwB (by simp)
  have hOt := Sf.hOt
  obtain ⟨E', r, hE⟩ := F.E_last
  have hg : (r, a) ∈ Ech a b R := by rw [hE]; simp
  have hEnd : (Ech a b R).Nodup := chain_nodup F.ndE
  have hgE' : (r, a) ∉ E' := by
    rw [hE] at hEnd
    intro h
    exact (List.nodup_append.1 hEnd).2.2 _ h _ (List.mem_singleton_self _) rfl
  have hE'E : ∀ e ∈ E', e ∈ Ech a b R := fun e he => by rw [hE]; simp [he]
  have hE'2 : ∀ e ∈ E', e.2 ≠ a := fun e he h2 => hgE' (F.end_a (hE'E e he) hg h2 rfl ▸ he)
  -- no edge of `E` crosses `(a, z')`
  have hxL : ∀ e ∈ Ech a b R, xing α β e (a, z') = none := by
    intro e he
    cases hx : xing α β e (a, z') with
    | none => rfl
    | some x => exact absurd (Sf.xingL he hx).2 (hA _ (Sf.xingL he hx).1)
  have hpost : (bs, b) :: Ech a b R = ((bs, b) :: E') ++ [(r, a)] := by rw [hE]; simp
  have fan_or : ∀ e ∈ ((bs, b) :: E') ++ [(r, a)], e = (bs, b) ∨ e ∈ Ech a b R := by
    intro e he
    rw [← hpost] at he
    rcases List.mem_cons.1 he with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hz'a : z' ≠ a := by
    intro h
    have := Sf.hzb'.1
    rw [h, ch_a] at this
    exact lt_irrefl _ this
  rw [hpost] at gB gA nB nA1 nA2 ⊢
  refine localCF hOt ((bs, b) :: E') (r, a) rfl nB ?_ (fun h => nA1 (List.mem_cons_of_mem _ h)) gB.pdist gA.pdist ?_ (Sf.noCorner hg) (hxL _ hg) ?_
    (Sf.nonAdjR hg) (Sf.freeOpen hF3 hg rfl) ?_ ?_
  · intro h
    rcases List.mem_cons.1 h with h | h
    · exact hz'a (congrArg Prod.fst h)
    · exact nA2 h
  · rcases Sf.E_end hg (Or.inl rfl) with h | ⟨hc, h⟩ | ⟨-, h⟩
    · simpa [lerp3_zero''] using h
    · exact absurd h (hA _ hc)
    · norm_num at h
  · cases hx : xing α β (r, a) (a, bs) with
    | none => rfl
    | some y =>
      exfalso
      obtain ⟨-, -, y1, y2, y3, y4⟩ := xing_params α β (r, a) (a, bs) y hx
      have hp : dpt α β (r, a) y.s = dpt α β (a, bs) y.t := xing_point α β (r, a) (a, bs) y hx
      rw [dpt_iff_cp F.hO] at hp
      have hc : cp α β a b c (r, a) y.s = (y.t * s, 0) := by
        rw [hp]; simp only [cp, ch_lerp, ch_a, hbs, ch_bs F.hO]; ext <;> simp
      have hs1 := F.hs1
      rcases F.meet_ab hg y1.le y2.le (mul_pos y3 F.hs0).le (by nlinarith) hc with ⟨-, -, hn⟩ | ⟨-, h6, -⟩
      · simp [nonAdj] at hn
      · linarith
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · left
      refine ⟨ev1_none_of_NX nxAL.symm, ev1_none_of_NX nxBB.symm, ev1_none_of_NX nxAR.symm, ?_⟩
      intro t h0 h1 hin
      exact hTo t h0 h1 (Sf.inside_btw hin).1
    · right
      have heE := hE'E e he
      have he2 := hE'2 e he
      have o : ∀ r : ℚ, (r = 0 ∨ r = 1) → ∃ k : Fin 3, cd α β a bs z' k (lerp3 e.1 e.2 r) < 0 := by
        intro r hr
        rcases Sf.E_end heE hr with h | ⟨hc, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h (hA _ hc)
        · exact absurd h he2
      have o0 := o 0 (Or.inl rfl)
      have o1 := o 1 (Or.inr rfl)
      rw [lerp3_zero''] at o0; rw [lerp3_one''] at o1
      exact ⟨Sf.free hF3 heE he2, o0, o1, Sf.noCorner heE, by simp [hxL e heE], Sf.nonAdjB heE he2,
        Sf.nonAdjR heE⟩
  · intro e he f hf hef t t' h0 h1 h0' h1' hm hin
    have hin' : ∀ k : Fin 3, 0 < cd α β a bs z' k (lerp3 e.1 e.2 t) := by
      intro k; fin_cases k
      · exact hin.1
      · exact hin.2.1
      · exact hin.2.2
    have hinf : ∀ k : Fin 3, 0 < cd α β a bs z' k (lerp3 f.1 f.2 t') := by
      intro k
      have := hin' k
      fin_cases k <;> simpa [cd, la, lb, lc, hm] using this
    rcases fan_or e he with rfl | he'
    · exact hTo t h0 h1 (Sf.inside_btw hin').1
    rcases fan_or f hf with rfl | hf'
    · exact hTo t' h0' h1' (Sf.inside_btw hinf).1
    obtain ⟨ho, hb⟩ := Sf.inside_btw hin'
    have hef' : cp α β a b c e t = cp α β a b c f t' := ch_of_prj hm
    have hc : Crit α β a b c R (cp α β a b c e t) :=
      Or.inr (Or.inl ⟨ho, e, he', f, hf', hef, t, t', h0.le, h1.le, h0'.le, h1'.le, rfl, hef'.symm⟩)
    exact hA _ hc hb

end fan

end Lean42
