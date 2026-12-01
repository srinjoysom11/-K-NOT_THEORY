/-
  Lean42.StepA1s -- the elementary step in which one strand `e0` cuts the corner `a` of the fan triangle: it crosses the
  new side `L` and the old side `B` (DELTA_TO_R.md, section 3, case A1s).  The code changes by a renaming: the crossing of
  `e0` with `B` becomes its crossing with `L`; the crossings of the passive chords with `B` become crossings with `R`.
-/
import Lean42.Order2

namespace Lean42

section a1s
variable {α β : ℚ} {a b c tA tB tC : Pt} {pre post : List Edge}

/-- where the crossings with `B` go: to `L` for the strand `e0`, to `R` for every other strand -/
def sdE (L R e0 y : Edge) : Edge := if y = e0 then L else R

/-- the renaming of the crossing names -/
def sw3 (B L R e0 : Edge) (n : CName) : CName :=
  ((if n.1 = B then sdE L R e0 n.2 else n.1), (if n.2 = B then sdE L R e0 n.1 else n.2))

theorem sw3_left (B L R e0 e : Edge) (hne : e ≠ B) : sw3 B L R e0 (e, B) = (e, sdE L R e0 e) := by
  simp [sw3, hne]

theorem sw3_right (B L R e0 e : Edge) (hne : e ≠ B) : sw3 B L R e0 (B, e) = (sdE L R e0 e, e) := by
  simp [sw3, hne]

theorem sw3_fix (B L R e0 e f : Edge) (he : e ≠ B) (hf : f ≠ B) : sw3 B L R e0 (e, f) = (e, f) := by
  simp [sw3, he, hf]

/-- a strand without events with the three sides: its code does not change -/
theorem strand_none_code (a b : ℚ) (pre post : List Edge) (B L R e : Edge)
    (hnd : ((evOn a b (pre ++ B :: post) e).map Prod.fst).Nodup)
    (hnd' : ((evOn a b (pre ++ L :: R :: post) e).map Prod.fst).Nodup)
    (h1 : ev1 a b e B = none) (h2 : ev1 a b e L = none) (h3 : ev1 a b e R = none)
    (ρ : GEv CName → GEv CName) (hfix : ∀ z ∈ evOn a b pre e ++ evOn a b post e, ρ z.2 = z.2) :
    gcode a b (pre ++ L :: R :: post) e = (gcode a b (pre ++ B :: post) e).map ρ := by
  refine strand_map a b pre post B L R e hnd hnd' ?_ ρ hfix ?_
  · intro z _
    left
    rw [h1, h2, h3]
    simp [sortPar_nil]
  · rw [h1, h2, h3]
    simp [sortPar_nil]

theorem er_rename_gen2 (σ : CName → CName) (e B S : Edge) (h1 : σ (e, B) = (e, S)) (h2 : σ (B, e) = (S, e))
    (o o' p : Bool) :
    (⟨if o then (e, S) else (S, e), o', p⟩ : GEv CName) =
      (⟨if o then (e, B) else (B, e), o', p⟩ : GEv CName).rename σ := by
  cases o <;> simp [GEv.rename, h1, h2]

/-- **The events of a strand with feet on `B` and on a new side, seen from the path.** -/
theorem two_arc (hO : Odet α β a b c ≠ 0) (j : Fin 3) (hj : j ≠ 2) (hj2 : j = 0 ∨ j = 1) (e : Edge)
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ y : Pt, 0 ≤ la α β a b c y → 0 ≤ lb α β a b c y → 0 ≤ lc α β a b c y → InDrawn α β tA tB tC y)
    (hnaB : nonAdj e (sideE a b c 2) = true) (hnaS : nonAdj e (sideE a b c j) = true)
    (xB xS : Xing) (hxB : xing α β e (sideE a b c 2) = some xB) (hxS : xing α β e (sideE a b c j) = some xS)
    (hfr : Free α β tA tB tC e.1 e.2) (σ : CName → CName)
    (h1 : σ (e, sideE a b c 2) = (e, sideE a b c j)) (h2 : σ (sideE a b c 2, e) = (sideE a b c j, e)) :
    ∃ E' : GEv CName, ev1 α β (sideE a b c 2) e = some (xB.t, E') ∧
      ev1 α β (sideE a b c j) e = some (xS.t, E'.rename σ) ∧ (∃ y : Xing, xing α β (sideE a b c j) e = some y ∧ y.s = xS.t) := by
  obtain ⟨hov, hp1, hp2⟩ := two_cross hO 2 j (Ne.symm hj) e.1 e.2 xB xS hxB hxS hpa hpb hpc hdr hfr
  have hk : kap 2 * kap j = -1 := by
    fin_cases j
    · simp [kap]
    · simp [kap]
    · exact absurd rfl hj
  have hpos := hp1 hk
  obtain ⟨sB, zB, pB, tB', rB⟩ := xing_side hO 2 e.1 e.2 xB hxB
  obtain ⟨sS, zS, pS, tS', rS⟩ := xing_side hO j e.1 e.2 xS hxS
  have hzB := hz_of_hgt (tA := tA) (tB := tB) (tC := tC) α β e.1 e.2 (sideE a b c 2).1 (sideE a b c 2).2 xB hxB
    (side_plane 2 hpa hpb hpc).1 (side_plane 2 hpa hpb hpc).2
    (hfr.ne _ rB.1.le rB.2.1.le (side_indrawn hO 2 e.1 e.2 xB hxB hdr))
  have hzS := hz_of_hgt (tA := tA) (tB := tB) (tC := tC) α β e.1 e.2 (sideE a b c j).1 (sideE a b c j).2 xS hxS
    (side_plane j hpa hpb hpc).1 (side_plane j hpa hpb hpc).2
    (hfr.ne _ rS.1.le rS.2.1.le (side_indrawn hO j e.1 e.2 xS hxS hdr))
  have hsB := ev1_swap α β e (sideE a b c 2) hnaB xB hxB hzB
  have hsS := ev1_swap α β e (sideE a b c j) hnaS xS hxS hzS
  obtain ⟨y, hy, hys, -, -⟩ := xing_swap α β e (sideE a b c j) xS hxS hzS
  refine ⟨⟨if xB.eOver then (e, sideE a b c 2) else (sideE a b c 2, e), !xB.eOver, xB.pos⟩, hsB, ?_, ⟨y, hy, hys⟩⟩
  rw [hsS, ← hov, ← hpos]
  rw [er_rename_gen2 σ e (sideE a b c 2) (sideE a b c j) h1 h2 xB.eOver (!xB.eOver) xB.pos]

theorem rename_fix_gen (σ : CName → CName) (e f : Edge) (z : GEv CName) (hz : z.cid = (e, f) ∨ z.cid = (f, e))
    (g1 : σ (e, f) = (e, f)) (g2 : σ (f, e) = (f, e)) : z.rename σ = z := by
  obtain ⟨c, o, p⟩ := z
  simp only [GEv.rename]
  rcases hz with h | h <;> (simp only at h; subst h; simp [g1, g2])

/-- a strand that cuts the corner: it crosses `L` and `B` and not `R` -/
def CrossLB (α β : ℚ) (a b c tA tB tC : Pt) (e : Edge) : Prop :=
  nonAdj e (a, b) = true ∧ nonAdj e (a, c) = true ∧ (xing α β e (a, b)).isSome ∧ (xing α β e (a, c)).isSome ∧
    ev1 α β e (c, b) = none ∧ Free α β tA tB tC e.1 e.2

/-- the hypotheses of the step A1s -/
structure A1sCfg (α β : ℚ) (a b c tA tB tC : Pt) (pre post : List Edge) (e0 : Edge) : Prop where
  hO : Odet α β a b c ≠ 0
  hnd : (pre ++ (a, b) :: post).Nodup
  hRn : (c, b) ∉ pre ++ (a, b) :: post
  hLn : (a, c) ∉ pre ++ post
  hpd : ParDistinct α β (pre ++ (a, b) :: post)
  hpd' : ParDistinct α β (pre ++ (a, c) :: (c, b) :: post)
  hpa : hgt α β tA tB tC a = 0
  hpb : hgt α β tA tB tC b = 0
  hpc : hgt α β tA tB tC c = 0
  hdr : ∀ x : Pt, 0 ≤ la α β a b c x → 0 ≤ lb α β a b c x → 0 ≤ lc α β a b c x → InDrawn α β tA tB tC x
  he0 : e0 ∈ pre ++ post
  hcr : CrossLB α β a b c tA tB tC e0
  hstr : ∀ e ∈ pre ++ post, e ≠ e0 → ev1 α β e (a, c) = none ∧
    ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e)
  hNF : ∀ e ∈ pre ++ post, ∀ f ∈ pre ++ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2

theorem a1s_strand {e0 : Edge} (cfg : A1sCfg α β a b c tA tB tC pre post e0) (e : Edge) (he : e ∈ pre ++ post) :
    gcode α β (pre ++ (a, c) :: (c, b) :: post) e =
      (gcode α β (pre ++ (a, b) :: post) e).map (GEv.rename (sw3 (a, b) (a, c) (c, b) e0)) := by
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid cfg.hnd
  have hfB : ∀ f ∈ pre ++ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have hes : e ∈ pre ++ (a, b) :: post := by
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hes' : e ∈ pre ++ (a, c) :: (c, b) :: post := by
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hfixF : ∀ f ∈ pre ++ post, sw3 (a, b) (a, c) (c, b) e0 (e, f) = (e, f) ∧
      sw3 (a, b) (a, c) (c, b) e0 (f, e) = (f, e) := fun f hf =>
    ⟨sw3_fix _ _ _ _ _ _ (hfB e he) (hfB f hf), sw3_fix _ _ _ _ _ _ (hfB f hf) (hfB e he)⟩
  by_cases he0 : e = e0
  · subst he0
    obtain ⟨hn1, hn2, hB, hL, hR0, hfr⟩ := cfg.hcr
    obtain ⟨xB, hxB⟩ := Option.isSome_iff_exists.1 hB
    obtain ⟨xL, hxL⟩ := Option.isSome_iff_exists.1 hL
    exact strand_two_code cfg.hO 1 (by decide) (Or.inr rfl) pre post cfg.hnd cfg.hRn cfg.hLn cfg.hpd cfg.hpd'
      cfg.hpa cfg.hpb cfg.hpc cfg.hdr e he hn1 hn2 xB xL hxB hxL (fun h => absurd h (by decide)) (fun _ => hR0) hfr
      (cfg.hNF e he) (sw3 (a, b) (a, c) (c, b) e) ((sw3_left _ _ _ _ _ (hfB e he)).trans (by simp [sdE, sideE])) ((sw3_right _ _ _ _ _ (hfB e he)).trans (by simp [sdE, sideE])) hfixF
  · obtain ⟨hLn, hcase⟩ := cfg.hstr e he he0
    rcases hcase with ⟨h1, h2⟩ | ⟨hn1, hn2, hB, hR, hfr⟩
    · refine strand_none_code α β pre post (a, b) (a, c) (c, b) e (cfg.hpd e hes) (cfg.hpd' e hes') h1 hLn h2 _ ?_
      intro z hz
      rcases List.mem_append.1 hz with h | h
      · obtain ⟨f, hf, hc⟩ := evOn_cid _ _ _ _ _ h
        exact rename_fix_gen _ e f z.2 hc (hfixF f (List.mem_append_left _ hf)).1 (hfixF f (List.mem_append_left _ hf)).2
      · obtain ⟨f, hf, hc⟩ := evOn_cid _ _ _ _ _ h
        exact rename_fix_gen _ e f z.2 hc (hfixF f (List.mem_append_right _ hf)).1 (hfixF f (List.mem_append_right _ hf)).2
    · obtain ⟨xB, hxB⟩ := Option.isSome_iff_exists.1 hB
      obtain ⟨xR, hxR⟩ := Option.isSome_iff_exists.1 hR
      exact strand_two_code cfg.hO 0 (by decide) (Or.inl rfl) pre post cfg.hnd cfg.hRn cfg.hLn cfg.hpd cfg.hpd'
        cfg.hpa cfg.hpb cfg.hpc cfg.hdr e he hn1 hn2 xB xR hxB hxR (fun _ => hLn) (fun h => absurd h (by decide)) hfr
        (cfg.hNF e he) (sw3 (a, b) (a, c) (c, b) e0) ((sw3_left _ _ _ _ _ (hfB e he)).trans (by simp [sdE, sideE, he0])) ((sw3_right _ _ _ _ _ (hfB e he)).trans (by simp [sdE, sideE, he0])) hfixF

/-- the three kinds of strands of the step A1s, with the events they produce on the old and the new arcs -/
def A1sCls (α β : ℚ) (a b c : Pt) (σ : CName → CName) (e0 e : Edge) : Prop :=
  (e = e0 ∧ ∃ (xB xL : Xing) (E : GEv CName), xing α β e (a, b) = some xB ∧ xing α β e (a, c) = some xL ∧
      ev1 α β (a, b) e = some (xB.t, E) ∧ ev1 α β (a, c) e = some (xL.t, E.rename σ) ∧ ev1 α β (c, b) e = none ∧
      kR α β (a, c) e = xL.t ∧ (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e))) ∨
  (e ≠ e0 ∧ ev1 α β (a, b) e = none ∧ ev1 α β (a, c) e = none ∧ ev1 α β (c, b) e = none) ∨
  (e ≠ e0 ∧ ∃ (xB xR : Xing) (E : GEv CName), xing α β e (a, b) = some xB ∧ xing α β e (c, b) = some xR ∧
      ev1 α β (a, b) e = some (xB.t, E) ∧ ev1 α β (c, b) e = some (xR.t, E.rename σ) ∧ ev1 α β (a, c) e = none ∧
      kR α β (c, b) e = xR.t ∧ (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e)))

theorem a1s_cls {e0 : Edge} (cfg : A1sCfg α β a b c tA tB tC pre post e0) (e : Edge) (he : e ∈ pre ++ post) :
    A1sCls α β a b c (sw3 (a, b) (a, c) (c, b) e0) e0 e := by
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid cfg.hnd
  have hfB : ∀ f ∈ pre ++ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  by_cases he0 : e = e0
  · subst he0
    obtain ⟨hn1, hn2, hB, hL, hR0, hfr⟩ := cfg.hcr
    obtain ⟨xB, hxB⟩ := Option.isSome_iff_exists.1 hB
    obtain ⟨xL, hxL⟩ := Option.isSome_iff_exists.1 hL
    obtain ⟨E, h1, h2, ⟨y, hy, hys⟩⟩ := two_arc cfg.hO 1 (by decide) (Or.inr rfl) e cfg.hpa cfg.hpb cfg.hpc cfg.hdr
      hn1 hn2 xB xL hxB hxL hfr (sw3 (a, b) (a, c) (c, b) e)
      ((sw3_left _ _ _ _ _ (hfB e he)).trans (by simp [sdE, sideE]))
      ((sw3_right _ _ _ _ _ (hfB e he)).trans (by simp [sdE, sideE]))
    have hy' : xing α β (a, c) e = some y := hy
    refine Or.inl ⟨rfl, xB, xL, E, hxB, hxL, h1, h2, ev1_none_symm _ _ _ _ hR0, ?_, ?_⟩
    · simp [kR, hy', hys]
    · exact (ev1_cid α β (a, b) e _ h1).symm
  · obtain ⟨hLn, hcase⟩ := cfg.hstr e he he0
    rcases hcase with ⟨h1, h2⟩ | ⟨hn1, hn2, hB, hR, hfr⟩
    · exact Or.inr (Or.inl ⟨he0, ev1_none_symm _ _ _ _ h1, ev1_none_symm _ _ _ _ hLn, ev1_none_symm _ _ _ _ h2⟩)
    · obtain ⟨xB, hxB⟩ := Option.isSome_iff_exists.1 hB
      obtain ⟨xR, hxR⟩ := Option.isSome_iff_exists.1 hR
      obtain ⟨E, h1, h2, ⟨y, hy, hys⟩⟩ := two_arc cfg.hO 0 (by decide) (Or.inl rfl) e cfg.hpa cfg.hpb cfg.hpc cfg.hdr
        hn1 hn2 xB xR hxB hxR hfr (sw3 (a, b) (a, c) (c, b) e0)
        ((sw3_left _ _ _ _ _ (hfB e he)).trans (by simp [sdE, sideE, he0]))
        ((sw3_right _ _ _ _ _ (hfB e he)).trans (by simp [sdE, sideE, he0]))
      have hy' : xing α β (c, b) e = some y := hy
      refine Or.inr (Or.inr ⟨he0, xB, xR, E, hxB, hxR, h1, h2, ev1_none_symm _ _ _ _ hLn, ?_, ?_⟩)
      · simp [kR, hy', hys]
      · exact (ev1_cid α β (a, b) e _ h1).symm

theorem cid_eq_strand (B e e' : Edge) (heB : e ≠ B) (he'B : e' ≠ B) (c1 c2 : CName)
    (h1 : c1 = (e, B) ∨ c1 = (B, e)) (h2 : c2 = (e', B) ∨ c2 = (B, e')) (h : c1 = c2) : e = e' := by
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> rw [h2] at h <;> simp at h <;> tauto

/-- the map of events from the old arc to the new path in the step A1s -/
def PhiA1 (α β : ℚ) (a b c : Pt) (σ : CName → CName) (e0 : Edge) (z : ℚ × GEv CName) : ℚ × GEv CName :=
  if oth (a, b) z.2.cid = e0 then (kR α β (a, c) e0, z.2.rename σ)
  else (kR α β (c, b) (oth (a, b) z.2.cid) + 1, z.2.rename σ)

theorem a1s_arc {e0 : Edge} (cfg : A1sCfg α β a b c tA tB tC pre post e0) :
    gcode α β (pre ++ (a, c) :: (c, b) :: post) (a, c) ++ gcode α β (pre ++ (a, c) :: (c, b) :: post) (c, b) =
      (gcode α β (pre ++ (a, b) :: post) (a, b)).map (GEv.rename (sw3 (a, b) (a, c) (c, b) e0)) := by
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid cfg.hnd
  have hfB : ∀ f ∈ pre ++ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have hRO : (c, b) ∉ pre ++ post := fun h => cfg.hRn (by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hfR : ∀ f ∈ pre ++ post, f ≠ (c, b) := fun f hf h => hRO (h ▸ hf)
  have hcls := a1s_cls cfg
  have hB0 : ∀ z, ev1 α β (a, b) e0 = some z → True := fun _ _ => trivial
  refine arc_unified α β pre post (a, b) (a, c) (c, b) (nonAdj_LR a b c) (nonAdj_RL a b c)
    (PhiA1 α β a b c (sw3 (a, b) (a, c) (c, b) e0) e0) (GEv.rename (sw3 (a, b) (a, c) (c, b) e0)) ?_ ?_ ?_
    (cfg.hpd _ (List.mem_append_right _ List.mem_cons_self))
    (cfg.hpd' _ (List.mem_append_right _ List.mem_cons_self))
    (cfg.hpd' _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_ ?_
  · intro z; unfold PhiA1; split_ifs <;> rfl
  · -- the strands
    intro e he
    rcases hcls e he with ⟨rfl, xB, xL, E, hxB, hxL, h1, h2, h3, h4, h5⟩ | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR, E, hxB, hxR, h1, h2, h3, h4, h5⟩
    · rw [h1, h2, h3]
      have ho : oth (a, b) E.cid = e := oth_eq _ e (hfB e he) _ (h5.symm)
      simp only [Option.toList_some, Option.toList_none, List.map_cons, List.map_nil, List.nil_append, List.append_nil]
      unfold PhiA1
      simp only [ho, if_true, h4]
    · rw [h1, h2, h3]; simp
    · rw [h1, h2, h3]
      have ho : oth (a, b) E.cid = e := oth_eq _ e (hfB e he) _ (h5.symm)
      simp only [Option.toList_some, Option.toList_none, List.map_cons, List.map_nil, List.nil_append, List.append_nil, shift1]
      unfold PhiA1
      simp only [ho, hne, if_false, h4]
  · -- monotonicity
    intro x hx y hy hxy
    have hxO := hx
    have hyO := hy
    rw [evOn_old] at hxO hyO
    have hFromStrand : ∀ w ∈ evOn α β (pre ++ post) (a, b), ∃ e ∈ pre ++ post, ev1 α β (a, b) e = some w := by
      intro w hw
      obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hw
      exact ⟨f, hf, h⟩
    obtain ⟨e, he, hxe⟩ := hFromStrand x hxO
    obtain ⟨e', he', hye⟩ := hFromStrand y hyO
    have hPhi : ∀ (e : Edge) (he : e ∈ pre ++ post) (w : ℚ × GEv CName), ev1 α β (a, b) e = some w →
        (w.2.cid = (e, (a, b)) ∨ w.2.cid = ((a, b), e)) ∧
        ((e = e0 ∧ ∃ (xB xL : Xing), xing α β e (a, b) = some xB ∧ xing α β e (a, c) = some xL ∧ w.1 = xB.t ∧
          (PhiA1 α β a b c (sw3 (a, b) (a, c) (c, b) e0) e0 w).1 = xL.t) ∨
        (e ≠ e0 ∧ ∃ (xB xR : Xing) (E' : GEv CName), xing α β e (a, b) = some xB ∧ xing α β e (c, b) = some xR ∧ w.1 = xB.t ∧
          (PhiA1 α β a b c (sw3 (a, b) (a, c) (c, b) e0) e0 w).1 = xR.t + 1 ∧ ev1 α β (c, b) e = some (xR.t, E') ∧
          (E'.cid = (e, (c, b)) ∨ E'.cid = ((c, b), e)))) := by
      intro e he w hw
      rcases hcls e he with ⟨rfl, xB, xL, E, hxB, hxL, h1, h2, h3, h4, h5⟩ | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR, E, hxB, hxR, h1, h2, h3, h4, h5⟩
      · rw [h1] at hw
        have hw' := Option.some.inj hw; subst hw'
        have ho : oth (a, b) E.cid = e := oth_eq _ e (hfB e he) _ (h5.symm)
        refine ⟨h5, Or.inl ⟨rfl, xB, xL, hxB, hxL, rfl, ?_⟩⟩
        unfold PhiA1; simp only [ho, if_true, h4]
      · rw [h1] at hw; simp at hw
      · rw [h1] at hw
        have hw' := Option.some.inj hw; subst hw'
        have ho : oth (a, b) E.cid = e := oth_eq _ e (hfB e he) _ (h5.symm)
        refine ⟨h5, Or.inr ⟨hne, xB, xR, E.rename (sw3 (a, b) (a, c) (c, b) e0), hxB, hxR, rfl, ?_, h2, ?_⟩⟩
        · unfold PhiA1; simp only [ho, hne, if_false, h4]
        · rcases h5 with h | h
          · left; simp [GEv.rename, h, sw3_left _ _ _ _ _ (hfB e he), sdE, hne]
          · right; simp [GEv.rename, h, sw3_right _ _ _ _ _ (hfB e he), sdE, hne]
    obtain ⟨hcx, hPx⟩ := hPhi e he x hxe
    obtain ⟨hcy, hPy⟩ := hPhi e' he' y hye
    have hxm : x ∈ evOn α β (pre ++ (a, b) :: post) (a, b) := hx
    have hym : y ∈ evOn α β (pre ++ (a, b) :: post) (a, b) := hy
    have hkeyne : ∀ x y : ℚ × GEv CName, x ∈ evOn α β (pre ++ (a, b) :: post) (a, b) →
        y ∈ evOn α β (pre ++ (a, b) :: post) (a, b) → x.1 = y.1 → x = y := fun x y hx hy h =>
      keys_inj _ (cfg.hpd _ (List.mem_append_right _ List.mem_cons_self)) x y hx hy h
    have hLR1 : ∀ (w : ℚ × GEv CName) (e : Edge), e ∈ pre ++ post → ev1 α β (c, b) e = some w →
        w ∈ evOn α β (pre ++ (a, c) :: (c, b) :: post) (c, b) := by
      intro w e he hw
      rw [evOn_new _ _ pre post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)]
      unfold evOn; rw [List.mem_filterMap]; exact ⟨e, he, hw⟩
    rcases hPx with ⟨he0, xB, xL, hxB, hxL, hx1, hΦx⟩ | ⟨hne, xB, xR, Ex, hxB, hxR, hx1, hΦx, hEx, hEcx⟩ <;>
      rcases hPy with ⟨he0', xB', xL', hxB', hxL', hy1, hΦy⟩ | ⟨hne', xB', xR', Ey, hxB', hxR', hy1, hΦy, hEy, hEcy⟩
    · -- both crossers
      subst he0; subst he0'
      rw [hxe] at hye
      have := Option.some.inj hye
      rw [this] at hxy; exact absurd hxy (lt_irrefl _)
    · -- crosser, passive
      rw [hΦx, hΦy]
      obtain ⟨_, _, _, _, _, h1⟩ := xing_params α β e (a, c) xL hxL
      obtain ⟨_, _, _, _, h2, _⟩ := xing_params α β e' (c, b) xR' hxR'
      linarith
    · -- passive, crosser: impossible
      exfalso
      subst he0'
      have hne2 : xB'.t ≠ xB.t := by
        intro h
        have hxy' := hkeyne x y hxm hym (by rw [hx1, hy1, h])
        rw [← hxy'] at hcy
        exact hne (cid_eq_strand _ _ _ (hfB e he) (hfB _ he') _ _ hcx hcy rfl)
      have := crosser_first_B cfg.hO e'.1 e'.2 e.1 e.2 xB' xL' xB xR hxB' hxL' hxB hxR (cfg.hNF e' he' e he (Ne.symm hne)) hne2
      linarith
    · -- both passive
      have hee : e ≠ e' := by
        intro h; subst h
        rw [hxe] at hye
        have := Option.some.inj hye
        rw [this] at hxy; exact absurd hxy (lt_irrefl _)
      rw [hΦx, hΦy]
      have hRne : xR.t ≠ xR'.t := by
        intro h
        have hm1 := hLR1 _ e he hEx
        have hm2 := hLR1 _ e' he' hEy
        have hk := keys_inj _ (cfg.hpd' _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          _ _ hm1 hm2 (by simpa using h)
        have hE : Ex = Ey := by simpa using congrArg Prod.snd hk
        exact hee (cid_eq_strand _ _ _ (hfR e he) (hfR e' he') _ _ (by rw [← hE] at hEcy; exact hEcx.imp id id) hEcy (by rw [hE]))
      have := passive_order cfg.hO e.1 e.2 e'.1 e'.2 xB xR xB' xR' hxB hxR hxB' hxR' (cfg.hNF e he e' he' hee) hRne
        (by rw [← hx1, ← hy1]; exact hxy)
      linarith
  · -- events on `L`
    intro z hz
    rw [evOn_new _ _ pre post (a, c) (c, b) (a, c) (ev1_self _ _ _) (ev1_adj' _ _ _ _ (nonAdj_LR a b c))] at hz
    obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hz
    rcases hcls f hf with ⟨rfl, xB, xL, E, hxB, hxL, h1, h2, h3, h4, h5⟩ | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR, E, hxB, hxR, h1, h2, h3, h4, h5⟩
    · rw [h2] at h
      have := Option.some.inj h
      rw [← this]
      obtain ⟨_, _, _, _, _, h6⟩ := xing_params α β f (a, c) xL hxL
      exact h6
    · rw [h2] at h; simp at h
    · rw [h3] at h; simp at h
  · -- events on `R`
    intro z hz
    rw [evOn_new _ _ pre post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)] at hz
    obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hz
    rcases hcls f hf with ⟨rfl, xB, xL, E, hxB, hxL, h1, h2, h3, h4, h5⟩ | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR, E, hxB, hxR, h1, h2, h3, h4, h5⟩
    · rw [h3] at h; simp at h
    · rw [h3] at h; simp at h
    · rw [h2] at h
      have := Option.some.inj h
      rw [← this]
      obtain ⟨_, _, _, _, h6, _⟩ := xing_params α β f (c, b) xR hxR
      exact h6

/-- the inverse of `sw3` on the names that occur -/
def sw3Inv (L R B : Edge) (n : CName) : CName :=
  ((if n.1 = L ∨ n.1 = R then B else n.1), (if n.2 = L ∨ n.2 = R then B else n.2))

theorem sw3_leftInv (B L R e0 : Edge) (es : List Edge) (hL : L ∉ es) (hR : R ∉ es) (hB : B ∈ es)
    (n : CName) (h1 : n.1 ∈ es) (h2 : n.2 ∈ es) (hne : n.1 ≠ n.2) :
    sw3Inv L R B (sw3 B L R e0 n) = n := by
  obtain ⟨x, y⟩ := n
  simp only at h1 h2 hne
  have hxLR : x ≠ L ∧ x ≠ R := ⟨fun h => hL (h ▸ h1), fun h => hR (h ▸ h1)⟩
  have hyLR : y ≠ L ∧ y ≠ R := ⟨fun h => hL (h ▸ h2), fun h => hR (h ▸ h2)⟩
  have hsd : ∀ z, sdE L R e0 z = L ∨ sdE L R e0 z = R := by
    intro z; unfold sdE; split_ifs <;> simp
  by_cases hxB : x = B
  · subst hxB
    have hyB : y ≠ x := fun h => hne h.symm
    simp only [sw3, sw3Inv, if_true, hyB, if_false]
    rcases hsd y with h | h <;> simp [h, hyLR.1, hyLR.2]
  · by_cases hyB : y = B
    · subst hyB
      simp only [sw3, sw3Inv, hxB, if_false, if_true]
      rcases hsd x with h | h <;> simp [h, hxLR.1, hxLR.2]
    · simp [sw3, sw3Inv, hxB, hyB, hxLR.1, hxLR.2, hyLR.1, hyLR.2]

theorem gevs_cid_ne (a b : ℚ) (es : List Edge) (x : GEv CName) (hx : x ∈ gevs a b es) : x.cid.1 ≠ x.cid.2 := by
  rw [gevs_eq, List.mem_flatMap] at hx
  obtain ⟨e, he, hx⟩ := hx
  unfold gcode at hx
  rw [List.mem_map] at hx
  obtain ⟨⟨k, y⟩, hy, rfl⟩ := hx
  have hy' := (sortPar_perm _).subset hy
  unfold evOn at hy'
  rw [List.mem_filterMap] at hy'
  obtain ⟨e', he', hy''⟩ := hy'
  have h1 : ev1 a b e e' = some (k, y) := by unfold ev1; exact hy''
  obtain ⟨x, hna, -, -, -⟩ := ev1_some_xing a b e e' _ h1
  have hne := nonAdj_ne hna
  rcases ev1_cid a b e e' _ h1 with h | h
  · simp only at h; rw [h]; exact hne
  · simp only at h; rw [h]; exact fun h' => hne h'.symm

theorem names_inj_A1s {e0 : Edge} (cfg : A1sCfg α β a b c tA tB tC pre post e0) (hLB : (a, c) ≠ (a, b)) :
    ∀ x ∈ names (gevs α β (pre ++ (a, b) :: post)), ∀ y ∈ names (gevs α β (pre ++ (a, b) :: post)),
      sw3 (a, b) (a, c) (c, b) e0 x = sw3 (a, b) (a, c) (c, b) e0 y → x = y := by
  have hLes : (a, c) ∉ pre ++ (a, b) :: post := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact cfg.hLn (List.mem_append_left _ h)
    · rcases List.mem_cons.1 h with h | h
      · exact hLB h
      · exact cfg.hLn (List.mem_append_right _ h)
  have mem : ∀ n ∈ names (gevs α β (pre ++ (a, b) :: post)), n.1 ∈ pre ++ (a, b) :: post ∧ n.2 ∈ pre ++ (a, b) :: post ∧ n.1 ≠ n.2 := by
    intro n hn
    rw [names_mem] at hn
    obtain ⟨ev, hev, rfl⟩ := hn
    exact ⟨(gevs_cid_mem _ _ _ ev hev).1, (gevs_cid_mem _ _ _ ev hev).2, gevs_cid_ne _ _ _ ev hev⟩
  intro x hx y hy h
  have h1 := mem x hx
  have h2 := mem y hy
  have hB : (a, b) ∈ pre ++ (a, b) :: post := List.mem_append_right _ List.mem_cons_self
  have := congrArg (sw3Inv (a, c) (c, b) (a, b)) h
  rw [sw3_leftInv _ _ _ _ _ hLes cfg.hRn hB x h1.1 h1.2.1 h1.2.2,
    sw3_leftInv _ _ _ _ _ hLes cfg.hRn hB y h2.1 h2.2.1 h2.2.2] at this
  exact this

/-- **The step A1s.** -/
theorem stepA1s {e0 : Edge} (cfg : A1sCfg α β a b c tA tB tC pre post e0) (hLB : (a, c) ≠ (a, b)) :
    ColEq (gevs α β (pre ++ (a, b) :: post)) (gevs α β (pre ++ (a, c) :: (c, b) :: post)) :=
  step_rename α β pre post (a, b) (a, c) (c, b) (sw3 (a, b) (a, c) (c, b) e0)
    (fun e he => a1s_strand cfg e he) (a1s_arc cfg) (names_inj_A1s cfg hLB)

end a1s
