/-
  Lean42.StepFRR -- the elementary step with a vertex `V` of the knot inside the fan triangle whose two arms both cross
  the new side `R` (a hairpin under `R`; DELTA_TO_R.md, section 3, case FRR).

  Before the step the arms do not meet the path.  After it, the last event of `em` and the first event of `ep` are their
  crossings with `R`, and on `R` these two crossings are adjacent (`pieces_contra`): an R2 move inserts them.  The rest of
  the code is renamed `B -> R` (the passive chords, as in A0, through the A0 configuration without the arms).
-/
import Lean42.StepFBB

namespace Lean42

section frr
variable {α β : ℚ} {a b c tA tB tC : Pt} {post : List Edge} {em ep : Edge}

/-- the hypotheses of the step FRR (the path edge `B` is first in the edge list) -/
structure FRRCfg (α β : ℚ) (a b c tA tB tC : Pt) (post : List Edge) (em ep : Edge) : Prop where
  hO : Odet α β a b c ≠ 0
  hnd : ((a, b) :: post).Nodup
  hRn : (c, b) ∉ (a, b) :: post
  hLn : (a, c) ∉ post
  hpd : ParDistinct α β ((a, b) :: post)
  hpd' : ParDistinct α β ((a, c) :: (c, b) :: post)
  hpa : hgt α β tA tB tC a = 0
  hpb : hgt α β tA tB tC b = 0
  hpc : hgt α β tA tB tC c = 0
  hdr : ∀ x : Pt, 0 ≤ la α β a b c x → 0 ≤ lb α β a b c x → 0 ≤ lc α β a b c x → InDrawn α β tA tB tC x
  hem : em ∈ post
  hep : ep ∈ post
  hmp : em ≠ ep
  hV : em.2 = ep.1
  hVin : ∀ k : Fin 3, 0 < cd α β a b c k em.2
  hmR : nonAdj em (c, b) = true ∧ (xing α β em (c, b)).isSome = true
  hmL : ev1 α β em (a, c) = none
  hmB : ev1 α β em (a, b) = none
  hpR : nonAdj ep (c, b) = true ∧ (xing α β ep (c, b)).isSome = true
  hpL : ev1 α β ep (a, c) = none
  hpB : ev1 α β ep (a, b) = none
  hfrm : Free α β tA tB tC em.1 em.2
  hfrp : Free α β tA tB tC ep.1 ep.2
  hstr : ∀ e ∈ post, e ≠ em → e ≠ ep → ev1 α β e (a, c) = none ∧
    ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e)
  hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2
  hvx : ∀ e ∈ post, e ≠ em → e ≠ ep → ∀ r : ℚ, 0 < r → r < 1 → prj α β (lerp3 e.1 e.2 r) ≠ prj α β em.2

theorem frr_events (cfg : FRRCfg α β a b c tA tB tC post em ep) :
    ∃ (ym yp : Xing),
      xing α β em (c, b) = some ym ∧ xing α β ep (c, b) = some yp ∧
      ev1 α β em (c, b) = some (ym.s, ⟨if ym.eOver then (em, (c, b)) else ((c, b), em), ym.eOver, ym.pos⟩) ∧
      ev1 α β ep (c, b) = some (yp.s, ⟨if yp.eOver then (ep, (c, b)) else ((c, b), ep), yp.eOver, yp.pos⟩) ∧
      ev1 α β (c, b) em = some (ym.t, ⟨if ym.eOver then (em, (c, b)) else ((c, b), em), !ym.eOver, ym.pos⟩) ∧
      ev1 α β (c, b) ep = some (yp.t, ⟨if yp.eOver then (ep, (c, b)) else ((c, b), ep), !yp.eOver, yp.pos⟩) ∧
      ym.eOver = yp.eOver ∧ ym.pos ≠ yp.pos := by
  obtain ⟨hn1, hB1⟩ := cfg.hmR
  obtain ⟨hn2, hB2⟩ := cfg.hpR
  obtain ⟨ym, hym⟩ := Option.isSome_iff_exists.1 hB1
  obtain ⟨yp, hyp⟩ := Option.isSome_iff_exists.1 hB2
  have hepq : ep = (em.2, ep.2) := by rw [cfg.hV]
  have hyp' : xing α β (em.2, ep.2) (sideE a b c 0) = some yp := by rw [← hepq]; exact hyp
  have hfrp' : Free α β tA tB tC em.2 ep.2 := by rw [cfg.hV]; exact cfg.hfrp
  obtain ⟨ho, -, hp⟩ := arm_pair (tA := tA) (tB := tB) (tC := tC) cfg.hO 0 0 em.1 em.2 ep.2 ym yp hym hyp'
    cfg.hpa cfg.hpb cfg.hpc cfg.hdr cfg.hfrm hfrp' cfg.hVin
  obtain ⟨hA1, -⟩ := arc_event (tA := tA) (tB := tB) (tC := tC) cfg.hO 0 em cfg.hpa cfg.hpb cfg.hpc cfg.hdr hn1 ym hym cfg.hfrm.toOpen
  obtain ⟨hA2, -⟩ := arc_event (tA := tA) (tB := tB) (tC := tC) cfg.hO 0 ep cfg.hpa cfg.hpb cfg.hpc cfg.hdr hn2 yp hyp cfg.hfrp.toOpen
  exact ⟨ym, yp, hym, hyp, ev1_of_xing α β em (c, b) hn1 ym hym, ev1_of_xing α β ep (c, b) hn2 yp hyp, hA1, hA2, ho,
    hp (by simp [kap])⟩

theorem frr_aux {post1 post2 : List Edge} (cfg : FRRCfg α β a b c tA tB tC post em ep)
    (hpost : post = post1 ++ em :: ep :: post2) : A0Cfg α β a b c tA tB tC [] (post1 ++ post2) := by
  subst hpost
  obtain ⟨hnd, hmn, hpn⟩ := nodup_drop_pair cfg.hnd
  have hsub : ∀ e ∈ post1 ++ post2, e ∈ post1 ++ em :: ep :: post2 := by
    intro e he
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  refine ⟨cfg.hO, hnd, ?_, parDistinct_sublist α β (sublist_drop_pair _ _ _ _ _) cfg.hpd,
    parDistinct_sublist α β (sublist_drop_pair2 _ _ _ _ _ _) cfg.hpd', cfg.hpa, cfg.hpb, cfg.hpc, cfg.hdr, ?_, ?_⟩
  · intro h
    exact cfg.hRn ((sublist_drop_pair _ _ _ _ _).subset h)
  · intro e he
    exact cfg.hstr e (hsub e he) (fun h => hmn (h ▸ he)) (fun h => hpn (h ▸ he))
  · intro e he f hf hef
    exact cfg.hNF e (hsub e he) f (hsub f hf) hef

/-- **The old side and the new path in the step FRR.** -/
theorem frr_arc {post1 post2 : List Edge} (cfg : FRRCfg α β a b c tA tB tC post em ep)
    (hpost : post = post1 ++ em :: ep :: post2) (ym yp : Xing) (bm bp : GEv CName)
    (hym : xing α β em (c, b) = some ym) (hyp : xing α β ep (c, b) = some yp)
    (hA1 : ev1 α β (c, b) em = some (ym.t, bm)) (hA2 : ev1 α β (c, b) ep = some (yp.t, bp)) :
    ∃ A C : List (ℚ × GEv CName), ∃ N : List (GEv CName), (N = [bm, bp] ∨ N = [bp, bm]) ∧
      gcode α β ((a, c) :: (c, b) :: post) (c, b) = A.map Prod.snd ++ N ++ C.map Prod.snd ∧
      gcode α β ((a, c) :: (c, b) :: post) (a, c) ++ (A.map Prod.snd ++ C.map Prod.snd) =
        (gcode α β ((a, b) :: post) (a, b)).map (GEv.rename (swapN (a, b) (c, b))) ∧
      (∀ x ∈ A ++ C, x ∈ evOn α β (post1 ++ post2) (c, b)) := by
  have aux := frr_aux cfg hpost
  subst hpost
  set P' := post1 ++ post2 with hP'
  set F := evOn α β P' (c, b) with hF
  obtain ⟨hndP, hmn, hpn⟩ := nodup_drop_pair cfg.hnd
  have hBn : (a, b) ∉ post1 ++ em :: ep :: post2 := (List.nodup_cons.1 cfg.hnd).1
  have hRpost : (c, b) ∉ post1 ++ em :: ep :: post2 := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  have hemR : em ≠ (c, b) := fun h => hRpost (h ▸ cfg.hem)
  have hepR : ep ≠ (c, b) := fun h => hRpost (h ▸ cfg.hep)
  have h0 := a0_arc aux
  have gL : gcode α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (a, c) =
      gcode α β ([] ++ (a, c) :: (c, b) :: P') (a, c) := by
    unfold gcode; simp only [List.nil_append]
    rw [evOn_cons, evOn_cons, evOn_cons, evOn_cons,
      evOn_drop_pair _ _ _ _ _ _ _ (ev1_none_symm _ _ _ _ cfg.hmL) (ev1_none_symm _ _ _ _ cfg.hpL)]
  have gB : gcode α β ((a, b) :: (post1 ++ em :: ep :: post2)) (a, b) =
      gcode α β ([] ++ (a, b) :: P') (a, b) := by
    unfold gcode; simp only [List.nil_append]
    rw [evOn_cons, evOn_cons,
      evOn_drop_pair _ _ _ _ _ _ _ (ev1_none_symm _ _ _ _ cfg.hmB) (ev1_none_symm _ _ _ _ cfg.hpB)]
  have gR' : gcode α β ([] ++ (a, c) :: (c, b) :: P') (c, b) = (sortPar F).map Prod.snd := by
    unfold gcode; simp only [List.nil_append]
    rw [evOn_cons, evOn_cons, ev1_self, ev1_adj' _ _ _ _ (nonAdj_RL a b c)]; rfl
  have eR : evOn α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (c, b) =
      evOn α β post1 (c, b) ++ (ym.t, bm) :: (yp.t, bp) :: evOn α β post2 (c, b) := by
    rw [evOn_cons, evOn_cons, ev1_self, ev1_adj' _ _ _ _ (nonAdj_RL a b c), evOn_append, evOn_cons, evOn_cons, hA1, hA2]
    simp
  have hndR := cfg.hpd' (c, b) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp1 : (evOn α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (c, b)).Perm
      (F ++ [(ym.t, bm), (yp.t, bp)]) := by
    rw [eR, hF, hP', evOn_append]
    have : evOn α β post1 (c, b) ++ (ym.t, bm) :: (yp.t, bp) :: evOn α β post2 (c, b) =
        evOn α β post1 (c, b) ++ [(ym.t, bm), (yp.t, bp)] ++ evOn α β post2 (c, b) := by simp
    rw [this]
    exact perm_mid _ _ _
  have hnd2 := ((hp1.map Prod.fst).nodup_iff).1 hndR
  have hFnd : (F.map Prod.fst).Nodup := by rw [List.map_append] at hnd2; exact (List.nodup_append.1 hnd2).1
  have hkey : ym.t ≠ yp.t := by
    rw [List.map_append, List.nodup_append] at hnd2
    have := hnd2.2.1
    simp at this
    exact this
  have hsep0 : ∀ z ∈ F, (z.1 < ym.t ∧ z.1 < yp.t) ∨ (ym.t < z.1 ∧ yp.t < z.1) := by
    intro z hz
    obtain ⟨γ, hγ, hzγ⟩ := evOn_mem _ _ _ _ _ hz
    have hγm : γ ≠ em := fun h => hmn (h ▸ hγ)
    have hγp : γ ≠ ep := fun h => hpn (h ▸ hγ)
    have hγpost : γ ∈ post1 ++ em :: ep :: post2 := by
      rcases List.mem_append.1 hγ with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    rcases (cfg.hstr γ hγpost hγm hγp).2 with ⟨-, n2⟩ | hpass
    · rw [ev1_none_symm _ _ _ _ n2] at hzγ; simp at hzγ
    obtain ⟨xB, xR, E', hxB, hxR, -, hR, -⟩ := passive_arc cfg.hO γ cfg.hpa cfg.hpb cfg.hpc cfg.hdr hpass
    rw [hR] at hzγ
    have hz' := (Option.some.inj hzγ).symm
    rw [hz']
    have hcγ := ev1_cid α β (c, b) γ _ hR
    have hγR : γ ≠ (c, b) := fun h => hRpost (h ▸ hγpost)
    have hmemz : (xR.t, E'.rename (swapN (a, b) (c, b))) ∈
        evOn α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (c, b) := by
      rw [eR]; rw [← hz']
      have hz2 : z ∈ evOn α β post1 (c, b) ++ evOn α β post2 (c, b) := by rw [← evOn_append]; exact hz
      rcases List.mem_append.1 hz2 with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have hmemm : (ym.t, bm) ∈ evOn α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (c, b) := by rw [eR]; simp
    have hmemp : (yp.t, bp) ∈ evOn α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (c, b) := by rw [eR]; simp
    have hc1 := ev1_cid α β (c, b) em _ hA1
    have hc2 := ev1_cid α β (c, b) ep _ hA2
    have hne1 : xR.t ≠ ym.t := by
      intro h
      have := congrArg (fun w : ℚ × GEv CName => w.2.cid) (keys_inj _ hndR _ _ hmemz hmemm h)
      simp only at this
      exact name_ne_strand γ em (c, b) hγm _ _ hcγ.symm hc1.symm hγR hemR this
    have hne2 : xR.t ≠ yp.t := by
      intro h
      have := congrArg (fun w : ℚ × GEv CName => w.2.cid) (keys_inj _ hndR _ _ hmemz hmemp h)
      simp only at this
      exact name_ne_strand γ ep (c, b) hγp _ _ hcγ.symm hc2.symm hγR hepR this
    have hnb : ¬ ((xR.t - ym.t) * (xR.t - yp.t) < 0) := by
      intro hlt
      have hepq : lerp3 ep.1 ep.2 0 = em.2 := by rw [lerp3_zero, cfg.hV]
      refine pieces_contra cfg.hO γ.1 γ.2 xB xR hxB hxR 0 em.1 em.2 ym hym 1 ⟨zero_le_one, le_rfl⟩ 0 ep.1 ep.2 yp hyp 0
        ⟨le_rfl, zero_le_one⟩ em.2 (congrArg (prj α β) (lerp3_one _ _)) (congrArg (prj α β) hepq) cfg.hVin
        (cfg.hNF γ hγpost em cfg.hem hγm) (cfg.hNF γ hγpost ep cfg.hep hγp) (cfg.hvx γ hγpost hγm hγp) ?_
      rw [lineF_R cfg.hO _ _ _ _ ym hym, lineF_R cfg.hO _ _ _ _ yp hyp]
      obtain ⟨-, -, -, -, rB⟩ := xing_B_data cfg.hO γ.1 γ.2 xB hxB
      have h1 : 0 < (1 - xB.t) ^ 2 := pow_pos (by linarith [rB.2.2.2]) 2
      have : (xR.t - ym.t) * (1 - xB.t) * ((xR.t - yp.t) * (1 - xB.t)) =
          (1 - xB.t) ^ 2 * ((xR.t - ym.t) * (xR.t - yp.t)) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg h1 hlt
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hnb
    · exact absurd (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hnb
    · exact Or.inr ⟨h1, h2⟩
  set N0 := sortPar [(ym.t, bm), (yp.t, bp)] with hN0
  have hN0 : N0 = [(ym.t, bm), (yp.t, bp)] ∨ N0 = [(yp.t, bp), (ym.t, bm)] := by
    rcases lt_or_gt_of_ne hkey with h | h
    · left; exact sortPar_two_lt _ _ h
    · right; exact sortPar_two_swap _ _ h
  have hN0ss : SS N0 := sortPar_ss _ (by simp [hkey])
  have hsep : ∀ z ∈ F, ((∀ n ∈ N0, z.1 < n.1) ∧ (∀ n ∈ ([] : List (ℚ × GEv CName)), z.1 < n.1)) ∨
      ((∀ n ∈ N0, n.1 < z.1) ∧ (∀ n ∈ ([] : List (ℚ × GEv CName)), n.1 < z.1)) := by
    intro z hz
    have hmemN : ∀ n ∈ N0, n.1 = ym.t ∨ n.1 = yp.t := by
      intro n hn
      rcases hN0 with h | h <;> rw [h] at hn <;> simp at hn <;> rcases hn with rfl | rfl <;> simp
    rcases hsep0 z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨fun n hn => ?_, by simp⟩
      rcases hmemN n hn with h | h <;> rw [h] <;> assumption
    · right; refine ⟨fun n hn => ?_, by simp⟩
      rcases hmemN n hn with h | h <;> rw [h] <;> assumption
  obtain ⟨A, C, hAC, g1, g2⟩ := gap F N0 [] hFnd hN0ss (by simp [SS]) hsep
  have hsF : sortPar F = A ++ C := by have := g2; simp at this; exact this
  refine ⟨A, C, N0.map Prod.snd, ?_, ?_, ?_, hAC⟩
  · rcases hN0 with h | h <;> rw [h] <;> simp
  · have hp2 : (evOn α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (c, b)).Perm (F ++ N0) :=
      hp1.trans (List.Perm.append_left _ (sortPar_perm _).symm)
    unfold gcode
    rw [sortPar_eq_of_perm hp2 hndR, g1]
    simp
  · rw [gL, gB, ← h0, gR', hsF]; simp

/-- **The step FRR.** -/
theorem stepFRR {post1 post2 : List Edge} (cfg : FRRCfg α β a b c tA tB tC post em ep)
    (hpost : post = post1 ++ em :: ep :: post2) :
    ColEq (gevs α β ((a, b) :: post)) (gevs α β ((a, c) :: (c, b) :: post)) := by
  obtain ⟨ym, yp, hym, hyp, hEm, hEp, hA1, hA2, hov, hpos⟩ := frr_events cfg
  set Xm : GEv CName := ⟨if ym.eOver then (em, (c, b)) else ((c, b), em), ym.eOver, ym.pos⟩ with hXm
  set Xp : GEv CName := ⟨if yp.eOver then (ep, (c, b)) else ((c, b), ep), yp.eOver, yp.pos⟩ with hXp
  set bm : GEv CName := ⟨if ym.eOver then (em, (c, b)) else ((c, b), em), !ym.eOver, ym.pos⟩ with hbm
  set bp : GEv CName := ⟨if yp.eOver then (ep, (c, b)) else ((c, b), ep), !yp.eOver, yp.pos⟩ with hbp
  obtain ⟨A, C, N, hN, gR, garc, hAC⟩ := frr_arc cfg hpost ym yp bm bp hym hyp hA1 hA2
  subst hpost
  set post := post1 ++ em :: ep :: post2 with hpostdef
  set X := (a, b) :: post with hX
  set X' := (a, c) :: (c, b) :: post with hX'
  set ρ := GEv.rename (swapN (a, b) (c, b)) with hρ
  obtain ⟨hndP, hmn, hpn⟩ := nodup_drop_pair cfg.hnd
  have hBn : (a, b) ∉ post := (List.nodup_cons.1 cfg.hnd).1
  have hfB : ∀ f ∈ post, f ≠ (a, b) := fun f hf h => hBn (h ▸ hf)
  have hRpost : (c, b) ∉ post := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  have hfR : ∀ f ∈ post, f ≠ (c, b) := fun f hf h => hRpost (h ▸ hf)
  have hemR := hfR em cfg.hem
  have hepR := hfR ep cfg.hep
  have hLR : (a, c) ≠ (c, b) := fun h => odet_ne_cb cfg.hO (Prod.mk.inj h).2
  have hNFof : ∀ e ∈ post, ∀ f ∈ [] ++ post, f ≠ e → NoShared α β a b c e.1 e.2 f.1 f.2 :=
    fun e he f hf hfe => cfg.hNF e he f hf (Ne.symm hfe)
  -- the arms
  set Am := (sortPar (evOn α β [] em ++ evOn α β post em)).map Prod.snd with hAm
  set Cp := (sortPar (evOn α β [] ep ++ evOn α β post ep)).map Prod.snd with hCp
  have go1 : gcode α β X em = Am :=
    arm_code_plain (α := α) (β := β) [] post X em (by rw [hX, evOn_cons, cfg.hmB]; rfl)
  have gn1 : gcode α β X' em = Am ++ [Xm] :=
    arm_code_last cfg.hO 0 [] post X' em ym Xm hym cfg.hVin (by rw [hX', evOn_cons, evOn_cons, cfg.hmL, hEm]; rfl)
      (cfg.hpd' em (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ cfg.hem))) (hNFof em cfg.hem)
  have go2 : gcode α β X ep = Cp :=
    arm_code_plain (α := α) (β := β) [] post X ep (by rw [hX, evOn_cons, cfg.hpB]; rfl)
  have gn2 : gcode α β X' ep = Xp :: Cp :=
    arm_code_first cfg.hO 0 [] post X' ep yp Xp hyp (by rw [← cfg.hV]; exact cfg.hVin)
      (by rw [hX', evOn_cons, evOn_cons, cfg.hpL, hEp]; rfl)
      (cfg.hpd' ep (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ cfg.hep))) (hNFof ep cfg.hep)
  have armcid : ∀ g ∈ post, ∀ x ∈ (sortPar (evOn α β [] g ++ evOn α β post g)).map Prod.snd,
      ∃ f ∈ post, x.cid = (g, f) ∨ x.cid = (f, g) := by
    intro g _ x hx
    rw [List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    have hw' := (sortPar_perm _).subset hw
    rw [← evOn_append] at hw'
    exact evOn_cid _ _ _ _ _ hw'
  have hfixArm : ∀ g ∈ post, ((sortPar (evOn α β [] g ++ evOn α β post g)).map Prod.snd).map ρ =
      (sortPar (evOn α β [] g ++ evOn α β post g)).map Prod.snd := by
    intro g hg
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    obtain ⟨f, hf, hc⟩ := armcid g hg x hx
    exact rename_fix _ _ g f x hc (hfB g hg) (hfB f hf)
  -- the strands
  have hP' : ∀ e ∈ post1 ++ post2, e ∈ post := fun e he => by
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hstrand : ∀ e ∈ post1 ++ post2, gcode α β X' e = (gcode α β X e).map ρ := by
    intro e he
    have hem : e ≠ em := fun h => hmn (h ▸ he)
    have hep : e ≠ ep := fun h => hpn (h ▸ he)
    obtain ⟨hL, hcase⟩ := cfg.hstr e (hP' e he) hem hep
    exact a0_strand cfg.hO [] post cfg.hnd cfg.hRn cfg.hpd cfg.hpd' cfg.hpa cfg.hpb cfg.hpc cfg.hdr e (hP' e he)
      hL hcase (cfg.hNF e (hP' e he))
  have hflat : ∀ l : List Edge, (∀ e ∈ l, e ∈ post1 ++ post2) →
      l.flatMap (gcode α β X') = (l.flatMap (gcode α β X)).map ρ := by
    intro l hl
    rw [List.map_flatMap]
    exact List.flatMap_congr (fun e he => hstrand e (hl e he))
  set P1 := post1.flatMap (gcode α β X') with hP1
  set P2 := post2.flatMap (gcode α β X') with hP2
  have hP1' : P1 = (post1.flatMap (gcode α β X)).map ρ := hflat post1 (fun e he => List.mem_append_left _ he)
  have hP2' : P2 = (post2.flatMap (gcode α β X)).map ρ := hflat post2 (fun e he => List.mem_append_right _ he)
  have hfm : ∀ f : Edge → List (GEv CName), post.flatMap f = post1.flatMap f ++ (f em ++ (f ep ++ post2.flatMap f)) := by
    intro f; rw [hpostdef, List.flatMap_append, List.flatMap_cons, List.flatMap_cons]
  set gL := gcode α β X' (a, c) with hgL
  set U := gL ++ A.map Prod.snd with hU
  set V := C.map Prod.snd ++ P1 ++ Am with hV'
  set W := Cp ++ P2 with hW
  have hNew : ∀ n1 n2 : GEv CName, N = [n1, n2] →
      gevs α β X' = U ++ n1 :: n2 :: (V ++ Xm :: Xp :: W) := by
    intro n1 n2 hn
    rw [hX', gevs_eq, List.flatMap_cons, List.flatMap_cons, ← hX', hfm, gR, hn, gn1, gn2]
    simp [hU, hV', hW, List.append_assoc]
    rfl
  set rest := U ++ (V ++ W) with hrestdef
  have hOld : (gevs α β X).map ρ = rest := by
    rw [hX, gevs_eq, List.flatMap_cons, ← hX, hfm, go1, go2]
    simp only [List.map_append]
    rw [← hP1', ← hP2', hfixArm em cfg.hem, hfixArm ep cfg.hep]
    have hg := garc
    rw [hrestdef, hU, hV', hW, ← hg]
    simp only [hAm, hCp, List.append_assoc]
  -- names
  have hcm : bm.cid = (em, (c, b)) ∨ bm.cid = ((c, b), em) := by simp only [hbm]; cases ym.eOver <;> simp
  have hcp : bp.cid = (ep, (c, b)) ∨ bp.cid = ((c, b), ep) := by simp only [hbp]; cases yp.eOver <;> simp
  have hLm : (a, c) ≠ em := fun h => cfg.hLn (h ▸ cfg.hem)
  have hLp : (a, c) ≠ ep := fun h => cfg.hLn (h ▸ cfg.hep)
  have hrest0 : ∀ x ∈ U ++ (V ++ W), x.cid ≠ bm.cid ∧ x.cid ≠ bp.cid := by
    intro x hx
    simp only [hU, hV', hW, List.mem_append] at hx
    rcases hx with (hx | hx) | ((hx | hx) | hx) | (hx | hx)
    · obtain ⟨f, -, hc⟩ := gcode_cid _ _ _ _ _ hx
      exact ⟨cid_ne_arm_of (a, c) f em (c, b) hLm hLR _ _ hc hcm, cid_ne_arm_of (a, c) f ep (c, b) hLp hLR _ _ hc hcp⟩
    · rw [List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨f, hf, hc⟩ := evOn_cid _ _ _ _ _ (hAC w (List.mem_append_left _ hw))
      have hfR' : f ≠ (c, b) := hfR f (hP' f hf)
      exact ⟨cid_ne_arm_of f (c, b) em (c, b) (fun h => hmn (h ▸ hf)) hfR' _ _ hc.symm hcm,
        cid_ne_arm_of f (c, b) ep (c, b) (fun h => hpn (h ▸ hf)) hfR' _ _ hc.symm hcp⟩
    · rw [List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨f, hf, hc⟩ := evOn_cid _ _ _ _ _ (hAC w (List.mem_append_right _ hw))
      have hfR' : f ≠ (c, b) := hfR f (hP' f hf)
      exact ⟨cid_ne_arm_of f (c, b) em (c, b) (fun h => hmn (h ▸ hf)) hfR' _ _ hc.symm hcm,
        cid_ne_arm_of f (c, b) ep (c, b) (fun h => hpn (h ▸ hf)) hfR' _ _ hc.symm hcp⟩
    · rw [hP1, List.mem_flatMap] at hx
      obtain ⟨e, he, hxe⟩ := hx
      obtain ⟨f, -, hc⟩ := gcode_cid _ _ _ _ _ hxe
      have he' : e ∈ post1 ++ post2 := List.mem_append_left _ he
      exact ⟨cid_ne_arm_of e f em (c, b) (fun h => hmn (h ▸ he')) (hfR e (hP' e he')) _ _ hc hcm,
        cid_ne_arm_of e f ep (c, b) (fun h => hpn (h ▸ he')) (hfR e (hP' e he')) _ _ hc hcp⟩
    · obtain ⟨f, hf, hc⟩ := armcid em cfg.hem x hx
      exact ⟨name_ne_both em f em (c, b) hemR (hfR f hf) _ _ hc hcm,
        name_ne_both em f ep (c, b) hemR (hfR f hf) _ _ hc hcp⟩
    · obtain ⟨f, hf, hc⟩ := armcid ep cfg.hep x hx
      exact ⟨name_ne_both ep f em (c, b) hepR (hfR f hf) _ _ hc hcm,
        name_ne_both ep f ep (c, b) hepR (hfR f hf) _ _ hc hcp⟩
    · rw [hP2, List.mem_flatMap] at hx
      obtain ⟨e, he, hxe⟩ := hx
      obtain ⟨f, -, hc⟩ := gcode_cid _ _ _ _ _ hxe
      have he' : e ∈ post1 ++ post2 := List.mem_append_right _ he
      exact ⟨cid_ne_arm_of e f em (c, b) (fun h => hmn (h ▸ he')) (hfR e (hP' e he')) _ _ hc hcm,
        cid_ne_arm_of e f ep (c, b) (fun h => hpn (h ▸ he')) (hfR e (hP' e he')) _ _ hc hcp⟩
  have hcmp : bm.cid ≠ bp.cid := by
    simp only [hbm, hbp, hov]
    cases yp.eOver <;> simp [cfg.hmp]
  have hR2 : ColEq (gevs α β X') rest := by
    have hover : ∀ n1 n2 : GEv CName, ((n1 = bm ∧ n2 = bp) ∨ (n1 = bp ∧ n2 = bm)) →
        (n1.over = true ∧ n2.over = true ∧ Xm.over = false ∧ Xp.over = false) ∨
        (n1.over = false ∧ n2.over = false ∧ Xm.over = true ∧ Xp.over = true) := by
      intro n1 n2 h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hbm, hbp, hXm, hXp, ← hov] <;> cases ym.eOver <;> simp
    rcases hN with hN | hN
    · rw [hNew bm bp hN]
      refine colEq_R2_two U V W bm bp Xm Xp (hover bm bp (Or.inl ⟨rfl, rfl⟩)) hcmp (Or.inl ⟨rfl, rfl⟩)
        (by simp only [hbm, hbp]; exact hpos) (by simp only [hXm, hXp]; exact hpos) ?_
      intro x hx; exact hrest0 x hx
    · rw [hNew bp bm hN]
      refine colEq_R2_two U V W bp bm Xm Xp (hover bp bm (Or.inr ⟨rfl, rfl⟩)) (Ne.symm hcmp) (Or.inr ⟨rfl, rfl⟩)
        (by simp only [hbm, hbp]; exact Ne.symm hpos) (by simp only [hXm, hXp]; exact hpos) ?_
      intro x hx; exact ⟨(hrest0 x hx).2, (hrest0 x hx).1⟩
  have hren : ColEq (gevs α β X) ((gevs α β X).map ρ) :=
    colEq_renameOn _ _ (names_inj_swap α β (a, b) (c, b) X cfg.hRn)
  rw [hOld] at hren
  exact hren.trans hR2.symm

end frr

end Lean42
