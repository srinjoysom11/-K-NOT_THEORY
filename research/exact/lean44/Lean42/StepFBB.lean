/-
  Lean42.StepFBB -- the elementary step with a vertex `V` of the knot inside the fan triangle whose two arms both cross
  the old side `B` (a hairpin over `B`; DELTA_TO_R.md, section 3, case FBB).

  The arms `em = (u, V)` and `ep = (V, w)` are consecutive edges.  Before the step, the last event of `em` and the first
  event of `ep` are their crossings with `B`; on `B` these two crossings are adjacent (no passive foot lies between them,
  `pieces_contra`).  After the step the arms do not meet the path.  The two crossings have the same over/under bit and
  opposite signs: an R2 move removes them.  The rest of the code is renamed `B -> R` (the passive chords, as in A0).
-/
import Lean42.Hairpin
import Lean42.ArmCode
import Lean42.StepA1r

namespace Lean42

theorem parDistinct_sublist (a b : ℚ) {l l' : List Edge} (hs : l'.Sublist l) (h : ParDistinct a b l) :
    ParDistinct a b l' := by
  intro e he
  have h1 := h e (hs.subset he)
  have hsub : (evOn a b l' e).Sublist (evOn a b l e) := by
    unfold evOn; exact hs.filterMap _
  exact (hsub.map Prod.fst).nodup h1

theorem evOn_drop_pair (a b : ℚ) (post1 post2 : List Edge) (em ep e : Edge) (h1 : ev1 a b e em = none)
    (h2 : ev1 a b e ep = none) : evOn a b (post1 ++ em :: ep :: post2) e = evOn a b (post1 ++ post2) e := by
  rw [evOn_append, evOn_cons, evOn_cons, h1, h2, evOn_append]; simp

theorem sublist_drop_pair {γ : Type} (x : γ) (l1 l2 : List γ) (em ep : γ) :
    (x :: (l1 ++ l2)).Sublist (x :: (l1 ++ em :: ep :: l2)) :=
  List.Sublist.cons₂ _ (List.Sublist.append_left (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))) _)

theorem sublist_drop_pair2 {γ : Type} (x y : γ) (l1 l2 : List γ) (em ep : γ) :
    (x :: y :: (l1 ++ l2)).Sublist (x :: y :: (l1 ++ em :: ep :: l2)) :=
  List.Sublist.cons₂ _ (sublist_drop_pair y l1 l2 em ep)

theorem name_ne_both (e f g B : Edge) (he : e ≠ B) (hf : f ≠ B) (c d : CName) (hc : c = (e, f) ∨ c = (f, e))
    (hd : d = (g, B) ∨ d = (B, g)) : c ≠ d := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp [he, hf]

theorem name_ne_strand (e g B : Edge) (heg : e ≠ g) (c d : CName) (hc : c = (e, B) ∨ c = (B, e))
    (hd : d = (g, B) ∨ d = (B, g)) (heB : e ≠ B) (hgB : g ≠ B) : c ≠ d := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp [heg, heB, hgB, Ne.symm heB, Ne.symm hgB]

section fbb
variable {α β : ℚ} {a b c tA tB tC : Pt} {post : List Edge} {em ep : Edge}

/-- the hypotheses of the step FBB (the path edge `B` is first in the edge list) -/
structure FBBCfg (α β : ℚ) (a b c tA tB tC : Pt) (post : List Edge) (em ep : Edge) : Prop where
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
  hmB : nonAdj em (a, b) = true ∧ (xing α β em (a, b)).isSome = true
  hmL : ev1 α β em (a, c) = none
  hmR : ev1 α β em (c, b) = none
  hpB : nonAdj ep (a, b) = true ∧ (xing α β ep (a, b)).isSome = true
  hpL : ev1 α β ep (a, c) = none
  hpR : ev1 α β ep (c, b) = none
  hfrm : Free α β tA tB tC em.1 em.2
  hfrp : Free α β tA tB tC ep.1 ep.2
  hstr : ∀ e ∈ post, e ≠ em → e ≠ ep → ev1 α β e (a, c) = none ∧
    ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e)
  hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2
  hvx : ∀ e ∈ post, e ≠ em → e ≠ ep → ∀ r : ℚ, 0 < r → r < 1 → prj α β (lerp3 e.1 e.2 r) ≠ prj α β em.2

/-- the crossings of the two arms with `B`, seen from the arms and from `B` -/
theorem fbb_events (cfg : FBBCfg α β a b c tA tB tC post em ep) :
    ∃ (ym yp : Xing),
      xing α β em (a, b) = some ym ∧ xing α β ep (a, b) = some yp ∧
      ev1 α β em (a, b) = some (ym.s, ⟨if ym.eOver then (em, (a, b)) else ((a, b), em), ym.eOver, ym.pos⟩) ∧
      ev1 α β ep (a, b) = some (yp.s, ⟨if yp.eOver then (ep, (a, b)) else ((a, b), ep), yp.eOver, yp.pos⟩) ∧
      ev1 α β (a, b) em = some (ym.t, ⟨if ym.eOver then (em, (a, b)) else ((a, b), em), !ym.eOver, ym.pos⟩) ∧
      ev1 α β (a, b) ep = some (yp.t, ⟨if yp.eOver then (ep, (a, b)) else ((a, b), ep), !yp.eOver, yp.pos⟩) ∧
      ym.eOver = yp.eOver ∧ ym.pos ≠ yp.pos := by
  obtain ⟨hn1, hB1⟩ := cfg.hmB
  obtain ⟨hn2, hB2⟩ := cfg.hpB
  obtain ⟨ym, hym⟩ := Option.isSome_iff_exists.1 hB1
  obtain ⟨yp, hyp⟩ := Option.isSome_iff_exists.1 hB2
  have hepq : ep = (em.2, ep.2) := by rw [cfg.hV]
  have hyp' : xing α β (em.2, ep.2) (sideE a b c 2) = some yp := by rw [← hepq]; exact hyp
  have hfrp' : Free α β tA tB tC em.2 ep.2 := by rw [cfg.hV]; exact cfg.hfrp
  obtain ⟨ho, -, hp⟩ := arm_pair (tA := tA) (tB := tB) (tC := tC) cfg.hO 2 2 em.1 em.2 ep.2 ym yp hym hyp'
    cfg.hpa cfg.hpb cfg.hpc cfg.hdr cfg.hfrm hfrp' cfg.hVin
  obtain ⟨hA1, -⟩ := arc_event (tA := tA) (tB := tB) (tC := tC) cfg.hO 2 em cfg.hpa cfg.hpb cfg.hpc cfg.hdr hn1 ym hym cfg.hfrm.toOpen
  obtain ⟨hA2, -⟩ := arc_event (tA := tA) (tB := tB) (tC := tC) cfg.hO 2 ep cfg.hpa cfg.hpb cfg.hpc cfg.hdr hn2 yp hyp cfg.hfrp.toOpen
  exact ⟨ym, yp, hym, hyp, ev1_of_xing α β em (a, b) hn1 ym hym, ev1_of_xing α β ep (a, b) hn2 yp hyp, hA1, hA2, ho,
    hp (by simp [kap])⟩

theorem nodup_drop_pair {γ : Type} {x : γ} {post1 post2 : List γ} {em ep : γ}
    (h : (x :: (post1 ++ em :: ep :: post2)).Nodup) :
    (x :: (post1 ++ post2)).Nodup ∧ em ∉ post1 ++ post2 ∧ ep ∉ post1 ++ post2 := by
  have h1 := (List.nodup_cons.1 h).2
  have h2 := List.nodup_middle.1 h1
  have h3 := (List.nodup_cons.1 (List.nodup_middle.1 (List.nodup_cons.1 h2).2))
  refine ⟨(sublist_drop_pair x post1 post2 em ep).nodup h, ?_, h3.1⟩
  intro hm
  exact (List.nodup_cons.1 h2).1 (by
    rcases List.mem_append.1 hm with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h'))

/-- the configuration without the arms is an A0 configuration -/
theorem fbb_aux {post1 post2 : List Edge} (cfg : FBBCfg α β a b c tA tB tC post em ep)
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

/-- **The old side and the new path in the step FBB.** -/
theorem fbb_arc {post1 post2 : List Edge} (cfg : FBBCfg α β a b c tA tB tC post em ep)
    (hpost : post = post1 ++ em :: ep :: post2) (ym yp : Xing) (bm bp : GEv CName)
    (hym : xing α β em (a, b) = some ym) (hyp : xing α β ep (a, b) = some yp)
    (hA1 : ev1 α β (a, b) em = some (ym.t, bm)) (hA2 : ev1 α β (a, b) ep = some (yp.t, bp)) :
    ∃ A C : List (ℚ × GEv CName), ∃ N : List (GEv CName), (N = [bm, bp] ∨ N = [bp, bm]) ∧
      gcode α β ((a, b) :: post) (a, b) = A.map Prod.snd ++ N ++ C.map Prod.snd ∧
      gcode α β ((a, c) :: (c, b) :: post) (a, c) ++ gcode α β ((a, c) :: (c, b) :: post) (c, b) =
        (A.map Prod.snd ++ C.map Prod.snd).map (GEv.rename (swapN (a, b) (c, b))) ∧
      (∀ x ∈ A ++ C, x ∈ evOn α β (post1 ++ post2) (a, b)) := by
  have aux := fbb_aux cfg hpost
  subst hpost
  set P' := post1 ++ post2 with hP'
  set F := evOn α β P' (a, b) with hF
  obtain ⟨hndP, hmn, hpn⟩ := nodup_drop_pair cfg.hnd
  have hBn : (a, b) ∉ post1 ++ em :: ep :: post2 := (List.nodup_cons.1 cfg.hnd).1
  have hemB : em ≠ (a, b) := fun h => hBn (h ▸ cfg.hem)
  have hepB : ep ≠ (a, b) := fun h => hBn (h ▸ cfg.hep)
  -- the new path
  have h0 := a0_arc aux
  have eL : evOn α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (a, c) =
      evOn α β ([] ++ (a, c) :: (c, b) :: P') (a, c) := by
    simp only [List.nil_append]
    rw [evOn_cons, evOn_cons, evOn_cons, evOn_cons,
      evOn_drop_pair _ _ _ _ _ _ _ (ev1_none_symm _ _ _ _ cfg.hmL) (ev1_none_symm _ _ _ _ cfg.hpL)]
  have eR : evOn α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (c, b) =
      evOn α β ([] ++ (a, c) :: (c, b) :: P') (c, b) := by
    simp only [List.nil_append]
    rw [evOn_cons, evOn_cons, evOn_cons, evOn_cons,
      evOn_drop_pair _ _ _ _ _ _ _ (ev1_none_symm _ _ _ _ cfg.hmR) (ev1_none_symm _ _ _ _ cfg.hpR)]
  have gL : gcode α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (a, c) =
      gcode α β ([] ++ (a, c) :: (c, b) :: P') (a, c) := by unfold gcode; rw [eL]
  have gR : gcode α β ((a, c) :: (c, b) :: (post1 ++ em :: ep :: post2)) (c, b) =
      gcode α β ([] ++ (a, c) :: (c, b) :: P') (c, b) := by unfold gcode; rw [eR]
  have gB' : gcode α β ([] ++ (a, b) :: P') (a, b) = (sortPar F).map Prod.snd := by
    unfold gcode; rw [evOn_old]; rfl
  -- the old side
  have eB : evOn α β ((a, b) :: (post1 ++ em :: ep :: post2)) (a, b) =
      evOn α β post1 (a, b) ++ (ym.t, bm) :: (yp.t, bp) :: evOn α β post2 (a, b) := by
    rw [evOn_cons, ev1_self, evOn_append, evOn_cons, evOn_cons, hA1, hA2]; simp
  have hndB := cfg.hpd (a, b) List.mem_cons_self
  have hp1 : (evOn α β ((a, b) :: (post1 ++ em :: ep :: post2)) (a, b)).Perm (F ++ [(ym.t, bm), (yp.t, bp)]) := by
    rw [eB, hF, hP', evOn_append]
    have : evOn α β post1 (a, b) ++ (ym.t, bm) :: (yp.t, bp) :: evOn α β post2 (a, b) =
        evOn α β post1 (a, b) ++ [(ym.t, bm), (yp.t, bp)] ++ evOn α β post2 (a, b) := by simp
    rw [this]
    exact perm_mid _ _ _
  have hnd2 := ((hp1.map Prod.fst).nodup_iff).1 hndB
  have hFnd : (F.map Prod.fst).Nodup := by rw [List.map_append] at hnd2; exact (List.nodup_append.1 hnd2).1
  have hkey : ym.t ≠ yp.t := by
    rw [List.map_append, List.nodup_append] at hnd2
    have := hnd2.2.1
    simp at this
    exact this
  -- the passive feet are not between the feet of the hairpin
  have hsep0 : ∀ z ∈ F, (z.1 < ym.t ∧ z.1 < yp.t) ∨ (ym.t < z.1 ∧ yp.t < z.1) := by
    intro z hz
    obtain ⟨γ, hγ, hzγ⟩ := evOn_mem _ _ _ _ _ hz
    have hγm : γ ≠ em := fun h => hmn (h ▸ hγ)
    have hγp : γ ≠ ep := fun h => hpn (h ▸ hγ)
    have hγpost : γ ∈ post1 ++ em :: ep :: post2 := (sublist_drop_pair (a, b) post1 post2 em ep).subset
      (List.mem_cons_of_mem _ hγ) |> fun h => by
        rcases List.mem_cons.1 h with h | h
        · exact absurd (h ▸ hγ) (List.nodup_cons.1 hndP).1
        · exact h
    rcases (cfg.hstr γ hγpost hγm hγp).2 with ⟨n1, -⟩ | hpass
    · rw [ev1_none_symm _ _ _ _ n1] at hzγ; simp at hzγ
    obtain ⟨xB, xR, E', hxB, hxR, hB, -, -⟩ := passive_arc cfg.hO γ cfg.hpa cfg.hpb cfg.hpc cfg.hdr hpass
    rw [hB] at hzγ
    have hz' := (Option.some.inj hzγ).symm
    rw [hz']
    have hcγ := ev1_cid α β (a, b) γ _ hB
    have hγB : γ ≠ (a, b) := fun h => hBn (h ▸ hγpost)
    have hmemz : (xB.t, E') ∈ evOn α β ((a, b) :: (post1 ++ em :: ep :: post2)) (a, b) := by
      rw [eB]; rw [← hz']
      have hz2 : z ∈ evOn α β post1 (a, b) ++ evOn α β post2 (a, b) := by rw [← evOn_append]; exact hz
      rcases List.mem_append.1 hz2 with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have hmemm : (ym.t, bm) ∈ evOn α β ((a, b) :: (post1 ++ em :: ep :: post2)) (a, b) := by rw [eB]; simp
    have hmemp : (yp.t, bp) ∈ evOn α β ((a, b) :: (post1 ++ em :: ep :: post2)) (a, b) := by rw [eB]; simp
    have hc1 := ev1_cid α β (a, b) em _ hA1
    have hc2 := ev1_cid α β (a, b) ep _ hA2
    have hne1 : xB.t ≠ ym.t := by
      intro h
      have := congrArg (fun w : ℚ × GEv CName => w.2.cid) (keys_inj _ hndB _ _ hmemz hmemm h)
      simp only at this
      exact name_ne_strand γ em (a, b) hγm _ _ (hcγ.imp id id |>.symm) (hc1.symm) hγB hemB this
    have hne2 : xB.t ≠ yp.t := by
      intro h
      have := congrArg (fun w : ℚ × GEv CName => w.2.cid) (keys_inj _ hndB _ _ hmemz hmemp h)
      simp only at this
      exact name_ne_strand γ ep (a, b) hγp _ _ (hcγ.symm) (hc2.symm) hγB hepB this
    have hnb : ¬ ((ym.t - xB.t) * (yp.t - xB.t) < 0) := by
      intro hlt
      have hepq : lerp3 ep.1 ep.2 0 = em.2 := by rw [lerp3_zero, cfg.hV]
      refine pieces_contra cfg.hO γ.1 γ.2 xB xR hxB hxR 2 em.1 em.2 ym hym 1 ⟨zero_le_one, le_rfl⟩ 2 ep.1 ep.2 yp hyp 0
        ⟨le_rfl, zero_le_one⟩ em.2 (congrArg (prj α β) (lerp3_one _ _)) (congrArg (prj α β) hepq) cfg.hVin
        (cfg.hNF γ hγpost em cfg.hem hγm) (cfg.hNF γ hγpost ep cfg.hep hγp) (cfg.hvx γ hγpost hγm hγp) ?_
      rw [lineF_B cfg.hO _ _ _ _ ym hym, lineF_B cfg.hO _ _ _ _ yp hyp]
      obtain ⟨-, -, -, -, rR⟩ := xing_R_data cfg.hO γ.1 γ.2 xR hxR
      have h1 : 0 < (1 - xR.t) ^ 2 := pow_pos (by linarith [rR.2.2.2]) 2
      have : -(1 - xR.t) * (ym.t - xB.t) * (-(1 - xR.t) * (yp.t - xB.t)) =
          (1 - xR.t) ^ 2 * ((ym.t - xB.t) * (yp.t - xB.t)) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg h1 hlt
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hnb
    · exact absurd (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hnb
    · exact Or.inr ⟨h1, h2⟩
  -- the gap lemma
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
  refine ⟨A, C, N0.map Prod.snd, ?_, ?_, ?_, hAC⟩
  · rcases hN0 with h | h <;> rw [h] <;> simp
  · have hp2 : (evOn α β ((a, b) :: (post1 ++ em :: ep :: post2)) (a, b)).Perm (F ++ N0) :=
      hp1.trans (List.Perm.append_left _ (sortPar_perm _).symm)
    unfold gcode
    rw [sortPar_eq_of_perm hp2 hndB, g1]
    simp
  · rw [gL, gR, h0, gB']
    have : sortPar F = A ++ C := by have := g2; simp at this; exact this
    rw [this]; simp

/-- names of a strand's crossings differ from the names of the hairpin crossings -/
theorem cid_ne_arm_of (e f g B : Edge) (heg : e ≠ g) (heB : e ≠ B) (c d : CName) (hc : c = (e, f) ∨ c = (f, e))
    (hd : d = (g, B) ∨ d = (B, g)) : c ≠ d := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp [heg, heB]

theorem mem_drop4 {γ : Type} (U V W : List γ) (n1 n2 m1 m2 x : γ) (hx : x ∈ U ++ (V ++ W)) :
    x ∈ U ++ n1 :: n2 :: (V ++ m1 :: m2 :: W) := by
  simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto

theorem names_sub {ν : Type} [DecidableEq ν] (G G' : List (GEv ν)) (h : ∀ x ∈ G', x ∈ G) :
    ∀ n ∈ names G', n ∈ names G := by
  intro n hn
  rw [names_mem] at hn ⊢
  obtain ⟨e, he, rfl⟩ := hn
  exact ⟨e, h e he, rfl⟩

/-- **The step FBB.** -/
theorem stepFBB {post1 post2 : List Edge} (cfg : FBBCfg α β a b c tA tB tC post em ep)
    (hpost : post = post1 ++ em :: ep :: post2) :
    ColEq (gevs α β ((a, b) :: post)) (gevs α β ((a, c) :: (c, b) :: post)) := by
  obtain ⟨ym, yp, hym, hyp, hEm, hEp, hA1, hA2, hov, hpos⟩ := fbb_events cfg
  set Xm : GEv CName := ⟨if ym.eOver then (em, (a, b)) else ((a, b), em), ym.eOver, ym.pos⟩ with hXm
  set Xp : GEv CName := ⟨if yp.eOver then (ep, (a, b)) else ((a, b), ep), yp.eOver, yp.pos⟩ with hXp
  set bm : GEv CName := ⟨if ym.eOver then (em, (a, b)) else ((a, b), em), !ym.eOver, ym.pos⟩ with hbm
  set bp : GEv CName := ⟨if yp.eOver then (ep, (a, b)) else ((a, b), ep), !yp.eOver, yp.pos⟩ with hbp
  obtain ⟨A, C, N, hN, gB, garc, hAC⟩ := fbb_arc cfg hpost ym yp bm bp hym hyp hA1 hA2
  subst hpost
  set post := post1 ++ em :: ep :: post2 with hpostdef
  set X := (a, b) :: post with hX
  set X' := (a, c) :: (c, b) :: post with hX'
  set ρ := GEv.rename (swapN (a, b) (c, b)) with hρ
  obtain ⟨hndP, hmn, hpn⟩ := nodup_drop_pair cfg.hnd
  have hBn : (a, b) ∉ post := (List.nodup_cons.1 cfg.hnd).1
  have hfB : ∀ f ∈ post, f ≠ (a, b) := fun f hf h => hBn (h ▸ hf)
  have hemB := hfB em cfg.hem
  have hepB := hfB ep cfg.hep
  have hRpost : (c, b) ∉ post := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  have hfR : ∀ f ∈ post, f ≠ (c, b) := fun f hf h => hRpost (h ▸ hf)
  have hNFof : ∀ e ∈ post, ∀ f ∈ [] ++ post, f ≠ e → NoShared α β a b c e.1 e.2 f.1 f.2 :=
    fun e he f hf hfe => cfg.hNF e he f hf (Ne.symm hfe)
  -- the arms
  set Am := (sortPar (evOn α β [] em ++ evOn α β post em)).map Prod.snd with hAm
  set Cp := (sortPar (evOn α β [] ep ++ evOn α β post ep)).map Prod.snd with hCp
  have go1 : gcode α β X em = Am ++ [Xm] :=
    arm_code_last cfg.hO 2 [] post X em ym Xm hym cfg.hVin (by rw [hX, evOn_cons, hEm]; rfl)
      (cfg.hpd em (List.mem_cons_of_mem _ cfg.hem)) (hNFof em cfg.hem)
  have gn1 : gcode α β X' em = Am :=
    arm_code_plain (α := α) (β := β) [] post X' em (by rw [hX', evOn_cons, evOn_cons, cfg.hmL, cfg.hmR]; rfl)
  have go2 : gcode α β X ep = Xp :: Cp :=
    arm_code_first cfg.hO 2 [] post X ep yp Xp hyp (by rw [← cfg.hV]; exact cfg.hVin)
      (by rw [hX, evOn_cons, hEp]; rfl) (cfg.hpd ep (List.mem_cons_of_mem _ cfg.hep)) (hNFof ep cfg.hep)
  have gn2 : gcode α β X' ep = Cp :=
    arm_code_plain (α := α) (β := β) [] post X' ep (by rw [hX', evOn_cons, evOn_cons, cfg.hpL, cfg.hpR]; rfl)
  -- names on the arms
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
  set P1 := post1.flatMap (gcode α β X) with hP1
  set P2 := post2.flatMap (gcode α β X) with hP2
  have hP1' : post1.flatMap (gcode α β X') = P1.map ρ := hflat post1 (fun e he => List.mem_append_left _ he)
  have hP2' : post2.flatMap (gcode α β X') = P2.map ρ := hflat post2 (fun e he => List.mem_append_right _ he)
  have hfm : ∀ f : Edge → List (GEv CName), post.flatMap f = post1.flatMap f ++ (f em ++ (f ep ++ post2.flatMap f)) := by
    intro f; rw [hpostdef, List.flatMap_append, List.flatMap_cons, List.flatMap_cons]
  -- the two codes
  set U := A.map Prod.snd with hU
  set V := C.map Prod.snd ++ P1 ++ Am with hV'
  set W := Cp ++ P2 with hW
  have hOld : ∀ n1 n2 : GEv CName, N = [n1, n2] →
      gevs α β X = U ++ n1 :: n2 :: (V ++ Xm :: Xp :: W) := by
    intro n1 n2 hn
    rw [hX, gevs_eq, List.flatMap_cons, ← hX, hfm, gB, hn, go1, go2]
    simp [hU, hV', hW, List.append_assoc]
    rfl
  set old' := U ++ (V ++ W) with hold'
  have hNew : gevs α β X' = old'.map ρ := by
    rw [hX', gevs_eq, List.flatMap_cons, List.flatMap_cons, ← hX', hfm, ← List.append_assoc (gcode α β X' (a, c)), garc,
      gn1, gn2, hP1', hP2']
    rw [hold', hU, hV', hW]
    simp only [List.map_append, hAm, hCp, hfixArm em cfg.hem, hfixArm ep cfg.hep, List.append_assoc]
  -- names of the rest differ from the hairpin names
  have hcm : bm.cid = (em, (a, b)) ∨ bm.cid = ((a, b), em) := by simp only [hbm]; cases ym.eOver <;> simp
  have hcp : bp.cid = (ep, (a, b)) ∨ bp.cid = ((a, b), ep) := by simp only [hbp]; cases yp.eOver <;> simp
  have hrest0 : ∀ x ∈ U ++ (V ++ W), x.cid ≠ bm.cid ∧ x.cid ≠ bp.cid := by
    intro x hx
    simp only [hU, hV', hW, List.mem_append] at hx
    rcases hx with hx | ((hx | hx) | hx) | (hx | hx)
    · -- passive events on `B`
      rw [List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      have hw' := hAC w (List.mem_append_left _ hw)
      obtain ⟨f, hf, hc⟩ := evOn_cid _ _ _ _ _ hw'
      have hfm' : f ≠ em := fun h => hmn (h ▸ hf)
      have hfp : f ≠ ep := fun h => hpn (h ▸ hf)
      have hfB' : f ≠ (a, b) := hfB f (hP' f hf)
      exact ⟨cid_ne_arm_of f (a, b) em (a, b) hfm' hfB' _ _ hc.symm hcm,
        cid_ne_arm_of f (a, b) ep (a, b) hfp hfB' _ _ hc.symm hcp⟩
    · rw [List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      have hw' := hAC w (List.mem_append_right _ hw)
      obtain ⟨f, hf, hc⟩ := evOn_cid _ _ _ _ _ hw'
      have hfm' : f ≠ em := fun h => hmn (h ▸ hf)
      have hfp : f ≠ ep := fun h => hpn (h ▸ hf)
      have hfB' : f ≠ (a, b) := hfB f (hP' f hf)
      exact ⟨cid_ne_arm_of f (a, b) em (a, b) hfm' hfB' _ _ hc.symm hcm,
        cid_ne_arm_of f (a, b) ep (a, b) hfp hfB' _ _ hc.symm hcp⟩
    · -- strands before the arms
      rw [hP1, List.mem_flatMap] at hx
      obtain ⟨e, he, hxe⟩ := hx
      obtain ⟨f, -, hc⟩ := gcode_cid _ _ _ _ _ hxe
      have he' : e ∈ post1 ++ post2 := List.mem_append_left _ he
      exact ⟨cid_ne_arm_of e f em (a, b) (fun h => hmn (h ▸ he')) (hfB e (hP' e he')) _ _ hc hcm,
        cid_ne_arm_of e f ep (a, b) (fun h => hpn (h ▸ he')) (hfB e (hP' e he')) _ _ hc hcp⟩
    · -- the arm `em`
      obtain ⟨f, hf, hc⟩ := armcid em cfg.hem x hx
      exact ⟨name_ne_both em f em (a, b) hemB (hfB f hf) _ _ hc hcm,
        name_ne_both em f ep (a, b) hemB (hfB f hf) _ _ hc hcp⟩
    · obtain ⟨f, hf, hc⟩ := armcid ep cfg.hep x hx
      exact ⟨name_ne_both ep f em (a, b) hepB (hfB f hf) _ _ hc hcm,
        name_ne_both ep f ep (a, b) hepB (hfB f hf) _ _ hc hcp⟩
    · rw [hP2, List.mem_flatMap] at hx
      obtain ⟨e, he, hxe⟩ := hx
      obtain ⟨f, -, hc⟩ := gcode_cid _ _ _ _ _ hxe
      have he' : e ∈ post1 ++ post2 := List.mem_append_right _ he
      exact ⟨cid_ne_arm_of e f em (a, b) (fun h => hmn (h ▸ he')) (hfB e (hP' e he')) _ _ hc hcm,
        cid_ne_arm_of e f ep (a, b) (fun h => hpn (h ▸ he')) (hfB e (hP' e he')) _ _ hc hcp⟩
  have hcmp : bm.cid ≠ bp.cid := by
    simp only [hbm, hbp, hov]
    cases yp.eOver <;> simp [cfg.hmp]
  -- R2
  have hR2 : ColEq (gevs α β X) old' := by
    have hover : ∀ n1 n2 : GEv CName, ((n1 = bm ∧ n2 = bp) ∨ (n1 = bp ∧ n2 = bm)) →
        (n1.over = true ∧ n2.over = true ∧ Xm.over = false ∧ Xp.over = false) ∨
        (n1.over = false ∧ n2.over = false ∧ Xm.over = true ∧ Xp.over = true) := by
      intro n1 n2 h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hbm, hbp, hXm, hXp, ← hov] <;> cases ym.eOver <;> simp
    rcases hN with hN | hN
    · rw [hOld bm bp hN]
      refine colEq_R2_two U V W bm bp Xm Xp (hover bm bp (Or.inl ⟨rfl, rfl⟩)) hcmp (Or.inl ⟨rfl, rfl⟩)
        (by simp only [hbm, hbp]; exact hpos) (by simp only [hXm, hXp]; exact hpos) ?_
      intro x hx; exact hrest0 x hx
    · rw [hOld bp bm hN]
      refine colEq_R2_two U V W bp bm Xm Xp (hover bp bm (Or.inr ⟨rfl, rfl⟩)) (Ne.symm hcmp) (Or.inr ⟨rfl, rfl⟩)
        (by simp only [hbm, hbp]; exact Ne.symm hpos) (by simp only [hXm, hXp]; exact hpos) ?_
      intro x hx; exact ⟨(hrest0 x hx).2, (hrest0 x hx).1⟩
  -- the renaming
  have hsub : ∀ x ∈ old', x ∈ gevs α β X := by
    intro x hx
    rcases hN with hN | hN <;> rw [hOld _ _ hN] <;> exact mem_drop4 U V W _ _ _ _ x hx
  have hinj := names_inj_swap α β (a, b) (c, b) X cfg.hRn
  have hren : ColEq old' (old'.map ρ) :=
    colEq_renameOn _ old' (fun x hx y hy h => hinj x (names_sub _ _ hsub x hx) y (names_sub _ _ hsub y hy) h)
  rw [hNew]
  exact hR2.trans hren

end fbb

end Lean42
