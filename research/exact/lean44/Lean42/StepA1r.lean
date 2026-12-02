/-
  Lean42.StepA1r -- the elementary step in which one strand `e0` cuts the corner `c` of the fan triangle: it crosses the two
  new sides `L` and `R` and not the old side `B` (DELTA_TO_R.md, section 3, case A1r).  The new path has two new crossings
  with `e0`, adjacent on `e0` and adjacent on the new path: an R2 move (an insertion).
-/
import Lean42.StepA1s
import Lean42.R2Pairs
import Lean42.Order2

namespace Lean42

section a1r
variable {α β : ℚ} {a b c tA tB tC : Pt} {post : List Edge}

theorem odet_ne_cb {α β : ℚ} {a b c : Pt} (hO : Odet α β a b c ≠ 0) : c ≠ b := by
  intro h; subst h; apply hO; unfold Odet det2; ring

theorem sortPar_two_lt (p q : ℚ × GEv CName) (h : p.1 < q.1) : sortPar [p, q] = [p, q] := by
  apply sortPar_eq_of_SS_perm
  · simp [SS, h]
  · exact List.Perm.refl _

theorem sortPar_two_swap (p q : ℚ × GEv CName) (h : q.1 < p.1) : sortPar [p, q] = [q, p] := by
  apply sortPar_eq_of_SS_perm
  · simp [SS, h]
  · exact List.Perm.swap _ _ _

/-- the event on the path edge produced by a crossing with the strand `e`, for a side `i` -/
theorem arc_event (hO : Odet α β a b c ≠ 0) (i : Fin 3) (e : Edge)
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ y : Pt, 0 ≤ la α β a b c y → 0 ≤ lb α β a b c y → 0 ≤ lc α β a b c y → InDrawn α β tA tB tC y)
    (hna : nonAdj e (sideE a b c i) = true) (x : Xing) (hx : xing α β e (sideE a b c i) = some x)
    (hfr : FreeOpen α β tA tB tC e.1 e.2) :
    ev1 α β (sideE a b c i) e = some (x.t, ⟨if x.eOver then (e, sideE a b c i) else (sideE a b c i, e), !x.eOver, x.pos⟩) ∧
      (∃ y : Xing, xing α β (sideE a b c i) e = some y ∧ y.s = x.t) := by
  obtain ⟨si, zi, pi, ti, ri⟩ := xing_side hO i e.1 e.2 x hx
  have hz := hz_of_hgt (tA := tA) (tB := tB) (tC := tC) α β e.1 e.2 (sideE a b c i).1 (sideE a b c i).2 x hx
    (side_plane i hpa hpb hpc).1 (side_plane i hpa hpb hpc).2
    (hfr _ ri.1 ri.2.1 (side_indrawn hO i e.1 e.2 x hx hdr))
  refine ⟨ev1_swap α β e (sideE a b c i) hna x hx hz, ?_⟩
  obtain ⟨y, hy, hys, -, -⟩ := xing_swap α β e (sideE a b c i) x hx hz
  exact ⟨y, hy, hys⟩

theorem cid_ne_LR (e L R : Edge) (hLR : L ≠ R) (heL : e ≠ L) (heR : e ≠ R) (o o' : Bool) :
    (if o then (e, L) else (L, e)) ≠ (if o' then (e, R) else (R, e)) := by
  cases o <;> cases o' <;> simp <;> tauto

/-- a strand that cuts the corner `c`: it crosses `L` and `R` and not `B` -/
def CrossLR (α β : ℚ) (a b c tA tB tC : Pt) (e : Edge) : Prop :=
  nonAdj e (a, c) = true ∧ nonAdj e (c, b) = true ∧ (xing α β e (a, c)).isSome ∧ (xing α β e (c, b)).isSome ∧
    ev1 α β e (a, b) = none ∧ Free α β tA tB tC e.1 e.2

/-- the hypotheses of the step A1r (with the moving edge first in the list) -/
structure A1rCfg (α β : ℚ) (a b c tA tB tC : Pt) (post : List Edge) (e0 : Edge) : Prop where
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
  he0 : e0 ∈ post
  hcr : CrossLR α β a b c tA tB tC e0
  hstr : ∀ e ∈ post, e ≠ e0 → ev1 α β e (a, c) = none ∧
    ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e)
  hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2

/-- **The code of the crosser `e0`:** two new events appear, adjacent. -/
theorem a1r_e0 {e0 : Edge} (cfg : A1rCfg α β a b c tA tB tC post e0) :
    ∃ (A C : List (GEv CName)) (EL ER bL bR : GEv CName) (xL xR : Xing),
      xing α β e0 (a, c) = some xL ∧ xing α β e0 (c, b) = some xR ∧
      ev1 α β e0 (a, c) = some (xL.s, EL) ∧ ev1 α β e0 (c, b) = some (xR.s, ER) ∧
      ev1 α β (a, c) e0 = some (xL.t, bL) ∧ ev1 α β (c, b) e0 = some (xR.t, bR) ∧
      bL.cid = EL.cid ∧ bR.cid = ER.cid ∧ EL.over = ER.over ∧ bL.over = !EL.over ∧ bR.over = !ER.over ∧
      EL.pos ≠ ER.pos ∧ bL.pos = EL.pos ∧ bR.pos = ER.pos ∧ EL.cid ≠ ER.cid ∧
      (EL.cid = (e0, (a, c)) ∨ EL.cid = ((a, c), e0)) ∧ (ER.cid = (e0, (c, b)) ∨ ER.cid = ((c, b), e0)) ∧
      gcode α β ((a, b) :: post) e0 = A ++ C ∧
      (gcode α β ((a, c) :: (c, b) :: post) e0 = A ++ EL :: ER :: C ∨
        gcode α β ((a, c) :: (c, b) :: post) e0 = A ++ ER :: EL :: C) ∧
      (∀ x ∈ A ++ C, ∃ f ∈ post, f ≠ e0 ∧ (x.cid = (e0, f) ∨ x.cid = (f, e0))) := by
  obtain ⟨hnL, hnR, hL, hR, hB0, hfr⟩ := cfg.hcr
  obtain ⟨xL, hxL⟩ := Option.isSome_iff_exists.1 hL
  obtain ⟨xR, hxR⟩ := Option.isSome_iff_exists.1 hR
  have hLpost : (a, c) ∉ post := cfg.hLn
  have hRpost : (c, b) ∉ post := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  obtain ⟨hov, -, hpos⟩ := two_cross cfg.hO 1 0 (by decide) e0.1 e0.2 xL xR hxL hxR cfg.hpa cfg.hpb cfg.hpc cfg.hdr hfr
  have hposne : xL.pos ≠ xR.pos := hpos (by simp [kap])
  obtain ⟨hbL, -⟩ := arc_event cfg.hO 1 e0 cfg.hpa cfg.hpb cfg.hpc cfg.hdr hnL xL hxL hfr.toOpen
  obtain ⟨hbR, -⟩ := arc_event cfg.hO 0 e0 cfg.hpa cfg.hpb cfg.hpc cfg.hdr hnR xR hxR hfr.toOpen
  have hEL := ev1_of_xing α β e0 (a, c) hnL xL hxL
  have hER := ev1_of_xing α β e0 (c, b) hnR xR hxR
  have hLR : (a, c) ≠ (c, b) := by
    intro h
    exact odet_ne_cb cfg.hO (Prod.mk.inj h).2
  have hes : e0 ∈ [] ++ (a, b) :: post := List.mem_append_right _ (List.mem_cons_of_mem _ cfg.he0)
  have hes' : e0 ∈ [] ++ (a, c) :: (c, b) :: post :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ cfg.he0))
  have hnd1 := cfg.hpd e0 hes
  have hnd2 := cfg.hpd' e0 hes'
  set EL : GEv CName := ⟨if xL.eOver then (e0, (a, c)) else ((a, c), e0), xL.eOver, xL.pos⟩ with hELdef
  set ER : GEv CName := ⟨if xR.eOver then (e0, (c, b)) else ((c, b), e0), xR.eOver, xR.pos⟩ with hERdef
  have hELmem : (xL.s, EL) ∈ evOn α β ([] ++ (a, c) :: (c, b) :: post) e0 :=
    mem_evOn_cons_head _ _ _ _ _ _ hEL
  have hERmem : (xR.s, ER) ∈ evOn α β ([] ++ (a, c) :: (c, b) :: post) e0 :=
    mem_evOn_cons_tail _ _ _ _ _ _ (mem_evOn_cons_head _ _ _ _ _ _ hER)
  have he0L : e0 ≠ (a, c) := fun h => hLpost (h ▸ cfg.he0)
  have he0R : e0 ≠ (c, b) := fun h => hRpost (h ▸ cfg.he0)
  have hcidne : EL.cid ≠ ER.cid := cid_ne_LR e0 (a, c) (c, b) hLR he0L he0R xL.eOver xR.eOver
  have hkeysne : xL.s ≠ xR.s := by
    intro h
    have := keys_inj _ hnd2 _ _ hELmem hERmem h
    exact hcidne (congrArg (fun z => z.2.cid) this)
  -- the gap
  have hsep : ∀ z ∈ evOn α β [] e0 ++ evOn α β post e0,
      ((∀ n ∈ (ev1 α β e0 (a, b)).toList, z.1 < n.1) ∧
        (∀ n ∈ sortPar ((ev1 α β e0 (a, c)).toList ++ (ev1 α β e0 (c, b)).toList), z.1 < n.1)) ∨
      ((∀ n ∈ (ev1 α β e0 (a, b)).toList, n.1 < z.1) ∧
        (∀ n ∈ sortPar ((ev1 α β e0 (a, c)).toList ++ (ev1 α β e0 (c, b)).toList), n.1 < z.1)) := by
    intro z hz
    rw [hB0, hEL, hER]
    simp only [Option.toList_none, Option.toList_some, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      true_and]
    have hzf : ∃ f ∈ post, ev1 α β e0 f = some z := by
      rcases List.mem_append.1 hz with h | h
      · simp [evOn] at h
      · exact evOn_mem _ _ _ _ _ h
    obtain ⟨f, hf, hzf⟩ := hzf
    obtain ⟨x, hnaf, hx, hzs, hz2⟩ := ev1_some_xing _ _ _ _ _ hzf
    have hef : e0 ≠ f := nonAdj_ne hnaf
    have hgap := chord_gap cfg.hO e0.1 e0.2 1 0 (by decide) xL xR hxL hxR f x hx (cfg.hNF e0 cfg.he0 f hf hef)
    have hzmem : z ∈ evOn α β ([] ++ (a, c) :: (c, b) :: post) e0 :=
      mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _
        (by unfold evOn; rw [List.mem_filterMap]; exact ⟨f, hf, hzf⟩)))
    have hz1 : z.1 ≠ xL.s := by
      intro h
      have h0 := keys_inj _ hnd2 z (xL.s, EL) hzmem hELmem h
      have hz2' : z.2 = EL := by rw [h0]
      rw [hz2] at hz2'
      have hcid := congrArg GEv.cid hz2'
      have hfn : f = (a, c) ∨ e0 = (a, c) := by
        refine name_clash e0 f _ x.eOver _ ?_ hcid
        simp only [hELdef]; cases xL.eOver <;> simp
      rcases hfn with h | h
      · exact hLpost (h ▸ hf)
      · exact hLpost (h ▸ cfg.he0)
    have hz1' : z.1 ≠ xR.s := by
      intro h
      have h0 := keys_inj _ hnd2 z (xR.s, ER) hzmem hERmem h
      have hz2' : z.2 = ER := by rw [h0]
      rw [hz2] at hz2'
      have hcid := congrArg GEv.cid hz2'
      have hfn : f = (c, b) ∨ e0 = (c, b) := by
        refine name_clash e0 f _ x.eOver _ ?_ hcid
        simp only [hERdef]; cases xR.eOver <;> simp
      rcases hfn with h | h
      · exact hRpost (h ▸ hf)
      · exact hRpost (h ▸ cfg.he0)
    rw [← hzs] at hgap
    have hsp := sep_of_not_between _ _ _ hz1 hz1' hgap
    -- the list `sortPar [(xL.s, EL), (xR.s, ER)]` has the same members
    have hmemN : ∀ n ∈ sortPar ([(xL.s, EL)] ++ [(xR.s, ER)]), n.1 = xL.s ∨ n.1 = xR.s := by
      intro n hn
      have := (sortPar_perm _).subset hn
      simp at this
      rcases this with h | h <;> simp [h]
    rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; intro n hn; rcases hmemN n hn with h | h <;> rw [h] <;> assumption
    · right; intro n hn; rcases hmemN n hn with h | h <;> rw [h] <;> assumption
  obtain ⟨A, C, hmem, g1, g2⟩ := strand_surgery α β [] post (a, b) (a, c) (c, b) e0 hnd1 hnd2 hsep
  rw [hB0] at g1
  rw [hEL, hER] at g2
  simp only [Option.toList_none, List.map_nil, List.append_nil, Option.toList_some] at g1 g2
  refine ⟨A, C, EL, ER, ⟨if xL.eOver then (e0, (a, c)) else ((a, c), e0), !xL.eOver, xL.pos⟩,
    ⟨if xR.eOver then (e0, (c, b)) else ((c, b), e0), !xR.eOver, xR.pos⟩, xL, xR, hxL, hxR, hEL, hER, hbL, hbR,
    rfl, rfl, ?_, rfl, ?_, hposne, rfl, rfl, ?_, ?_, ?_, g1, ?_, ?_⟩
  · exact hov
  · rfl
  · exact hcidne
  · simp only [hELdef]; cases xL.eOver <;> simp
  · simp only [hERdef]; cases xR.eOver <;> simp
  · rcases lt_or_gt_of_ne hkeysne with hlt | hgt
    · left
      exact g2.trans (by simp only [List.singleton_append]; rw [sortPar_two_lt _ _ hlt]; simp)
    · right
      exact g2.trans (by simp only [List.singleton_append]; rw [sortPar_two_swap _ _ hgt]; simp)
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := hmem x hx
    rcases List.mem_append.1 hz with h | h
    · simp [evOn] at h
    · obtain ⟨f, hf, hzf⟩ := evOn_mem _ _ _ _ _ h
      obtain ⟨y, hna, -, -, -⟩ := ev1_some_xing _ _ _ _ _ hzf
      exact ⟨f, hf, (nonAdj_ne hna).symm, ev1_cid α β e0 f z hzf⟩

theorem flatMap_ite_single {α' β' : Type} [DecidableEq α'] (post : List α') (e0 : α') (extra : List β')
    (hnd : post.Nodup) (h : e0 ∈ post) : post.flatMap (fun e => if e = e0 then extra else []) = extra := by
  induction post with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.flatMap_cons]
    by_cases hx : x = e0
    · subst hx
      have : x ∉ xs := (List.nodup_cons.1 hnd).1
      have h2 : xs.flatMap (fun e => if e = x then extra else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro y hy
        have : y ≠ x := fun hh => this (hh ▸ hy)
        simp [this]
      simp [h2]
    · have h' : e0 ∈ xs := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hx
        · exact h
      simp [hx, ih (List.nodup_cons.1 hnd).2 h']

/-- the kinds of strands of the step A1r -/
def A1rCls (α β : ℚ) (a b c : Pt) (σ : CName → CName) (e0 e : Edge) : Prop :=
  e = e0 ∨
  (e ≠ e0 ∧ ev1 α β (a, b) e = none ∧ ev1 α β (a, c) e = none ∧ ev1 α β (c, b) e = none) ∨
  (e ≠ e0 ∧ ∃ (xB xR : Xing) (E : GEv CName), xing α β e (a, b) = some xB ∧ xing α β e (c, b) = some xR ∧
      ev1 α β (a, b) e = some (xB.t, E) ∧ ev1 α β (c, b) e = some (xR.t, E.rename σ) ∧ ev1 α β (a, c) e = none ∧
      kR α β (c, b) e = xR.t ∧ (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e)))

theorem cls_aux (hO : Odet α β a b c ≠ 0) (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0)
    (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ x : Pt, 0 ≤ la α β a b c x → 0 ≤ lb α β a b c x → 0 ≤ lc α β a b c x → InDrawn α β tA tB tC x)
    (e0 e : Edge) (he0 : e ≠ e0) (hLn : ev1 α β e (a, c) = none)
    (hcase : (ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e) :
    A1rCls α β a b c (swapN (a, b) (c, b)) e0 e := by
  rcases hcase with ⟨h1, h2⟩ | hp
  · exact Or.inr (Or.inl ⟨he0, ev1_none_symm _ _ _ _ h1, ev1_none_symm _ _ _ _ hLn, ev1_none_symm _ _ _ _ h2⟩)
  · obtain ⟨xB, xR, E', hxB, hxR, hB, hR, y, hy, hys⟩ := passive_arc hO e hpa hpb hpc hdr hp
    refine Or.inr (Or.inr ⟨he0, xB, xR, E', hxB, hxR, hB, hR, ev1_none_symm _ _ _ _ hLn, ?_, ?_⟩)
    · simp [kR, hy, hys]
    · exact (ev1_cid α β (a, b) e _ hB).symm

theorem a1r_cls {e0 : Edge} (cfg : A1rCfg α β a b c tA tB tC post e0) (e : Edge) (he : e ∈ post) :
    A1rCls α β a b c (swapN (a, b) (c, b)) e0 e := by
  by_cases he0 : e = e0
  · exact Or.inl he0
  · obtain ⟨hLn, hcase⟩ := cfg.hstr e he he0
    rcases hcase with ⟨h1, h2⟩ | hp
    · exact Or.inr (Or.inl ⟨he0, ev1_none_symm _ _ _ _ h1, ev1_none_symm _ _ _ _ hLn, ev1_none_symm _ _ _ _ h2⟩)
    · obtain ⟨xB, xR, E', hxB, hxR, hB, hR, y, hy, hys⟩ := passive_arc cfg.hO e cfg.hpa cfg.hpb cfg.hpc cfg.hdr hp
      refine Or.inr (Or.inr ⟨he0, xB, xR, E', hxB, hxR, hB, hR, ev1_none_symm _ _ _ _ hLn, ?_, ?_⟩)
      · simp [kR, hy, hys]
      · exact (ev1_cid α β (a, b) e _ hB).symm

/-- the map of events from the old arc to the new path in the step A1r -/
def PhiA1r (α β : ℚ) (a b c : Pt) (σ : CName → CName) (z : ℚ × GEv CName) : ℚ × GEv CName :=
  (kR α β (c, b) (oth (a, b) z.2.cid) + 1, z.2.rename σ)

theorem a1r_arc {e0 : Edge} (cfg : A1rCfg α β a b c tA tB tC post e0) (xL xR : Xing) (bL bR : GEv CName)
    (hxL : xing α β e0 (a, c) = some xL) (hxR : xing α β e0 (c, b) = some xR)
    (hbL : ev1 α β (a, c) e0 = some (xL.t, bL)) (hbR : ev1 α β (c, b) e0 = some (xR.t, bR))
    (hB0 : ev1 α β e0 (a, b) = none) (hnR : nonAdj e0 (c, b) = true)
    (hbRcid : bR.cid = (e0, (c, b)) ∨ bR.cid = ((c, b), e0)) :
    gcode α β ((a, c) :: (c, b) :: post) (a, c) ++ gcode α β ((a, c) :: (c, b) :: post) (c, b) =
      [bL, bR] ++ (gcode α β ((a, b) :: post) (a, b)).map (GEv.rename (swapN (a, b) (c, b))) := by
  have Bn : (a, b) ∉ post := fun h => (List.nodup_cons.1 cfg.hnd).1 h
  have hRO : (c, b) ∉ post := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  have hfB : ∀ f ∈ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have hfR : ∀ f ∈ post, f ≠ (c, b) := fun f hf h => hRO (h ▸ hf)
  have hcls := a1r_cls cfg
  have hpostnd : post.Nodup := (List.nodup_cons.1 cfg.hnd).2
  obtain ⟨xL1, xL2, xL3, xL4, xL5, xL6⟩ := xing_params α β e0 (a, c) xL hxL
  obtain ⟨xR1, xR2, xR3, xR4, xR5, xR6⟩ := xing_params α β e0 (c, b) xR hxR
  have hextra : SS [((xL.t, bL) : ℚ × GEv CName), (xR.t + 1, bR)] := by
    simp only [SS, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff, implies_true,
      and_true, List.Pairwise.nil]
    linarith
  have hshift : shift1 (xR.t, bR) = (xR.t + 1, bR) := rfl
  refine arc_extra α β [] post (a, b) (a, c) (c, b) (nonAdj_LR a b c) (nonAdj_RL a b c)
    (PhiA1r α β a b c (swapN (a, b) (c, b))) (GEv.rename (swapN (a, b) (c, b))) (fun z => rfl)
    [(xL.t, bL), (xR.t + 1, bR)] ?_ hextra ?_ ?_ (cfg.hpd _ List.mem_cons_self)
    (cfg.hpd' _ List.mem_cons_self) (cfg.hpd' _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ ?_
  · -- the permutation
    have h := perm_arc2 α β (a, b) (a, c) (c, b) (PhiA1r α β a b c (swapN (a, b) (c, b)))
      (fun e => if e = e0 then [(xL.t, bL), (xR.t + 1, bR)] else []) post ?_
    · rw [flatMap_ite_single post e0 _ hpostnd cfg.he0] at h
      exact h
    · intro e he
      rcases hcls e he with rfl | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR', E, hxB, hxR', h1, h2, h3, h4, h5⟩
      · rw [ev1_none_symm _ _ _ _ hB0, hbL, hbR]
        simp [hshift]
      · rw [h1, h2, h3]; simp [hne]
      · rw [h1, h2, h3]
        have ho : oth (a, b) E.cid = e := oth_eq _ e (hfB e he) _ (h5.symm)
        simp only [Option.toList_some, Option.toList_none, List.map_cons, List.map_nil, List.nil_append,
          List.append_nil, if_neg hne, shift1, PhiA1r, ho, h4]
  · -- the extra events are before the others
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨f, hf, hzf⟩ := evOn_mem _ _ _ _ _ hz
    rcases hcls f hf with rfl | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR', E, hxB, hxR', h1, h2, h3, h4, h5⟩
    · rw [ev1_none_symm _ _ _ _ hB0] at hzf; simp at hzf
    · rw [h1] at hzf; simp at hzf
    · rw [h1] at hzf
      have := Option.some.inj hzf; subst this
      have ho : oth (a, b) E.cid = f := oth_eq _ f (hfB f hf) _ (h5.symm)
      have hk : (PhiA1r α β a b c (swapN (a, b) (c, b)) (xB.t, E)).1 = xR'.t + 1 := by
        simp only [PhiA1r, ho, h4]
      rw [hk]
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · linarith [xL6, xR'.t, (xing_params α β f (c, b) xR' hxR').2.2.2.2.1]
      · have hfo : e0 ≠ f := fun h => hne h.symm
        have hnd2 := cfg.hpd' _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have := crosser_first_R cfg.hO e0.1 e0.2 f.1 f.2 xL xR xB xR' hxL hxR hxB hxR' (cfg.hNF e0 cfg.he0 f hf hfo) (by
          intro h
          have hm1 : (xR.t, bR) ∈ evOn α β ((a, c) :: (c, b) :: post) (c, b) := by
            rw [show ((a, c) :: (c, b) :: post) = [] ++ (a, c) :: (c, b) :: post from rfl,
              evOn_new _ _ [] post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)]
            unfold evOn; rw [List.mem_filterMap]; exact ⟨e0, cfg.he0, hbR⟩
          have hm2 : (xR'.t, E.rename (swapN (a, b) (c, b))) ∈ evOn α β ((a, c) :: (c, b) :: post) (c, b) := by
            rw [show ((a, c) :: (c, b) :: post) = [] ++ (a, c) :: (c, b) :: post from rfl,
              evOn_new _ _ [] post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)]
            unfold evOn; rw [List.mem_filterMap]; exact ⟨f, hf, h2⟩
          have hk := keys_inj _ (cfg.hpd' _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ _ hm1 hm2 h
          have hcid := congrArg (fun z => z.2.cid) hk
          simp only [GEv.rename] at hcid
          have hEc : (swapN (a, b) (c, b)) E.cid = (f, (c, b)) ∨ (swapN (a, b) (c, b)) E.cid = ((c, b), f) := by
            rcases h5 with h | h <;> rw [h]
            · left; simp [swapN, swapE, hfB f hf]
            · right; simp [swapN, swapE, hfB f hf]
          have := cid_eq_strand (c, b) e0 f (fun h => hRO (h ▸ cfg.he0)) (hfR f hf) _ _
            (by rcases hbRcid with h | h <;> simp [h]) (by rcases hEc with h | h <;> simp [h]) hcid
          exact hfo this)
        simp only
        linarith
  · -- monotonicity
    intro x hx y hy hxy
    have hxO := hx
    have hyO := hy
    rw [evOn_old] at hxO hyO
    have hFrom : ∀ w ∈ evOn α β ([] ++ post) (a, b), ∃ e ∈ post, ev1 α β (a, b) e = some w := by
      intro w hw
      obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hw
      exact ⟨f, by simpa using hf, h⟩
    obtain ⟨e, he, hxe⟩ := hFrom x hxO
    obtain ⟨e', he', hye⟩ := hFrom y hyO
    have hPas : ∀ (e : Edge) (he : e ∈ post) (w : ℚ × GEv CName), ev1 α β (a, b) e = some w →
        e ≠ e0 ∧ ∃ (xB xR' : Xing) (E' : GEv CName), xing α β e (a, b) = some xB ∧ xing α β e (c, b) = some xR' ∧
          w.1 = xB.t ∧ (PhiA1r α β a b c (swapN (a, b) (c, b)) w).1 = xR'.t + 1 ∧
          ev1 α β (c, b) e = some (xR'.t, E') ∧ (E'.cid = (e, (c, b)) ∨ E'.cid = ((c, b), e)) := by
      intro e he w hw
      rcases hcls e he with rfl | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR', E, hxB, hxR', h1, h2, h3, h4, h5⟩
      · rw [ev1_none_symm _ _ _ _ hB0] at hw; simp at hw
      · rw [h1] at hw; simp at hw
      · rw [h1] at hw
        have hw' := Option.some.inj hw; subst hw'
        have ho : oth (a, b) E.cid = e := oth_eq _ e (hfB e he) _ (h5.symm)
        refine ⟨hne, xB, xR', E.rename (swapN (a, b) (c, b)), hxB, hxR', rfl, ?_, h2, ?_⟩
        · simp only [PhiA1r, ho, h4]
        · rcases h5 with h | h
          · left; simp [GEv.rename, h, swapN, swapE, hfB e he]
          · right; simp [GEv.rename, h, swapN, swapE, hfB e he]
    obtain ⟨hne, xB, xR', Ex, hxB, hxR', hx1, hΦx, hEx, hEcx⟩ := hPas e he x hxe
    obtain ⟨hne', xB', xR'', Ey, hxB', hxR'', hy1, hΦy, hEy, hEcy⟩ := hPas e' he' y hye
    have hee : e ≠ e' := by
      intro h; subst h
      rw [hxe] at hye
      have := Option.some.inj hye
      rw [this] at hxy; exact absurd hxy (lt_irrefl _)
    have hRne : xR'.t ≠ xR''.t := by
      intro h
      have hRm : ∀ (g : Edge) (zz : ℚ × GEv CName), g ∈ post → ev1 α β (c, b) g = some zz →
          zz ∈ evOn α β ((a, c) :: (c, b) :: post) (c, b) := by
        intro g zz hg hz
        rw [show ((a, c) :: (c, b) :: post) = [] ++ (a, c) :: (c, b) :: post from rfl,
          evOn_new _ _ [] post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)]
        unfold evOn; rw [List.mem_filterMap]; exact ⟨g, by simpa using hg, hz⟩
      have hk := keys_inj _ (cfg.hpd' _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ _
        (hRm e _ he hEx) (hRm e' _ he' hEy) (by simpa using h)
      have hE : Ex = Ey := by simpa using congrArg Prod.snd hk
      exact hee (cid_eq_strand (c, b) e e' (hfR e he) (hfR e' he') Ex.cid Ey.cid hEcx hEcy (by rw [hE]))
    rw [hΦx, hΦy]
    have := passive_order cfg.hO e.1 e.2 e'.1 e'.2 xB xR' xB' xR'' hxB hxR' hxB' hxR'' (cfg.hNF e he e' he' hee) hRne
      (by rw [← hx1, ← hy1]; exact hxy)
    linarith
  · -- events on `L`
    intro z hz
    rw [evOn_new _ _ [] post (a, c) (c, b) (a, c) (ev1_self _ _ _) (ev1_adj' _ _ _ _ (nonAdj_LR a b c))] at hz
    obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hz
    have hf' : f ∈ post := by simpa using hf
    rcases hcls f hf' with rfl | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR', E, hxB, hxR', h1, h2, h3, h4, h5⟩
    · rw [hbL] at h
      have := Option.some.inj h
      rw [← this]; exact xL6
    · rw [h2] at h; simp at h
    · rw [h3] at h; simp at h
  · -- events on `R`
    intro z hz
    rw [evOn_new _ _ [] post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)] at hz
    obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hz
    have hf' : f ∈ post := by simpa using hf
    rcases hcls f hf' with rfl | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR', E, hxB, hxR', h1, h2, h3, h4, h5⟩
    · rw [hbR] at h
      have := Option.some.inj h
      rw [← this]; exact xR5
    · rw [h3] at h; simp at h
    · rw [h2] at h
      have := Option.some.inj h
      rw [← this]
      exact (xing_params α β f (c, b) xR' hxR').2.2.2.2.1

theorem gcode_cid (a b : ℚ) (es : List Edge) (e : Edge) (z : GEv CName) (hz : z ∈ gcode a b es e) :
    ∃ f ∈ es, z.cid = (e, f) ∨ z.cid = (f, e) := by
  unfold gcode at hz
  rw [List.mem_map] at hz
  obtain ⟨⟨k, y⟩, hy, rfl⟩ := hz
  exact evOn_cid a b es e _ ((sortPar_perm _).subset hy)

theorem names_inj_swap (α β : ℚ) (B R : Edge) (es : List Edge) (hR : R ∉ es) :
    ∀ x ∈ names (gevs α β es), ∀ y ∈ names (gevs α β es), swapN B R x = swapN B R y → x = y := by
  intro x hx y hy h
  have mem : ∀ n ∈ names (gevs α β es), n.1 ∈ es ∧ n.2 ∈ es := by
    intro n hn
    rw [names_mem] at hn
    obtain ⟨ev, hev, rfl⟩ := hn
    exact gevs_cid_mem _ _ _ ev hev
  have h1 := (mem x hx)
  have h2 := (mem y hy)
  simp only [swapN, Prod.mk.injEq] at h
  exact Prod.ext (swapE_inj _ _ _ hR _ _ h1.1 h2.1 h.1) (swapE_inj _ _ _ hR _ _ h1.2 h2.2 h.2)

/-- a crossing name that cannot be one of the four new names of the step A1r -/
def GoodName (L R e0 : Edge) (c : CName) : Prop :=
  c.1 ≠ L ∧ c.2 ≠ L ∧ ¬ (c.1 = e0 ∧ c.2 = R) ∧ ¬ (c.1 = R ∧ c.2 = e0)

theorem good_swap (B L R e0 : Edge) (post : List Edge) (hLR : L ≠ R) (he0 : e0 ∈ post) (hB : B ∉ post)
    (hL : L ∉ B :: post) (hR : R ∉ B :: post) (c : CName) (h1 : c.1 ∈ B :: post) (h2 : c.2 ∈ B :: post)
    (hne : c.1 ≠ c.2) (hno1 : c ≠ (e0, B)) (hno2 : c ≠ (B, e0)) : GoodName L R e0 (swapN B R c) := by
  obtain ⟨x, y⟩ := c
  simp only at h1 h2 hne
  simp only [GoodName, swapN, swapE]
  have hxL : x ≠ L := fun h => hL (h ▸ h1)
  have hyL : y ≠ L := fun h => hL (h ▸ h2)
  have hxR : x ≠ R := fun h => hR (h ▸ h1)
  have hyR : y ≠ R := fun h => hR (h ▸ h2)
  have he0B : e0 ≠ B := fun h => hB (h ▸ he0)
  by_cases hxB : x = B <;> by_cases hyB : y = B
  · exact absurd (hxB.trans hyB.symm) hne
  · simp [hxB, hyB, hLR.symm, hyL, hyR]
    intro h; exact hno2 (by rw [hxB, ← h])
  · simp [hxB, hyB, hLR.symm, hxL, hxR]
    intro h; exact hno1 (by rw [hyB, ← h])
  · simp [hxB, hyB, hxL, hyL]
    constructor
    · intro h h'; exact hyR h'
    · intro h h'; exact hxR h

theorem no_e0B (e1 e0 B f : Edge) (h1 : e1 ≠ e0) (h2 : e1 ≠ B) (c : CName) (hc : c = (e1, f) ∨ c = (f, e1)) :
    c ≠ (e0, B) ∧ c ≠ (B, e0) := by
  rcases hc with rfl | rfl
  · exact ⟨fun h => h1 (Prod.mk.inj h).1, fun h => h2 (Prod.mk.inj h).1⟩
  · exact ⟨fun h => h2 (Prod.mk.inj h).2, fun h => h1 (Prod.mk.inj h).2⟩

/-- **The step A1r.** -/
theorem stepA1r {e0 : Edge} (cfg : A1rCfg α β a b c tA tB tC post e0) :
    ColEq (gevs α β ((a, b) :: post)) (gevs α β ((a, c) :: (c, b) :: post)) := by
  obtain ⟨A, C, EL, ER, bL, bR, xL, xR, hxL, hxR, hEL, hER, hbL, hbR, hcL, hcR, hov, hbLo, hbRo, hpos, hbLp, hbRp,
    hcidne, hcidL, hcidR, g1, g2, hmemAC⟩ := a1r_e0 cfg
  obtain ⟨hnL, hnR, hL, hR, hB0, hfr⟩ := cfg.hcr
  have harc := a1r_arc cfg xL xR bL bR hxL hxR hbL hbR hB0 hnR (by rw [hcR]; exact hcidR)
  have Bn : (a, b) ∉ post := fun h => (List.nodup_cons.1 cfg.hnd).1 h
  have hpostnd : post.Nodup := (List.nodup_cons.1 cfg.hnd).2
  have hRpost : (c, b) ∉ post := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  have hLpost : (a, c) ∉ post := cfg.hLn
  have hfB : ∀ f ∈ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have hfR : ∀ f ∈ post, f ≠ (c, b) := fun f hf h => hRpost (h ▸ hf)
  have hfL : ∀ f ∈ post, f ≠ (a, c) := fun f hf h => hLpost (h ▸ hf)
  have hstrand : ∀ e ∈ post, e ≠ e0 →
      gcode α β ((a, c) :: (c, b) :: post) e = (gcode α β ((a, b) :: post) e).map (GEv.rename (swapN (a, b) (c, b))) := by
    intro e he hne
    exact a0_strand cfg.hO [] post cfg.hnd cfg.hRn cfg.hpd cfg.hpd' cfg.hpa cfg.hpb cfg.hpc cfg.hdr e he
      (cfg.hstr e he hne).1 (cfg.hstr e he hne).2 (fun f hf hef => cfg.hNF e he f hf hef)
  obtain ⟨post1, post2, hpost⟩ := List.append_of_mem cfg.he0
  have hn1 : ∀ e ∈ post1, e ≠ e0 := by
    intro e he h
    rw [hpost] at hpostnd
    have := List.nodup_middle.1 hpostnd
    exact (List.nodup_cons.1 this).1 (List.mem_append_left _ (h ▸ he))
  have hn2 : ∀ e ∈ post2, e ≠ e0 := by
    intro e he h
    rw [hpost] at hpostnd
    have := List.nodup_middle.1 hpostnd
    exact (List.nodup_cons.1 this).1 (List.mem_append_right _ (h ▸ he))
  have hp1 : ∀ e ∈ post1, e ∈ post := fun e he => by rw [hpost]; exact List.mem_append_left _ he
  have hp2 : ∀ e ∈ post2, e ∈ post := fun e he => by rw [hpost]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
  set σ0 := swapN (a, b) (c, b) with hσ0
  -- the three blocks
  have hP1 : post1.flatMap (gcode α β ((a, c) :: (c, b) :: post)) =
      (post1.flatMap (gcode α β ((a, b) :: post))).map (GEv.rename σ0) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr (fun e he => hstrand e (hp1 e he) (hn1 e he))
  have hP2 : post2.flatMap (gcode α β ((a, c) :: (c, b) :: post)) =
      (post2.flatMap (gcode α β ((a, b) :: post))).map (GEv.rename σ0) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr (fun e he => hstrand e (hp2 e he) (hn2 e he))
  have hfixAC : ∀ x ∈ A ++ C, x.rename σ0 = x := by
    intro x hx
    obtain ⟨f, hf, hfne, hc⟩ := hmemAC x hx
    exact rename_fix _ _ e0 f x hc (fun h => Bn (h ▸ cfg.he0)) (hfB f hf)
  have hACmap : (A ++ C).map (GEv.rename σ0) = A ++ C := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    exact hfixAC
  have hfm : ∀ f : Edge → List (GEv CName), post.flatMap f = post1.flatMap f ++ (f e0 ++ post2.flatMap f) := by
    intro f
    conv_lhs => rw [hpost]
    rw [List.flatMap_append, List.flatMap_cons]
  -- the codes
  have hGes : gevs α β ((a, b) :: post) =
      gcode α β ((a, b) :: post) (a, b) ++ (post1.flatMap (gcode α β ((a, b) :: post)) ++
        ((A ++ C) ++ post2.flatMap (gcode α β ((a, b) :: post)))) := by
    rw [gevs_eq, List.flatMap_cons, hfm, g1]
  have hGes' : gevs α β ((a, c) :: (c, b) :: post) =
      (gcode α β ((a, c) :: (c, b) :: post) (a, c) ++ gcode α β ((a, c) :: (c, b) :: post) (c, b)) ++
        (post1.flatMap (gcode α β ((a, c) :: (c, b) :: post)) ++
        (gcode α β ((a, c) :: (c, b) :: post) e0 ++ post2.flatMap (gcode α β ((a, c) :: (c, b) :: post)))) := by
    rw [gevs_eq, List.flatMap_cons, List.flatMap_cons, hfm, List.append_assoc]
  have hT : (gevs α β ((a, b) :: post)).map (GEv.rename σ0) =
      (gcode α β ((a, b) :: post) (a, b)).map (GEv.rename σ0) ++
        ((post1.flatMap (gcode α β ((a, c) :: (c, b) :: post))) ++
          ((A ++ C) ++ post2.flatMap (gcode α β ((a, c) :: (c, b) :: post)))) := by
    rw [hGes, List.map_append, List.map_append, List.map_append, hP1.symm, hP2.symm, hACmap]
  have key : ∀ a1 a2 : GEv CName, ((a1 = EL ∧ a2 = ER) ∨ (a1 = ER ∧ a2 = EL)) →
      gcode α β ((a, c) :: (c, b) :: post) e0 = A ++ a1 :: a2 :: C →
      ColEq (gevs α β ((a, c) :: (c, b) :: post)) ((gevs α β ((a, b) :: post)).map (GEv.rename σ0)) := by
    intro a1 a2 hpair hg
    set gB' := (gcode α β ((a, b) :: post) (a, b)).map (GEv.rename σ0) with hgB'
    set P1' := post1.flatMap (gcode α β ((a, c) :: (c, b) :: post)) with hP1'
    set P2' := post2.flatMap (gcode α β ((a, c) :: (c, b) :: post)) with hP2'
    have hG1 : gevs α β ((a, c) :: (c, b) :: post) =
        [] ++ bL :: bR :: ((gB' ++ P1' ++ A) ++ a1 :: a2 :: (C ++ P2')) := by
      rw [hGes', harc, hg]
      simp only [List.append_assoc, List.nil_append, List.cons_append, List.singleton_append]
    have hG2 : (gevs α β ((a, b) :: post)).map (GEv.rename σ0) = [] ++ ((gB' ++ P1' ++ A) ++ (C ++ P2')) := by
      rw [hT]
      simp only [List.append_assoc, List.nil_append]
    rw [hG1, hG2]
    have hbLc : bL.cid = (e0, (a, c)) ∨ bL.cid = ((a, c), e0) := by rw [hcL]; exact hcidL
    have hbRc : bR.cid = (e0, (c, b)) ∨ bR.cid = ((c, b), e0) := by rw [hcR]; exact hcidR
    have hLR : (a, c) ≠ (c, b) := by
      intro h
      exact odet_ne_cb cfg.hO (Prod.mk.inj h).2
    have hLB' : (a, c) ∉ (a, b) :: post := by
      intro h
      rcases List.mem_cons.1 h with h | h
      · exact odet_ne_cb cfg.hO (Prod.mk.inj h).2
      · exact hLpost h
    have hbad : ∀ e : GEv CName, GoodName (a, c) (c, b) e0 e.cid → e.cid ≠ bL.cid ∧ e.cid ≠ bR.cid := by
      intro e hg
      obtain ⟨g1', g2', g3, g4⟩ := hg
      constructor
      · rcases hbLc with h | h <;> rw [h]
        · intro h'; exact g2' (Prod.mk.inj h').2
        · intro h'; exact g1' (Prod.mk.inj h').1
      · rcases hbRc with h | h <;> rw [h]
        · intro h'; exact g3 ⟨(Prod.mk.inj h').1, (Prod.mk.inj h').2⟩
        · intro h'; exact g4 ⟨(Prod.mk.inj h').1, (Prod.mk.inj h').2⟩
    have hgood : ∀ w ∈ gevs α β ((a, b) :: post), w.cid ≠ (e0, (a, b)) → w.cid ≠ ((a, b), e0) →
        GoodName (a, c) (c, b) e0 (σ0 w.cid) := by
      intro w hw h1 h2
      exact good_swap (a, b) (a, c) (c, b) e0 post hLR cfg.he0 Bn hLB' cfg.hRn w.cid (gevs_cid_mem _ _ _ w hw).1
        (gevs_cid_mem _ _ _ w hw).2 (gevs_cid_ne _ _ _ w hw) h1 h2
    refine colEq_R2_two [] (gB' ++ P1' ++ A) (C ++ P2') bL bR a1 a2 ?_ ?_ ?_ ?_ ?_ ?_
    · have hv : a1.over = EL.over ∧ a2.over = EL.over := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, hov.symm⟩
        · exact ⟨hov.symm, rfl⟩
      rcases hEo : EL.over
      · left
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hbLo, hEo]; rfl
        · rw [hbRo, ← hov, hEo]; rfl
        · rw [hv.1, hEo]
        · rw [hv.2, hEo]
      · right
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hbLo, hEo]; rfl
        · rw [hbRo, ← hov, hEo]; rfl
        · rw [hv.1, hEo]
        · rw [hv.2, hEo]
    · rw [hcL, hcR]; exact hcidne
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hcL.symm, hcR.symm⟩
      · exact Or.inr ⟨hcR.symm, hcL.symm⟩
    · rw [hbLp, hbRp]; exact hpos
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpos
      · exact fun h => hpos h.symm
    · intro e he
      apply hbad
      have hgc : ∀ cc : CName, cc.1 ∈ (a, b) :: post → cc.2 ∈ (a, b) :: post → cc.1 ≠ cc.2 → cc ≠ (e0, (a, b)) →
          cc ≠ ((a, b), e0) → GoodName (a, c) (c, b) e0 (σ0 cc) := fun cc h1 h2 h3 h4 h5 =>
        good_swap (a, b) (a, c) (c, b) e0 post hLR cfg.he0 Bn hLB' cfg.hRn cc h1 h2 h3 h4 h5
      have hmemes : ∀ x ∈ post, x ∈ (a, b) :: post := fun x hx => List.mem_cons_of_mem _ hx
      have hsub : ∀ (e1 : Edge) (w : GEv CName), e1 ∈ (a, b) :: post → w ∈ gcode α β ((a, b) :: post) e1 →
          w ∈ gevs α β ((a, b) :: post) := by
        intro e1 w he1 hw
        rw [gevs_eq, List.mem_flatMap]
        exact ⟨e1, he1, hw⟩
      have hstrandGood : ∀ e1 ∈ post, e1 ≠ e0 → ∀ w ∈ gcode α β ((a, b) :: post) e1,
          GoodName (a, c) (c, b) e0 (σ0 w.cid) := by
        intro e1 he1 hne w hw
        obtain ⟨f, hf, hc⟩ := gcode_cid _ _ _ _ w hw
        have hno := no_e0B e1 e0 (a, b) f hne (hfB e1 he1) w.cid hc
        have hw' := hsub e1 w (hmemes e1 he1) hw
        exact hgc w.cid (gevs_cid_mem _ _ _ w hw').1 (gevs_cid_mem _ _ _ w hw').2 (gevs_cid_ne _ _ _ w hw') hno.1 hno.2
      have hACgood : ∀ x ∈ A ++ C, GoodName (a, c) (c, b) e0 x.cid := by
        intro x hx
        obtain ⟨f, hf, hfne, hc⟩ := hmemAC x hx
        have hfix : σ0 x.cid = x.cid := by
          have := congrArg GEv.cid (hfixAC x hx)
          simpa [GEv.rename] using this
        rw [← hfix]
        have he0B : e0 ≠ (a, b) := hfB e0 cfg.he0
        have hfBB := hfB f hf
        refine hgc x.cid ?_ ?_ ?_ ?_ ?_ <;> rcases hc with h | h <;> rw [h] <;>
          simp [cfg.he0, hf, hmemes, hfne, hfne.symm, he0B, hfBB]
      simp only [List.nil_append, List.mem_append] at he
      rcases he with ((he | he) | he) | (he | he)
      · -- the old arc
        rw [hgB', List.mem_map] at he
        obtain ⟨w, hw, rfl⟩ := he
        unfold gcode at hw
        rw [List.mem_map] at hw
        obtain ⟨⟨k, y⟩, hy, rfl⟩ := hw
        obtain ⟨f, hf, hz⟩ := evOn_mem _ _ _ _ _ ((sortPar_perm _).subset hy)
        have hfc := ev1_cid α β (a, b) f _ hz
        have hfpost : f ∈ post := by
          rcases List.mem_cons.1 hf with h | h
          · rw [h] at hz; rw [ev1_self] at hz; simp at hz
          · exact h
        have hfe0 : f ≠ e0 := by
          intro h; rw [h, ev1_none_symm _ _ _ _ hB0] at hz; simp at hz
        have hno1 : (k, y).2.cid ≠ (e0, (a, b)) := by
          rcases hfc with h | h <;> simp only at h <;> rw [h]
          · exact fun h' => hfB e0 cfg.he0 (Prod.mk.inj h').1.symm
          · exact fun h' => hfe0 (Prod.mk.inj h').1
        have hno2 : (k, y).2.cid ≠ ((a, b), e0) := by
          rcases hfc with h | h <;> simp only at h <;> rw [h]
          · exact fun h' => hfe0 (Prod.mk.inj h').2
          · exact fun h' => hfB e0 cfg.he0 (Prod.mk.inj h').2.symm
        have hw' := hsub (a, b) _ List.mem_cons_self (by
          unfold gcode; exact List.mem_map.2 ⟨(k, y), hy, rfl⟩)
        exact hgc _ (gevs_cid_mem _ _ _ _ hw').1 (gevs_cid_mem _ _ _ _ hw').2 (gevs_cid_ne _ _ _ _ hw') hno1 hno2
      · -- the strands before `e0`
        rw [hP1, List.mem_map] at he
        obtain ⟨w, hw, rfl⟩ := he
        rw [List.mem_flatMap] at hw
        obtain ⟨e1, he1, hw⟩ := hw
        exact hstrandGood e1 (hp1 e1 he1) (hn1 e1 he1) w hw
      · -- `A`
        exact hACgood e (List.mem_append_left _ he)
      · -- `C`
        exact hACgood e (List.mem_append_right _ he)
      · -- the strands after `e0`
        rw [hP2, List.mem_map] at he
        obtain ⟨w, hw, rfl⟩ := he
        rw [List.mem_flatMap] at hw
        obtain ⟨e1, he1, hw⟩ := hw
        exact hstrandGood e1 (hp2 e1 he1) (hn2 e1 he1) w hw

  have hsym : ColEq (gevs α β ((a, b) :: post)) ((gevs α β ((a, b) :: post)).map (GEv.rename σ0)) :=
    colEq_renameOn σ0 _ (names_inj_swap α β _ _ _ cfg.hRn)
  have hcolEq : ColEq (gevs α β ((a, b) :: post)) (gevs α β ((a, c) :: (c, b) :: post)) := by
    rcases g2 with hg | hg
    · exact hsym.trans (key EL ER (Or.inl ⟨rfl, rfl⟩) hg).symm
    · exact hsym.trans (key ER EL (Or.inr ⟨rfl, rfl⟩) hg).symm
  exact hcolEq

end a1r
