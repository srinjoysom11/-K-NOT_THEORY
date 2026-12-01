/-
  Lean42.StepFX -- the elementary step in which two passive chords `e1`, `e2` cross at a point `X` inside the fan triangle
  (DELTA_TO_R.md, section 3, case FX): an R3 move.

  The configuration: `e1` is over `e2` at `X`; both cross `B` and `R` and nothing else of the path; every other strand is
  as in A0.  On each of `e1`, `e2` the crossing with `B` and the crossing `X` are adjacent; after the step the crossing
  with `R` lies on the other side of `X` (`fx_strand`).  On the path the two feet are adjacent and their order is reversed
  (`fx_arc`).  So the renamed old code and the new code differ by exchanging the two events of three pairs: an R3 move,
  whose sign condition is the three-line identity and whose over/under pattern is one of the three legal ones
  (`fx_pattern`).
-/
import Lean42.FXTools

namespace Lean42

section fx
variable {α β : ℚ} {a b c tA tB tC : Pt} {post : List Edge} {e1 e2 : Edge} {x0 : Xing}

/-- the hypotheses of the step FX (the path edge `B` is first in the edge list) -/
structure FXCfg (α β : ℚ) (a b c tA tB tC : Pt) (post : List Edge) (e1 e2 : Edge) (x0 : Xing) : Prop where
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
  he1 : e1 ∈ post
  he2 : e2 ∈ post
  h12 : e1 ≠ e2
  hp1 : PassiveAt α β a b c tA tB tC e1
  hp2 : PassiveAt α β a b c tA tB tC e2
  hL1 : ev1 α β e1 (a, c) = none
  hL2 : ev1 α β e2 (a, c) = none
  hn12 : nonAdj e1 e2 = true
  hx : xing α β e1 e2 = some x0
  hov : x0.eOver = true
  hin : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 e1.1 e1.2 x0.s)
  hstr : ∀ e ∈ post, e ≠ e1 → e ≠ e2 → ev1 α β e (a, c) = none ∧
    ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e)
  hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → ¬ (e = e1 ∧ f = e2) → ¬ (e = e2 ∧ f = e1) →
    NoShared α β a b c e.1 e.2 f.1 f.2
  hvx : ∀ e ∈ post, e ≠ e1 → e ≠ e2 → ∀ r : ℚ, 0 < r → r < 1 → prj α β (lerp3 e.1 e.2 r) ≠ prj α β (lerp3 e1.1 e1.2 x0.s)

theorem swapN_strand (e B R : Edge) (he : e ≠ B) : swapN B R (e, B) = (e, R) ∧ swapN B R (B, e) = (R, e) := by
  simp [swapN, swapE, he]

/-- **The code of a crossing strand.**  `e` crosses `B`, `R` and the partner `f` (at a point of the open triangle); its
    crossings with `B` and `f` are adjacent, and after the step its crossing with `R` is on the other side of the one with
    `f`. -/
theorem fx_strand (hO : Odet α β a b c ≠ 0) (hnd : ((a, b) :: post).Nodup) (hRn : (c, b) ∉ (a, b) :: post)
    (hpd : ParDistinct α β ((a, b) :: post)) (hpd' : ParDistinct α β ((a, c) :: (c, b) :: post))
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ x : Pt, 0 ≤ la α β a b c x → 0 ≤ lb α β a b c x → 0 ≤ lc α β a b c x → InDrawn α β tA tB tC x)
    (e f : Edge) (he : e ∈ post) (hf : f ∈ post) (hp : PassiveAt α β a b c tA tB tC e) (hL : ev1 α β e (a, c) = none)
    (xx : Xing) (hxx : xing α β e f = some xx) (hna : nonAdj e f = true)
    (hin : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 e.1 e.2 xx.s))
    (hNF : ∀ g ∈ post, g ≠ e → g ≠ f → NoShared α β a b c e.1 e.2 g.1 g.2) :
    ∃ (yB yR : Xing) (EB : GEv CName) (A C : List (GEv CName)),
      xing α β e (a, b) = some yB ∧ xing α β e (c, b) = some yR ∧
      ev1 α β e (a, b) = some (yB.s, EB) ∧ EB.cid = (if yB.eOver then (e, (a, b)) else ((a, b), e)) ∧
      EB.over = yB.eOver ∧ EB.pos = yB.pos ∧ yB.s ≠ xx.s ∧
      gcode α β ((a, b) :: post) e =
        A ++ (o2 yB.s EB xx.s (⟨if xx.eOver then (e, f) else (f, e), xx.eOver, xx.pos⟩ : GEv CName)).1 ::
          (o2 yB.s EB xx.s (⟨if xx.eOver then (e, f) else (f, e), xx.eOver, xx.pos⟩ : GEv CName)).2 :: C ∧
      gcode α β ((a, c) :: (c, b) :: post) e =
        A.map (GEv.rename (swapN (a, b) (c, b))) ++
          (o2 yB.s EB xx.s (⟨if xx.eOver then (e, f) else (f, e), xx.eOver, xx.pos⟩ : GEv CName)).2.rename (swapN (a, b) (c, b)) ::
          (o2 yB.s EB xx.s (⟨if xx.eOver then (e, f) else (f, e), xx.eOver, xx.pos⟩ : GEv CName)).1.rename (swapN (a, b) (c, b)) ::
          C.map (GEv.rename (swapN (a, b) (c, b))) ∧
      (∀ x ∈ A ++ C, ∃ g ∈ post, g ≠ f ∧ (x.cid = (e, g) ∨ x.cid = (g, e))) := by
  set ρ := GEv.rename (swapN (a, b) (c, b)) with hρ
  set Xf : GEv CName := ⟨if xx.eOver then (e, f) else (f, e), xx.eOver, xx.pos⟩ with hXf
  obtain ⟨hnB, hnR, hB, hR, hfr⟩ := hp
  obtain ⟨yB, hyB⟩ := Option.isSome_iff_exists.1 hB
  obtain ⟨yR, hyR⟩ := Option.isSome_iff_exists.1 hR
  have hBn : (a, b) ∉ post := (List.nodup_cons.1 hnd).1
  have hfB : ∀ g ∈ post, g ≠ (a, b) := fun g hg h => hBn (h ▸ hg)
  have hRpost : (c, b) ∉ post := fun h => hRn (List.mem_cons_of_mem _ h)
  have hfR : ∀ g ∈ post, g ≠ (c, b) := fun g hg h => hRpost (h ▸ hg)
  have heB := hfB e he
  have hef : e ≠ f := nonAdj_ne hna
  obtain ⟨sw1, sw2⟩ := swapN_strand e (a, b) (c, b) heB
  have hEB := ev1_of_xing α β e (a, b) hnB yB hyB
  obtain ⟨EB', hEB', hER⟩ := two_events (tA := tA) (tB := tB) (tC := tC) hO 0 (by decide) e.1 e.2 yB yR hnB hnR hyB hyR
    hpa hpb hpc hdr hfr (swapN (a, b) (c, b)) sw1 sw2
  have hEB2 : ev1 α β e (a, b) = some (yB.s, EB') := hEB'
  have hEBe : EB' = ⟨if yB.eOver then (e, (a, b)) else ((a, b), e), yB.eOver, yB.pos⟩ := by
    have h1 := hEB2
    rw [hEB] at h1; exact (Prod.mk.inj (Option.some.inj h1)).2.symm
  set EB := EB' with hEBdef
  have hER' : ev1 α β e (c, b) = some (yR.s, ρ EB) := hER
  have hXev : ev1 α β e f = some (xx.s, Xf) := ev1_of_xing α β e f hna xx hxx
  have hρX : ρ Xf = Xf := by
    simp only [hρ, hXf]
    exact rename_fix _ _ e f _ (by cases xx.eOver <;> simp) heB (hfB f hf)
  -- the window: `xx.s` lies between the feet
  have hbt := chord_between hO e.1 e.2 yB yR hyB hyR xx.s hin
  obtain ⟨-, -, rB⟩ := xing_params α β e (a, b) yB hyB
  -- the lists of events
  have hndO := hpd e (List.mem_cons_of_mem _ he)
  have hndN := hpd' e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have eO : evOn α β ((a, b) :: post) e = (yB.s, EB) :: evOn α β post e := by rw [evOn_cons, hEB2]; rfl
  have eN : evOn α β ((a, c) :: (c, b) :: post) e = (yR.s, ρ EB) :: evOn α β post e := by
    rw [evOn_cons, evOn_cons, hL, hER']; rfl
  have hXmem : (xx.s, Xf) ∈ evOn α β post e := by unfold evOn; rw [List.mem_filterMap]; exact ⟨f, hf, hXev⟩
  have hndP : (evOn α β post e).Nodup := by
    have := hndO; rw [eO, List.map_cons] at this
    exact List.Nodup.of_map _ (List.nodup_cons.1 this).2
  set F := (evOn α β post e).erase (xx.s, Xf) with hF
  have hPF : (evOn α β post e).Perm ((xx.s, Xf) :: F) := List.perm_cons_erase hXmem
  have hmemF : ∀ z ∈ F, z ∈ evOn α β post e ∧ z ≠ (xx.s, Xf) := fun z hz =>
    ⟨((List.Nodup.mem_erase_iff hndP).1 hz).2, ((List.Nodup.mem_erase_iff hndP).1 hz).1⟩
  have p1 : (evOn α β ((a, b) :: post) e).Perm (F ++ [(yB.s, EB), (xx.s, Xf)]) := by
    rw [eO]
    refine (List.Perm.cons _ hPF).trans ?_
    exact List.perm_append_comm (l₁ := [_, _]) (l₂ := F)
  have p2 : (evOn α β ((a, c) :: (c, b) :: post) e).Perm (F ++ [(xx.s, Xf), (yR.s, ρ EB)]) := by
    rw [eN]
    refine (List.Perm.cons _ hPF).trans ?_
    exact (List.Perm.swap _ _ _).trans (List.perm_append_comm (l₁ := [_, _]) (l₂ := F))
  have n1 := ((p1.map Prod.fst).nodup_iff).1 hndO
  have n2 := ((p2.map Prod.fst).nodup_iff).1 hndN
  have hFnd : (F.map Prod.fst).Nodup := by rw [List.map_append] at n1; exact (List.nodup_append.1 n1).1
  have hk1 : yB.s ≠ xx.s := by
    rw [List.map_append, List.nodup_append] at n1; have := n1.2.1; simp at this; exact this
  have hk2 : xx.s ≠ yR.s := by
    rw [List.map_append, List.nodup_append] at n2; have := n2.2.1; simp at this; exact this
  -- the other events are outside the window
  have hsep0 : ∀ z ∈ F, (z.1 < yB.s ∧ z.1 < yR.s) ∨ (yB.s < z.1 ∧ yR.s < z.1) := by
    intro z hz
    obtain ⟨hzP, hzX⟩ := hmemF z hz
    obtain ⟨g, hg, hzg⟩ := evOn_mem _ _ _ _ _ hzP
    have hgf : g ≠ f := by intro h; rw [h, hXev] at hzg; exact hzX (Option.some.inj hzg).symm
    obtain ⟨y, hnag, hy, hzs, hz2⟩ := ev1_some_xing _ _ _ _ _ hzg
    have hge : g ≠ e := fun h => nonAdj_ne hnag h.symm
    have hgap := chord_gap (a := a) (b := b) (c := c) hO e.1 e.2 2 0 (by decide) yB yR hyB hyR g y hy (hNF g hg hge hgf)
    rw [← hzs] at hgap
    have hne1 : z.1 ≠ yB.s := by
      rw [List.map_append, List.nodup_append] at n1
      exact n1.2.2 z.1 (List.mem_map_of_mem hz) yB.s (by simp)
    have hne2 : z.1 ≠ yR.s := by
      rw [List.map_append, List.nodup_append] at n2
      exact n2.2.2 z.1 (List.mem_map_of_mem hz) yR.s (by simp)
    exact sep_of_not_between z.1 yB.s yR.s hne1 hne2 hgap
  set N := sortPar [(yB.s, EB), (xx.s, Xf)] with hN
  set N' := sortPar [(xx.s, Xf), (yR.s, ρ EB)] with hN'
  have hNe : N = if yB.s < xx.s then [(yB.s, EB), (xx.s, Xf)] else [(xx.s, Xf), (yB.s, EB)] := by
    split_ifs with h
    · exact sortPar_two_lt _ _ h
    · exact sortPar_two_swap _ _ (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hk1))
  have hN'e : N' = if yB.s < xx.s then [(xx.s, Xf), (yR.s, ρ EB)] else [(yR.s, ρ EB), (xx.s, Xf)] := by
    split_ifs with h
    · apply sortPar_two_lt
      rcases lt_or_ge yB.s yR.s with h' | h'
      · rw [min_eq_left h'.le, max_eq_right h'.le] at hbt; exact hbt.2
      · rw [min_eq_right h', max_eq_left h'] at hbt; linarith [hbt.1, hbt.2]
    · apply sortPar_two_swap
      rcases lt_or_ge yB.s yR.s with h' | h'
      · rw [min_eq_left h'.le, max_eq_right h'.le] at hbt; exact absurd hbt.1 h
      · rw [min_eq_right h', max_eq_left h'] at hbt; exact hbt.1
  have hNss : SS N := sortPar_ss _ (by simp [hk1])
  have hN'ss : SS N' := sortPar_ss _ (by simp [hk2])
  have hsep : ∀ z ∈ F, ((∀ n ∈ N, z.1 < n.1) ∧ (∀ n ∈ N', z.1 < n.1)) ∨
      ((∀ n ∈ N, n.1 < z.1) ∧ (∀ n ∈ N', n.1 < z.1)) := by
    intro z hz
    have hxb : (yB.s < xx.s ∧ xx.s < yR.s) ∨ (yR.s < xx.s ∧ xx.s < yB.s) := by
      rcases lt_or_ge yB.s yR.s with h' | h'
      · rw [min_eq_left h'.le, max_eq_right h'.le] at hbt; exact Or.inl hbt
      · rw [min_eq_right h', max_eq_left h'] at hbt; exact Or.inr hbt
    have mN : ∀ n ∈ N, n.1 = yB.s ∨ n.1 = xx.s := by
      intro n hn; rw [hNe] at hn; split_ifs at hn <;> simp at hn <;> rcases hn with rfl | rfl <;> simp
    have mN' : ∀ n ∈ N', n.1 = xx.s ∨ n.1 = yR.s := by
      intro n hn; rw [hN'e] at hn; split_ifs at hn <;> simp at hn <;> rcases hn with rfl | rfl <;> simp
    rcases hsep0 z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨fun n hn => ?_, fun n hn => ?_⟩
      · rcases mN n hn with h | h <;> rw [h] <;> rcases hxb with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> linarith
      · rcases mN' n hn with h | h <;> rw [h] <;> rcases hxb with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> linarith
    · right
      refine ⟨fun n hn => ?_, fun n hn => ?_⟩
      · rcases mN n hn with h | h <;> rw [h] <;> rcases hxb with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> linarith
      · rcases mN' n hn with h | h <;> rw [h] <;> rcases hxb with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> linarith
  obtain ⟨A0, C0, hAC, g1, g2⟩ := gap F N N' hFnd hNss hN'ss hsep
  -- the names of the other events are fixed by the renaming
  have hcid : ∀ x ∈ A0.map Prod.snd ++ C0.map Prod.snd, ∃ g ∈ post, g ≠ f ∧ (x.cid = (e, g) ∨ x.cid = (g, e)) := by
    intro x hx
    rw [← List.map_append, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨hwP, hwX⟩ := hmemF w (hAC w hw)
    obtain ⟨g, hg, hwg⟩ := evOn_mem _ _ _ _ _ hwP
    have hgf : g ≠ f := by intro h; rw [h, hXev] at hwg; exact hwX (Option.some.inj hwg).symm
    exact ⟨g, hg, hgf, ev1_cid _ _ _ _ _ hwg⟩
  have hfix : ∀ l : List (GEv CName), (∀ x ∈ l, ∃ g ∈ post, g ≠ f ∧ (x.cid = (e, g) ∨ x.cid = (g, e))) → l.map ρ = l := by
    intro l hl
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    obtain ⟨g, hg, -, hc⟩ := hl x hx
    exact rename_fix _ _ e g x hc heB (hfB g hg)
  refine ⟨yB, yR, EB, A0.map Prod.snd, C0.map Prod.snd, hyB, hyR, hEB2, by rw [hEBe], by rw [hEBe], by rw [hEBe], hk1,
    ?_, ?_, hcid⟩
  · unfold gcode
    rw [sortPar_eq_of_perm (p1.trans (List.Perm.append_left _ (sortPar_perm _).symm)) hndO, g1, hNe]
    unfold o2
    split_ifs <;> simp
  · unfold gcode
    rw [sortPar_eq_of_perm (p2.trans (List.Perm.append_left _ (sortPar_perm _).symm)) hndN, g2, hN'e,
      hfix _ (fun x hx => hcid x (List.mem_append_left _ hx)), hfix _ (fun x hx => hcid x (List.mem_append_right _ hx))]
    unfold o2
    split_ifs <;> simp [hρX]

/-- the map from the events on the old side to the events on the new path (as in A0, shifted onto `R`) -/
def PhiFX (α β : ℚ) (a b c : Pt) (z : ℚ × GEv CName) : ℚ × GEv CName :=
  (kR α β (c, b) (oth (a, b) z.2.cid) + 1, z.2.rename (swapN (a, b) (c, b)))

/-- the strands of the step FX, seen from the path -/
theorem fx_cls (cfg : FXCfg α β a b c tA tB tC post e1 e2 x0) (e : Edge) (he : e ∈ post) :
    (ev1 α β (a, b) e = none ∧ ev1 α β (a, c) e = none ∧ ev1 α β (c, b) e = none) ∨
    (∃ (xB xR : Xing) (E : GEv CName), xing α β e (a, b) = some xB ∧ xing α β e (c, b) = some xR ∧
      ev1 α β (a, b) e = some (xB.t, E) ∧ ev1 α β (c, b) e = some (xR.t, E.rename (swapN (a, b) (c, b))) ∧
      ev1 α β (a, c) e = none ∧ kR α β (c, b) e = xR.t ∧ (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e)) ∧
      PassiveAt α β a b c tA tB tC e) := by
  have hpass : PassiveAt α β a b c tA tB tC e → ev1 α β e (a, c) = none →
      ((ev1 α β (a, b) e = none ∧ ev1 α β (a, c) e = none ∧ ev1 α β (c, b) e = none) ∨
      (∃ (xB xR : Xing) (E : GEv CName), xing α β e (a, b) = some xB ∧ xing α β e (c, b) = some xR ∧
        ev1 α β (a, b) e = some (xB.t, E) ∧ ev1 α β (c, b) e = some (xR.t, E.rename (swapN (a, b) (c, b))) ∧
        ev1 α β (a, c) e = none ∧ kR α β (c, b) e = xR.t ∧ (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e)) ∧
        PassiveAt α β a b c tA tB tC e)) := fun hp hL => by
    obtain ⟨xB, xR, E', hxB, hxR, hB, hR, y, hy, hys⟩ := passive_arc cfg.hO e cfg.hpa cfg.hpb cfg.hpc cfg.hdr hp
    have hy' : xing α β (c, b) e = some y := hy
    exact Or.inr ⟨xB, xR, E', hxB, hxR, hB, hR, ev1_none_symm _ _ _ _ hL, by simp [kR, hy', hys],
      (ev1_cid α β (a, b) e _ hB).symm, hp⟩
  by_cases h1 : e = e1
  · subst h1; exact hpass cfg.hp1 cfg.hL1
  by_cases h2 : e = e2
  · subst h2; exact hpass cfg.hp2 cfg.hL2
  obtain ⟨hL, hcase⟩ := cfg.hstr e he h1 h2
  rcases hcase with ⟨n1, n2⟩ | hp
  · exact Or.inl ⟨ev1_none_symm _ _ _ _ n1, ev1_none_symm _ _ _ _ hL, ev1_none_symm _ _ _ _ n2⟩
  · exact hpass hp hL

theorem o2_fst_snd {γ δ : Type} (k1 k2 : ℚ) (u v : γ × δ) :
    (o2 k1 u k2 v).1.2 = (o2 k1 u.2 k2 v.2).1 ∧ (o2 k1 u k2 v).2.2 = (o2 k1 u.2 k2 v.2).2 := by
  unfold o2; split_ifs <;> simp

/-- **The arc of the step FX.** -/
theorem fx_arc (cfg : FXCfg α β a b c tA tB tC post e1 e2 x0) :
    ∃ (y1 y2 : Xing) (E1 E2 : GEv CName) (A C : List (GEv CName)),
      xing α β e1 (a, b) = some y1 ∧ xing α β e2 (a, b) = some y2 ∧
      ev1 α β (a, b) e1 = some (y1.t, E1) ∧ ev1 α β (a, b) e2 = some (y2.t, E2) ∧ y1.t ≠ y2.t ∧
      gcode α β ((a, b) :: post) (a, b) = A ++ (o2 y1.t E1 y2.t E2).1 :: (o2 y1.t E1 y2.t E2).2 :: C ∧
      gcode α β ((a, c) :: (c, b) :: post) (a, c) ++ gcode α β ((a, c) :: (c, b) :: post) (c, b) =
        A.map (GEv.rename (swapN (a, b) (c, b))) ++ (o2 y1.t E1 y2.t E2).2.rename (swapN (a, b) (c, b)) ::
          (o2 y1.t E1 y2.t E2).1.rename (swapN (a, b) (c, b)) :: C.map (GEv.rename (swapN (a, b) (c, b))) ∧
      (∀ x ∈ A ++ C, ∃ γ ∈ post, γ ≠ e1 ∧ γ ≠ e2 ∧ (x.cid = (γ, (a, b)) ∨ x.cid = ((a, b), γ))) := by
  set ρ := GEv.rename (swapN (a, b) (c, b)) with hρ
  set Φ := PhiFX α β a b c with hΦ
  have hBn : (a, b) ∉ post := (List.nodup_cons.1 cfg.hnd).1
  have hfB : ∀ g ∈ post, g ≠ (a, b) := fun g hg h => hBn (h ▸ hg)
  have hRpost : (c, b) ∉ post := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  have hfR : ∀ g ∈ post, g ≠ (c, b) := fun g hg h => hRpost (h ▸ hg)
  have hpostnd : post.Nodup := (List.nodup_cons.1 cfg.hnd).2
  -- the data of the two crossing chords
  have hB1s : (ev1 α β (a, b) e1).isSome := by
    obtain ⟨xB, -, E', -, -, hB', -⟩ := passive_arc cfg.hO e1 cfg.hpa cfg.hpb cfg.hpc cfg.hdr cfg.hp1
    rw [hB']; rfl
  have hB2s : (ev1 α β (a, b) e2).isSome := by
    obtain ⟨xB, -, E', -, -, hB', -⟩ := passive_arc cfg.hO e2 cfg.hpa cfg.hpb cfg.hpc cfg.hdr cfg.hp2
    rw [hB']; rfl
  obtain ⟨y1, w1, E1, hy1, hw1, hB1, hR1, -, hk1, hc1, -⟩ : ∃ (xB xR : Xing) (E : GEv CName),
      xing α β e1 (a, b) = some xB ∧ xing α β e1 (c, b) = some xR ∧
      ev1 α β (a, b) e1 = some (xB.t, E) ∧ ev1 α β (c, b) e1 = some (xR.t, E.rename (swapN (a, b) (c, b))) ∧
      ev1 α β (a, c) e1 = none ∧ kR α β (c, b) e1 = xR.t ∧ (E.cid = (e1, (a, b)) ∨ E.cid = ((a, b), e1)) ∧
      PassiveAt α β a b c tA tB tC e1 := by
    rcases fx_cls cfg e1 cfg.he1 with h | h
    · rw [h.1] at hB1s; simp at hB1s
    · exact h
  obtain ⟨y2, w2, E2, hy2, hw2, hB2, hR2, -, hk2, hc2, -⟩ : ∃ (xB xR : Xing) (E : GEv CName),
      xing α β e2 (a, b) = some xB ∧ xing α β e2 (c, b) = some xR ∧
      ev1 α β (a, b) e2 = some (xB.t, E) ∧ ev1 α β (c, b) e2 = some (xR.t, E.rename (swapN (a, b) (c, b))) ∧
      ev1 α β (a, c) e2 = none ∧ kR α β (c, b) e2 = xR.t ∧ (E.cid = (e2, (a, b)) ∨ E.cid = ((a, b), e2)) ∧
      PassiveAt α β a b c tA tB tC e2 := by
    rcases fx_cls cfg e2 cfg.he2 with h | h
    · rw [h.1] at hB2s; simp at hB2s
    · exact h
  have hndB := cfg.hpd (a, b) List.mem_cons_self
  have hndR := cfg.hpd' (c, b) (List.mem_cons_of_mem _ List.mem_cons_self)
  set U := evOn α β ((a, b) :: post) (a, b) with hU
  have hUeq : U = evOn α β post (a, b) := by rw [hU, evOn_cons, ev1_self]; rfl
  have hmemU : ∀ g ∈ post, ∀ w, ev1 α β (a, b) g = some w → w ∈ U := by
    intro g hg w hw; rw [hUeq]; unfold evOn; rw [List.mem_filterMap]; exact ⟨g, hg, hw⟩
  have hRmem : ∀ g ∈ post, ∀ w, ev1 α β (c, b) g = some w → w ∈ evOn α β ((a, c) :: (c, b) :: post) (c, b) := by
    intro g hg w hw
    have := evOn_new α β [] post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)
    simp only [List.nil_append] at this
    rw [this]
    unfold evOn; rw [List.mem_filterMap]; exact ⟨g, hg, hw⟩
  set P1 : ℚ × GEv CName := (y1.t, E1) with hP1
  set P2 : ℚ × GEv CName := (y2.t, E2) with hP2
  have hP1U := hmemU e1 cfg.he1 P1 hB1
  have hP2U := hmemU e2 cfg.he2 P2 hB2
  have hUnd : U.Nodup := List.Nodup.of_map _ hndB
  have hP12 : P1 ≠ P2 := by
    intro h
    have := congrArg (fun w : ℚ × GEv CName => w.2.cid) h
    simp only [hP1, hP2] at this
    exact cfg.h12 (cid_eq_strand (a, b) e1 e2 (hfB e1 cfg.he1) (hfB e2 cfg.he2) _ _ hc1 hc2 this)
  have hkey : y1.t ≠ y2.t := by
    intro h; exact hP12 (keys_inj _ hndB _ _ hP1U hP2U h)
  -- the source of an event on the old side
  have hsrc : ∀ z ∈ U, ∃ γ ∈ post, ∃ (xB xR : Xing) (E : GEv CName), xing α β γ (a, b) = some xB ∧
      xing α β γ (c, b) = some xR ∧ z = (xB.t, E) ∧ ev1 α β (a, b) γ = some z ∧
      ev1 α β (c, b) γ = some (xR.t, ρ E) ∧ (Φ z).1 = xR.t + 1 ∧ (E.cid = (γ, (a, b)) ∨ E.cid = ((a, b), γ)) := by
    intro z hz
    rw [hUeq] at hz
    obtain ⟨γ, hγ, hzγ⟩ := evOn_mem _ _ _ _ _ hz
    rcases fx_cls cfg γ hγ with ⟨n1, -, -⟩ | ⟨xB, xR, E, hxB, hxR, hB, hR, -, hk, hc, -⟩
    · rw [n1] at hzγ; simp at hzγ
    · rw [hB] at hzγ
      have hz' := (Option.some.inj hzγ).symm
      refine ⟨γ, hγ, xB, xR, E, hxB, hxR, hz', by rw [hB, hz'], hR, ?_, hc⟩
      rw [hz', hΦ]; unfold PhiFX
      simp only [oth_eq _ γ (hfB γ hγ) _ hc.symm, hk]
  have hRne : ∀ γ ∈ post, ∀ γ' ∈ post, γ ≠ γ' → ∀ (k k' : ℚ) (E E' : GEv CName),
      ev1 α β (c, b) γ = some (k, ρ E) → ev1 α β (c, b) γ' = some (k', ρ E') →
      (E.cid = (γ, (a, b)) ∨ E.cid = ((a, b), γ)) → (E'.cid = (γ', (a, b)) ∨ E'.cid = ((a, b), γ')) → k ≠ k' := by
    intro γ hγ γ' hγ' hne k k' E E' h h' hc hc' hk
    have := keys_inj _ hndR _ _ (hRmem γ hγ _ h) (hRmem γ' hγ' _ h') hk
    have hE : ρ E = ρ E' := by simpa using congrArg Prod.snd this
    have hcid := congrArg GEv.cid hE
    simp only [hρ, GEv.rename] at hcid
    exact hne (rename_cid_inj (a, b) (c, b) γ γ' (hfB γ hγ) (hfB γ' hγ') (hfR γ hγ) (hfR γ' hγ') _ _
      (hc.imp id id |>.symm) (hc'.symm) hcid)
  -- the crossing point
  have hpt := xing_point α β e1 e2 x0 cfg.hx
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have hin2 : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 e2.1 e2.2 x0.t) := by
    intro k; rw [← cd_prj k _ _ hpt]; exact cfg.hin k
  obtain ⟨-, -, hxs⟩ := xing_params α β e1 e2 x0 cfg.hx
  -- the feet of the crossing chords are adjacent on `B`
  set F := (U.erase P1).erase P2 with hF
  have hP2e : P2 ∈ U.erase P1 := (List.Nodup.mem_erase_iff hUnd).2 ⟨Ne.symm hP12, hP2U⟩
  have hpU : U.Perm (F ++ [P1, P2]) := by
    refine (List.perm_cons_erase hP1U).trans ?_
    refine (List.Perm.cons _ (List.perm_cons_erase hP2e)).trans ?_
    exact List.perm_append_comm (l₁ := [_, _]) (l₂ := F)
  have hmemF : ∀ z ∈ F, z ∈ U ∧ z ≠ P1 ∧ z ≠ P2 := by
    intro z hz
    have hnd1 : (U.erase P1).Nodup := hUnd.erase _
    obtain ⟨h1, h2⟩ := (List.Nodup.mem_erase_iff hnd1).1 hz
    obtain ⟨h3, h4⟩ := (List.Nodup.mem_erase_iff hUnd).1 h2
    exact ⟨h4, h3, h1⟩
  have n1 := ((hpU.map Prod.fst).nodup_iff).1 hndB
  have hFnd : (F.map Prod.fst).Nodup := by rw [List.map_append] at n1; exact (List.nodup_append.1 n1).1
  have hsep0 : ∀ z ∈ F, (z.1 < y1.t ∧ z.1 < y2.t) ∨ (y1.t < z.1 ∧ y2.t < z.1) := by
    intro z hz
    obtain ⟨hzU, hz1, hz2⟩ := hmemF z hz
    obtain ⟨γ, hγ, xB, xR, E, hxB, hxR, rfl, hBγ, -, -, -⟩ := hsrc z hzU
    have hγ1 : γ ≠ e1 := by rintro rfl; rw [hB1] at hBγ; exact hz1 (Option.some.inj hBγ).symm
    have hγ2 : γ ≠ e2 := by rintro rfl; rw [hB2] at hBγ; exact hz2 (Option.some.inj hBγ).symm
    have hne1 : xB.t ≠ y1.t := fun h => hz1 (keys_inj _ hndB _ _ hzU hP1U h)
    have hne2 : xB.t ≠ y2.t := fun h => hz2 (keys_inj _ hndB _ _ hzU hP2U h)
    have hnb : ¬ ((y1.t - xB.t) * (y2.t - xB.t) < 0) := by
      intro hlt
      refine pieces_contra cfg.hO γ.1 γ.2 xB xR hxB hxR 2 e1.1 e1.2 y1 hy1 x0.s ⟨hxs.1.le, hxs.2.1.le⟩ 2 e2.1 e2.2 y2 hy2
        x0.t ⟨hxs.2.2.1.le, hxs.2.2.2.le⟩ (lerp3 e1.1 e1.2 x0.s) rfl hpt.symm cfg.hin
        (cfg.hNF γ hγ e1 cfg.he1 hγ1 (fun h => hγ1 h.1) (fun h => hγ2 h.1))
        (cfg.hNF γ hγ e2 cfg.he2 hγ2 (fun h => hγ1 h.1) (fun h => hγ2 h.1))
        (cfg.hvx γ hγ hγ1 hγ2) ?_
      rw [lineF_B cfg.hO _ _ _ _ y1 hy1, lineF_B cfg.hO _ _ _ _ y2 hy2]
      obtain ⟨-, -, -, -, rR⟩ := xing_R_data cfg.hO γ.1 γ.2 xR hxR
      have h1 : 0 < (1 - xR.t) ^ 2 := pow_pos (by linarith [rR.2.2.2]) 2
      have : -(1 - xR.t) * (y1.t - xB.t) * (-(1 - xR.t) * (y2.t - xB.t)) =
          (1 - xR.t) ^ 2 * ((y1.t - xB.t) * (y2.t - xB.t)) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg h1 hlt
    simp only
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hnb
    · exact absurd (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hnb
    · exact Or.inr ⟨h1, h2⟩
  set N := sortPar [P1, P2] with hN
  have hNe : N = [(o2 y1.t P1 y2.t P2).1, (o2 y1.t P1 y2.t P2).2] := by
    unfold o2; split_ifs with h
    · exact sortPar_two_lt _ _ h
    · exact sortPar_two_swap _ _ (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hkey))
  have hNss : SS N := sortPar_ss _ (by simp [hP1, hP2, hkey])
  have hsep : ∀ z ∈ F, ((∀ n ∈ N, z.1 < n.1) ∧ (∀ n ∈ ([] : List (ℚ × GEv CName)), z.1 < n.1)) ∨
      ((∀ n ∈ N, n.1 < z.1) ∧ (∀ n ∈ ([] : List (ℚ × GEv CName)), n.1 < z.1)) := by
    intro z hz
    have mN : ∀ n ∈ N, n.1 = y1.t ∨ n.1 = y2.t := by
      intro n hn; rw [hNe] at hn; unfold o2 at hn; split_ifs at hn <;> simp at hn <;> rcases hn with rfl | rfl <;> simp [hP1, hP2]
    rcases hsep0 z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨fun n hn => ?_, by simp⟩
      rcases mN n hn with h | h <;> rw [h] <;> assumption
    · right; refine ⟨fun n hn => ?_, by simp⟩
      rcases mN n hn with h | h <;> rw [h] <;> assumption
  obtain ⟨A0, C0, hAC, g1, -⟩ := gap F N [] hFnd hNss (by simp [SS]) hsep
  have hsort : sortPar U = A0 ++ (o2 y1.t P1 y2.t P2).1 :: (o2 y1.t P1 y2.t P2).2 :: C0 := by
    rw [sortPar_eq_of_perm (hpU.trans (List.Perm.append_left _ (sortPar_perm _).symm)) hndB, g1, hNe]; simp
  -- the map is increasing except on the pair, which it reverses
  have hw12 : w1.t ≠ w2.t := hRne e1 cfg.he1 e2 cfg.he2 cfg.h12 _ _ _ _ hR1 hR2 hc1 hc2
  have hopp := cross_orders cfg.hO e1.1 e1.2 e2.1 e2.2 y1 w1 y2 w2 hy1 hw1 hy2 hw2 x0.s x0.t hpt hin2
  have hΦ1 : (Φ P1).1 = w1.t + 1 := by
    simp only [hΦ, PhiFX, hP1, oth_eq _ e1 (hfB e1 cfg.he1) _ hc1.symm, hk1]
  have hΦ2 : (Φ P2).1 = w2.t + 1 := by
    simp only [hΦ, PhiFX, hP2, oth_eq _ e2 (hfB e2 cfg.he2) _ hc2.symm, hk2]
  have hqp : (Φ (o2 y1.t P1 y2.t P2).2).1 < (Φ (o2 y1.t P1 y2.t P2).1).1 := by
    unfold o2; split_ifs with h
    · simp only; rw [hΦ1, hΦ2]
      rcases lt_or_gt_of_ne hw12 with h' | h'
      · exact absurd (mul_pos (by linarith) (by linarith)) hopp
      · linarith
    · simp only; rw [hΦ1, hΦ2]
      have h0 : y2.t < y1.t := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hkey)
      rcases lt_or_gt_of_ne hw12 with h' | h'
      · linarith
      · exact absurd (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hopp
  have hmono : ∀ x ∈ U, ∀ y ∈ U, x.1 < y.1 → ¬ (x = (o2 y1.t P1 y2.t P2).1 ∧ y = (o2 y1.t P1 y2.t P2).2) →
      (Φ x).1 < (Φ y).1 := by
    intro x hx y hy hxy hnot
    obtain ⟨γ, hγ, xB, xR, E, hxB, hxR, rfl, hBγ, hRγ, hΦx, hcx⟩ := hsrc x hx
    obtain ⟨γ', hγ', xB', xR', E', hxB', hxR', rfl, hBγ', hRγ', hΦy, hcy⟩ := hsrc y hy
    rw [hΦx, hΦy]
    have hgg : γ ≠ γ' := by
      rintro rfl; rw [hxB] at hxB'; rw [Option.some.inj hxB'] at hxy; exact lt_irrefl _ hxy
    -- the pair of crossing chords is excluded
    have hpair : ¬ ((γ = e1 ∧ γ' = e2) ∨ (γ = e2 ∧ γ' = e1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [hB1] at hBγ; rw [hB2] at hBγ'
        apply hnot
        have ex : (xB.t, E) = P1 := (Option.some.inj hBγ).symm
        have ey : (xB'.t, E') = P2 := (Option.some.inj hBγ').symm
        have : y1.t < y2.t := by
          have k1 := congrArg Prod.fst ex; have k2 := congrArg Prod.fst ey
          simp only [hP1, hP2] at k1 k2; rw [← k1, ← k2]; exact hxy
        unfold o2; rw [if_pos this]; exact ⟨ex, ey⟩
      · rw [hB2] at hBγ; rw [hB1] at hBγ'
        apply hnot
        have ex : (xB.t, E) = P2 := (Option.some.inj hBγ).symm
        have ey : (xB'.t, E') = P1 := (Option.some.inj hBγ').symm
        have : ¬ y1.t < y2.t := by
          have k1 := congrArg Prod.fst ex; have k2 := congrArg Prod.fst ey
          simp only [hP1, hP2] at k1 k2; rw [← k1, ← k2]; exact not_lt.2 hxy.le
        unfold o2; rw [if_neg this]; exact ⟨ex, ey⟩
    have hne := hRne γ hγ γ' hγ' hgg _ _ _ _ hRγ hRγ' hcx hcy
    have := passive_order cfg.hO γ.1 γ.2 γ'.1 γ'.2 xB xR xB' xR' hxB hxR hxB' hxR'
      (cfg.hNF γ hγ γ' hγ' hgg (fun h => hpair (Or.inl h)) (fun h => hpair (Or.inr h))) hne hxy
    linarith
  have h := arc_swap α β [] post (a, b) (a, c) (c, b) (nonAdj_LR a b c) (nonAdj_RL a b c) Φ ρ
    (fun z => rfl) ?_ A0 C0 _ _ hsort hmono hqp hndB (cfg.hpd' (a, c) List.mem_cons_self) hndR ?_ ?_
  · refine ⟨y1, y2, E1, E2, A0.map Prod.snd, C0.map Prod.snd, hy1, hy2, hB1, hB2, hkey, ?_, ?_, ?_⟩
    · unfold gcode
      show (sortPar U).map Prod.snd = _
      rw [hsort]
      have := o2_fst_snd y1.t y2.t P1 P2
      simp only [List.map_append, List.map_cons]
      rw [this.1, this.2]
    · have := o2_fst_snd y1.t y2.t P1 P2
      rw [this.1, this.2] at h
      simpa using h
    · intro x hx
      rw [← List.map_append, List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨hwU, hnw1, hnw2⟩ := hmemF w (hAC w hw)
      obtain ⟨γ, hγ, xB, xR, E, hxB, -, rfl, hBγ, -, -, hc⟩ := hsrc w hwU
      have hγ1 : γ ≠ e1 := fun h => by rw [h, hB1] at hBγ; exact hnw1 (Option.some.inj hBγ).symm
      have hγ2 : γ ≠ e2 := fun h => by rw [h, hB2] at hBγ; exact hnw2 (Option.some.inj hBγ).symm
      exact ⟨γ, hγ, hγ1, hγ2, hc⟩
  · intro e he
    rcases fx_cls cfg e he with ⟨n1, n2, n3⟩ | ⟨xB, xR, E, -, -, hB, hR, hL, hk, hc, -⟩
    · simp [n1, n2, n3]
    · rw [hB, hR, hL]
      simp only [Option.toList_some, Option.toList_none, List.map_cons, List.map_nil, List.nil_append, shift1]
      simp only [hΦ, PhiFX, oth_eq _ e (hfB e he) _ hc.symm, hk]
  · intro z hz
    rw [evOn_new _ _ [] post (a, c) (c, b) (a, c) (ev1_self _ _ _) (ev1_adj' _ _ _ _ (nonAdj_LR a b c))] at hz
    obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hz
    rcases fx_cls cfg f hf with ⟨-, n2, -⟩ | ⟨-, -, -, -, -, -, -, hL, -, -, -⟩
    · rw [n2] at h; simp at h
    · rw [hL] at h; simp at h
  · intro z hz
    rw [evOn_new _ _ [] post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)] at hz
    obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hz
    obtain ⟨xx, -, hxx, hz1, -⟩ := ev1_some_xing _ _ _ _ _ h
    rw [hz1]
    exact (xing_params α β (c, b) f xx hxx).2.2.1

end fx

end Lean42
