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

end fx

end Lean42
