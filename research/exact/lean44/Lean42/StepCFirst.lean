/-
  Lean42.StepCFirst -- the first step of the fan, `a' = a`: the corner strand `g = (p, a)` that arrives at the corner `a`
  from inside the fan triangle crosses the new side `R` (DELTA_TO_R.md, section 3, case C-first).  The new path has one new
  crossing with `g`, the last event of `g` and the first event of `R`: an R1 move (an insertion).
-/
import Lean42.StepA1r

namespace Lean42

section cfirst
variable {α β : ℚ} {a b c tA tB tC : Pt} {post1 : List Edge}

theorem sortPar_snoc_max (F : List (ℚ × GEv CName)) (x : ℚ × GEv CName) (hF : (F.map Prod.fst).Nodup)
    (hlt : ∀ z ∈ F, z.1 < x.1) : sortPar (F ++ [x]) = sortPar F ++ [x] := by
  rw [sortPar_append_lt F [x] hF (by simp) (by simpa using hlt)]
  congr 1
  exact sortPar_eq_of_SS_perm (by simp [SS]) (List.Perm.refl _)

/-- the corner strand and the other data of the step C-first; the path edge `B` is first in the edge list -/
structure CFirstCfg (α β : ℚ) (a b c tA tB tC : Pt) (post1 : List Edge) (g : Edge) : Prop where
  hO : Odet α β a b c ≠ 0
  hnd : ((a, b) :: (post1 ++ [g])).Nodup
  hRn : (c, b) ∉ (a, b) :: (post1 ++ [g])
  hLn : (a, c) ∉ post1 ++ [g]
  hpd : ParDistinct α β ((a, b) :: (post1 ++ [g]))
  hpd' : ParDistinct α β ((a, c) :: (c, b) :: (post1 ++ [g]))
  hpa : hgt α β tA tB tC a = 0
  hpb : hgt α β tA tB tC b = 0
  hpc : hgt α β tA tB tC c = 0
  hdr : ∀ x : Pt, 0 ≤ la α β a b c x → 0 ≤ lb α β a b c x → 0 ≤ lc α β a b c x → InDrawn α β tA tB tC x
  hg2 : g.2 = a
  hgR : nonAdj g (c, b) = true ∧ (xing α β g (c, b)).isSome = true
  hgB : ev1 α β g (a, b) = none
  hgL : ev1 α β g (a, c) = none
  hgfr : FreeOpen α β tA tB tC g.1 g.2
  hstr : ∀ e ∈ post1, ev1 α β e (a, c) = none ∧
    ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e)
  hNF : ∀ e ∈ post1 ++ [g], ∀ f ∈ post1 ++ [g], e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2

/-- points of the corner strand between its foot on `R` and the corner are in the open triangle -/
theorem corner_open (hO : Odet α β a b c ≠ 0) (u v : Pt) (hv : v = a) (xR : Xing)
    (hR : xing α β (u, v) (c, b) = some xR) (r : ℚ) (hr1 : xR.s < r) (hr2 : r < 1) :
    0 < la α β a b c (lerp3 u v r) ∧ 0 < lb α β a b c (lerp3 u v r) ∧ 0 < lc α β a b c (lerp3 u v r) := by
  obtain ⟨sR, tR, cR, aR, rR⟩ := xing_R_data hO u v xR hR
  have hlbv : lb α β a b c v = 0 := by rw [hv]; exact lb_a
  have hlcv : lc α β a b c v = 0 := by rw [hv]; exact lc_a
  have hlav : la α β a b c v = 1 := by rw [hv]; exact la_a
  have lbR : lb α β a b c u + xR.s * (lb α β a b c v - lb α β a b c u) = xR.t := by rw [← lb_lerp, ← tR]
  have lcR : lc α β a b c u + xR.s * (lc α β a b c v - lc α β a b c u) = 1 - xR.t := by rw [← lc_lerp]; exact cR
  have laR : la α β a b c u + xR.s * (la α β a b c v - la α β a b c u) = 0 := by rw [← la_lerp]; exact aR
  set θ := (r - xR.s) / (1 - xR.s) with hθ
  have h1s : 0 < 1 - xR.s := by linarith [rR.2.1]
  have hθ0 : 0 < θ := div_pos (by linarith) h1s
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one h1s]; linarith
  have hrθ : r = (1 - θ) * xR.s + θ * 1 := by rw [hθ]; field_simp; ring
  rw [hlbv] at lbR; rw [hlcv] at lcR; rw [hlav] at laR
  refine ⟨?_, ?_, ?_⟩
  · rw [la_lerp, hrθ, hlav]; nlinarith
  · rw [lb_lerp, hrθ, hlbv]
    have : lb α β a b c u + ((1 - θ) * xR.s + θ * 1) * (0 - lb α β a b c u) = (1 - θ) * xR.t := by
      linear_combination (1 - θ) * lbR
    rw [this]; exact mul_pos (by linarith) rR.2.2.1
  · rw [lc_lerp, hrθ, hlcv]
    have : lc α β a b c u + ((1 - θ) * xR.s + θ * 1) * (0 - lc α β a b c u) = (1 - θ) * (1 - xR.t) := by
      linear_combination (1 - θ) * lcR
    rw [this]; exact mul_pos (by linarith) (by linarith [rR.2.2.2])

/-- **The code of the corner strand:** one new last event. -/
theorem cfirst_g {g : Edge} (cfg : CFirstCfg α β a b c tA tB tC post1 g) :
    ∃ (xR : Xing) (ER bg : GEv CName) (gF : List (GEv CName)),
      xing α β g (c, b) = some xR ∧ ev1 α β g (c, b) = some (xR.s, ER) ∧ ev1 α β (c, b) g = some (xR.t, bg) ∧
      bg.cid = ER.cid ∧ bg.over = !ER.over ∧ (ER.cid = (g, (c, b)) ∨ ER.cid = ((c, b), g)) ∧
      gcode α β ((a, b) :: (post1 ++ [g])) g = gF ∧
      gcode α β ((a, c) :: (c, b) :: (post1 ++ [g])) g = gF ++ [ER] ∧
      (∀ x ∈ gF, ∃ f ∈ post1, x.cid = (g, f) ∨ x.cid = (f, g)) := by
  obtain ⟨hna, hR⟩ := cfg.hgR
  obtain ⟨xR, hxR⟩ := Option.isSome_iff_exists.1 hR
  have hRpost : (c, b) ∉ post1 ++ [g] := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  have hgR' : g ≠ (c, b) := nonAdj_ne hna
  have hEv := ev1_of_xing α β g (c, b) hna xR hxR
  obtain ⟨hbg, -⟩ := arc_event (tA := tA) (tB := tB) (tC := tC) cfg.hO 0 g cfg.hpa cfg.hpb cfg.hpc cfg.hdr hna xR hxR cfg.hgfr
  set ER : GEv CName := ⟨if xR.eOver then (g, (c, b)) else ((c, b), g), xR.eOver, xR.pos⟩ with hERdef
  have hmem : g ∈ (a, c) :: (c, b) :: (post1 ++ [g]) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
  have hnd2 := cfg.hpd' g hmem
  set F := evOn α β (post1 ++ [g]) g with hF
  have hevs : evOn α β ((a, c) :: (c, b) :: (post1 ++ [g])) g = [(xR.s, ER)] ++ F := by
    rw [evOn_cons, evOn_cons, cfg.hgL, hEv]; simp [hF]
  have hevo : evOn α β ((a, b) :: (post1 ++ [g])) g = F := by
    rw [evOn_cons, cfg.hgB]; simp [hF]
  have hERmem : (xR.s, ER) ∈ evOn α β ((a, c) :: (c, b) :: (post1 ++ [g])) g := by rw [hevs]; simp
  have hFlt : ∀ z ∈ F, z.1 < xR.s := by
    intro z hz
    obtain ⟨f, hf, hzf⟩ := evOn_mem _ _ _ _ _ hz
    obtain ⟨x, hnaf, hx, hzs, hz2⟩ := ev1_some_xing _ _ _ _ _ hzf
    have hef : g ≠ f := nonAdj_ne hnaf
    have hf1 : f ∈ post1 := by
      rcases List.mem_append.1 hf with h | h
      · exact h
      · exact absurd (List.mem_singleton.1 h).symm hef
    have hzmem : z ∈ evOn α β ((a, c) :: (c, b) :: (post1 ++ [g])) g := by rw [hevs]; simp [hz]
    have hne : z.1 ≠ xR.s := by
      intro h
      have h0 := keys_inj _ hnd2 z (xR.s, ER) hzmem hERmem h
      have hz2' : z.2 = ER := by rw [h0]
      rw [hz2] at hz2'
      have hcid := congrArg GEv.cid hz2'
      have hfn : f = (c, b) ∨ g = (c, b) := by
        refine name_clash g f _ x.eOver _ ?_ hcid
        simp only [hERdef]; cases xR.eOver <;> simp
      rcases hfn with h | h
      · exact hRpost (h ▸ List.mem_append_left _ hf1)
      · exact hgR' h
    by_contra hcon; push_neg at hcon
    have hlt : xR.s < z.1 := lt_of_le_of_ne hcon (Ne.symm hne)
    have hx1 := (xing_params α β g f x hx).2.2
    have hopen := corner_open cfg.hO g.1 g.2 cfg.hg2 xR hxR z.1 hlt (by rw [hzs]; exact hx1.2.1)
    have hpt := xing_point α β g f x hx
    simp only [dP, dQ] at hpt
    rw [← prj_lerp3, ← prj_lerp3] at hpt
    rw [hzs] at hopen
    exact cfg.hNF g (List.mem_append_right _ (List.mem_singleton.2 rfl)) f (List.mem_append_left _ hf1) hef x.s x.t
      hx1.1 hx1.2.1 hx1.2.2.1 hx1.2.2.2 hpt hopen
  have hFnd : (F.map Prod.fst).Nodup := by
    have := hnd2
    rw [hevs, List.map_append, List.nodup_append] at this
    exact this.2.1
  refine ⟨xR, ER, ⟨if xR.eOver then (g, (c, b)) else ((c, b), g), !xR.eOver, xR.pos⟩, (sortPar F).map Prod.snd,
    hxR, hEv, hbg, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [hERdef]; cases xR.eOver <;> simp
  · unfold gcode; rw [hevo]
  · unfold gcode
    rw [hevs, sortPar_eq_of_perm (List.perm_append_comm : ([(xR.s, ER)] ++ F).Perm (F ++ [(xR.s, ER)])) (by
        have := hnd2; rwa [hevs] at this), sortPar_snoc_max F _ hFnd hFlt]
    simp
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨⟨k, y⟩, hy, rfl⟩ := hx
    obtain ⟨f, hf, hzf⟩ := evOn_mem _ _ _ _ _ ((sortPar_perm F).subset hy)
    obtain ⟨xx, hnaf, -, -, -⟩ := ev1_some_xing _ _ _ _ _ hzf
    have hef : g ≠ f := nonAdj_ne hnaf
    have hf1 : f ∈ post1 := by
      rcases List.mem_append.1 hf with h | h
      · exact h
      · exact absurd (List.mem_singleton.1 h).symm hef
    exact ⟨f, hf1, ev1_cid α β g f _ hzf⟩

theorem cfirst_cls {g : Edge} (cfg : CFirstCfg α β a b c tA tB tC post1 g) (e : Edge) (he : e ∈ post1 ++ [g]) :
    A1rCls α β a b c (swapN (a, b) (c, b)) g e := by
  rcases List.mem_append.1 he with h | h
  · by_cases hge : e = g
    · exact Or.inl hge
    · obtain ⟨hL, hcase⟩ := cfg.hstr e h
      exact cls_aux cfg.hO cfg.hpa cfg.hpb cfg.hpc cfg.hdr g e hge hL hcase
  · exact Or.inl (List.mem_singleton.1 h)

theorem cfirst_arc {g : Edge} (cfg : CFirstCfg α β a b c tA tB tC post1 g) (xR : Xing) (bg : GEv CName)
    (hxR : xing α β g (c, b) = some xR) (hbR : ev1 α β (c, b) g = some (xR.t, bg))
    (hbRcid : bg.cid = (g, (c, b)) ∨ bg.cid = ((c, b), g)) :
    gcode α β ((a, c) :: (c, b) :: (post1 ++ [g])) (a, c) ++ gcode α β ((a, c) :: (c, b) :: (post1 ++ [g])) (c, b) =
      [bg] ++ (gcode α β ((a, b) :: (post1 ++ [g])) (a, b)).map (GEv.rename (swapN (a, b) (c, b))) := by
  set post := post1 ++ [g] with hpostdef
  have Bn : (a, b) ∉ post := fun h => (List.nodup_cons.1 cfg.hnd).1 h
  have hpostnd : post.Nodup := (List.nodup_cons.1 cfg.hnd).2
  have hRO : (c, b) ∉ post := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  have hfB : ∀ f ∈ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have hfR : ∀ f ∈ post, f ≠ (c, b) := fun f hf h => hRO (h ▸ hf)
  have hgpost : g ∈ post := List.mem_append_right _ (List.mem_singleton.2 rfl)
  have hcls := cfirst_cls cfg
  have hshift : shift1 (xR.t, bg) = (xR.t + 1, bg) := rfl
  obtain ⟨xR1, xR2, xR3, xR4, xR5, xR6⟩ := xing_params α β g (c, b) xR hxR
  refine arc_extra α β [] post (a, b) (a, c) (c, b) (nonAdj_LR a b c) (nonAdj_RL a b c)
    (PhiA1r α β a b c (swapN (a, b) (c, b))) (GEv.rename (swapN (a, b) (c, b))) (fun z => rfl)
    [(xR.t + 1, bg)] ?_ (by simp [SS]) ?_ ?_ (cfg.hpd _ List.mem_cons_self)
    (cfg.hpd' _ List.mem_cons_self) (cfg.hpd' _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ ?_
  · have h := perm_arc2 α β (a, b) (a, c) (c, b) (PhiA1r α β a b c (swapN (a, b) (c, b)))
      (fun e => if e = g then [(xR.t + 1, bg)] else []) post ?_
    · rw [flatMap_ite_single post g _ hpostnd hgpost] at h
      exact h
    · intro e he
      rcases hcls e he with rfl | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR', E, hxB, hxR', h1, h2, h3, h4, h5⟩
      · rw [ev1_none_symm _ _ _ _ cfg.hgB, ev1_none_symm _ _ _ _ cfg.hgL, hbR]
        simp [hshift]
      · rw [h1, h2, h3]; simp [hne]
      · rw [h1, h2, h3]
        have ho : oth (a, b) E.cid = e := oth_eq _ e (hfB e he) _ (h5.symm)
        simp only [Option.toList_some, Option.toList_none, List.map_cons, List.map_nil, List.nil_append,
          List.append_nil, if_neg hne, shift1, PhiA1r, ho, h4]
  · -- the extra event is before the others
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨f, hf, hzf⟩ := evOn_mem _ _ _ _ _ hz
    have hf' : f ∈ post := by simpa using hf
    rcases hcls f hf' with rfl | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR', E, hxB, hxR', h1, h2, h3, h4, h5⟩
    · rw [ev1_none_symm _ _ _ _ cfg.hgB] at hzf; simp at hzf
    · rw [h1] at hzf; simp at hzf
    · rw [h1] at hzf
      have := Option.some.inj hzf; subst this
      have ho : oth (a, b) E.cid = f := oth_eq _ f (hfB f hf') _ (h5.symm)
      have hk : (PhiA1r α β a b c (swapN (a, b) (c, b)) (xB.t, E)).1 = xR'.t + 1 := by
        simp only [PhiA1r, ho, h4]
      rw [hk]
      simp only [List.mem_singleton] at hx
      rw [hx]
      have hfo : g ≠ f := fun h => hne h.symm
      have := corner_first_R cfg.hO g.1 g.2 f.1 f.2 cfg.hg2 xR xB xR' hxR hxB hxR' (cfg.hNF g hgpost f hf' hfo) (by
        intro h
        have hRm : ∀ (e : Edge) (zz : ℚ × GEv CName), e ∈ post → ev1 α β (c, b) e = some zz →
            zz ∈ evOn α β ((a, c) :: (c, b) :: post) (c, b) := by
          intro e zz he hz
          rw [show ((a, c) :: (c, b) :: post) = [] ++ (a, c) :: (c, b) :: post from rfl,
            evOn_new _ _ [] post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)]
          unfold evOn; rw [List.mem_filterMap]; exact ⟨e, by simpa using he, hz⟩
        have hk2 := keys_inj _ (cfg.hpd' _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ _
          (hRm g _ hgpost hbR) (hRm f _ hf' h2) (by simpa using h)
        have hcid := congrArg (fun z => z.2.cid) hk2
        simp only [GEv.rename] at hcid
        have hEc : (swapN (a, b) (c, b)) E.cid = (f, (c, b)) ∨ (swapN (a, b) (c, b)) E.cid = ((c, b), f) := by
          rcases h5 with h | h <;> rw [h]
          · left; simp [swapN, swapE, hfB f hf']
          · right; simp [swapN, swapE, hfB f hf']
        exact hfo (cid_eq_strand (c, b) g f (hfR g hgpost) (hfR f hf') _ _
          (by rcases hbRcid with h | h <;> simp [h]) (by rcases hEc with h | h <;> simp [h]) hcid))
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
        e ≠ g ∧ ∃ (xB xR' : Xing) (E' : GEv CName), xing α β e (a, b) = some xB ∧ xing α β e (c, b) = some xR' ∧
          w.1 = xB.t ∧ (PhiA1r α β a b c (swapN (a, b) (c, b)) w).1 = xR'.t + 1 ∧
          ev1 α β (c, b) e = some (xR'.t, E') ∧ (E'.cid = (e, (c, b)) ∨ E'.cid = ((c, b), e)) := by
      intro e he w hw
      rcases hcls e he with rfl | ⟨hne, h1, h2, h3⟩ | ⟨hne, xB, xR', E, hxB, hxR', h1, h2, h3, h4, h5⟩
      · rw [ev1_none_symm _ _ _ _ cfg.hgB] at hw; simp at hw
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
      have hRm : ∀ (g' : Edge) (zz : ℚ × GEv CName), g' ∈ post → ev1 α β (c, b) g' = some zz →
          zz ∈ evOn α β ((a, c) :: (c, b) :: post) (c, b) := by
        intro g' zz hg hz
        rw [show ((a, c) :: (c, b) :: post) = [] ++ (a, c) :: (c, b) :: post from rfl,
          evOn_new _ _ [] post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)]
        unfold evOn; rw [List.mem_filterMap]; exact ⟨g', by simpa using hg, hz⟩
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
    · rw [ev1_none_symm _ _ _ _ cfg.hgL] at h; simp at h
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

/-- **The step C-first.** -/
theorem stepCFirst {g : Edge} (cfg : CFirstCfg α β a b c tA tB tC post1 g) :
    ColEq (gevs α β ((a, b) :: (post1 ++ [g]))) (gevs α β ((a, c) :: (c, b) :: (post1 ++ [g]))) := by
  obtain ⟨xR, ER, bg, gF, hxR, hEv, hbg, hcid, hover, hERcid, g1, g2, hgF⟩ := cfirst_g cfg
  have harc := cfirst_arc cfg xR bg hxR hbg (by rw [hcid]; exact hERcid)
  set post := post1 ++ [g] with hpostdef
  have Bn : (a, b) ∉ post := fun h => (List.nodup_cons.1 cfg.hnd).1 h
  have hpostnd : post.Nodup := (List.nodup_cons.1 cfg.hnd).2
  have hRO : (c, b) ∉ post := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  have hfB : ∀ f ∈ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have hfR : ∀ f ∈ post, f ≠ (c, b) := fun f hf h => hRO (h ▸ hf)
  have hgpost : g ∈ post := List.mem_append_right _ (List.mem_singleton.2 rfl)
  have hgnot : g ∉ post1 := by
    intro h
    have := hpostnd
    rw [hpostdef, List.nodup_append] at this
    exact this.2.2 g h g (List.mem_singleton.2 rfl) rfl
  set σ0 := swapN (a, b) (c, b) with hσ0
  have hstrand : ∀ e ∈ post1,
      gcode α β ((a, c) :: (c, b) :: post) e = (gcode α β ((a, b) :: post) e).map (GEv.rename σ0) := by
    intro e he
    exact a0_strand cfg.hO [] post cfg.hnd cfg.hRn cfg.hpd cfg.hpd' cfg.hpa cfg.hpb cfg.hpc cfg.hdr e
      (show e ∈ post from List.mem_append_left _ he) (cfg.hstr e he).1 (cfg.hstr e he).2
      (fun f hf hef => cfg.hNF e (List.mem_append_left _ he) f hf hef)
  have hP1 : post1.flatMap (gcode α β ((a, c) :: (c, b) :: post)) =
      (post1.flatMap (gcode α β ((a, b) :: post))).map (GEv.rename σ0) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr hstrand
  have hgFfix : gF.map (GEv.rename σ0) = gF := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    obtain ⟨f, hf, hc⟩ := hgF x hx
    exact rename_fix _ _ g f x hc (hfB g hgpost) (hfB f (List.mem_append_left _ hf))
  have hGes : gevs α β ((a, b) :: post) =
      gcode α β ((a, b) :: post) (a, b) ++ (post1.flatMap (gcode α β ((a, b) :: post)) ++ gF) := by
    rw [gevs_eq, List.flatMap_cons, hpostdef, List.flatMap_append, List.flatMap_singleton, ← hpostdef, g1]
  have hGes' : gevs α β ((a, c) :: (c, b) :: post) =
      (gcode α β ((a, c) :: (c, b) :: post) (a, c) ++ gcode α β ((a, c) :: (c, b) :: post) (c, b)) ++
        (post1.flatMap (gcode α β ((a, c) :: (c, b) :: post)) ++ (gF ++ [ER])) := by
    rw [gevs_eq, List.flatMap_cons, List.flatMap_cons, hpostdef, List.flatMap_append, List.flatMap_singleton, ← hpostdef, g2]
    simp only [List.append_assoc]
  set gB' := (gcode α β ((a, b) :: post) (a, b)).map (GEv.rename σ0) with hgB'
  set P1' := post1.flatMap (gcode α β ((a, c) :: (c, b) :: post)) with hP1'
  have hT : (gevs α β ((a, b) :: post)).map (GEv.rename σ0) = gB' ++ (P1' ++ gF) := by
    rw [hGes, List.map_append, List.map_append, hP1, hgFfix]
  have hG : gevs α β ((a, c) :: (c, b) :: post) = bg :: (gB' ++ P1' ++ gF ++ [ER]) := by
    rw [hGes', harc]
    simp only [List.append_assoc, List.nil_append, List.cons_append]
  -- the R1 move
  have hgR : g ≠ (c, b) := hfR g hgpost
  have hX : ∀ e ∈ (gB' ++ P1' ++ gF) ++ [], e.cid ≠ ER.cid := by
    intro e he
    have hnot : e.cid ≠ (g, (c, b)) ∧ e.cid ≠ ((c, b), g) := by
      simp only [List.append_nil, List.mem_append] at he
      rcases he with (he | he) | he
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
        have hfg : f ≠ g := by
          intro h; rw [h, ev1_none_symm _ _ _ _ cfg.hgB] at hz; simp at hz
        have hfBf := hfB f hfpost
        have hfRf := hfR f hfpost
        rcases hfc with h | h <;> simp only at h <;> simp only [GEv.rename, h, hσ0, swapN, swapE, hfBf, if_false, if_true]
        · exact ⟨fun h' => hgR (Prod.mk.inj h').1.symm, fun h' => hfg (Prod.mk.inj h').2⟩
        · exact ⟨fun h' => hfg (Prod.mk.inj h').1, fun h' => hfRf (Prod.mk.inj h').1⟩
      · -- the strands
        rw [hP1, List.mem_map] at he
        obtain ⟨w, hw, rfl⟩ := he
        rw [List.mem_flatMap] at hw
        obtain ⟨e1, he1, hw⟩ := hw
        obtain ⟨f, hf, hc⟩ := gcode_cid _ _ _ _ w hw
        have he1g : e1 ≠ g := fun h => hgnot (h ▸ he1)
        have he1R := hfR e1 (List.mem_append_left _ he1)
        have he1B := hfB e1 (List.mem_append_left _ he1)
        rcases hc with h | h <;> simp only [GEv.rename, h, hσ0, swapN, swapE, he1B, if_false]
        · exact ⟨fun h' => he1g (Prod.mk.inj h').1, fun h' => he1R (Prod.mk.inj h').1⟩
        · exact ⟨fun h' => he1R (Prod.mk.inj h').2, fun h' => he1g (Prod.mk.inj h').2⟩
      · -- the code of `g`
        obtain ⟨f, hf, hc⟩ := hgF e he
        have hfR' := hfR f (List.mem_append_left _ hf)
        rcases hc with h | h <;> rw [h]
        · exact ⟨fun h' => hfR' (Prod.mk.inj h').2, fun h' => hgR (Prod.mk.inj h').1⟩
        · exact ⟨fun h' => hgR (Prod.mk.inj h').2, fun h' => hfR' (Prod.mk.inj h').1⟩
    rcases hERcid with h | h <;> rw [h]
    · exact hnot.1
    · exact hnot.2
  have hr1 := colEq_R1_cyc (gevs α β ((a, c) :: (c, b) :: post)) (gB' ++ P1' ++ gF) [] 1 ER bg
    (by rw [hG]; simp [List.rotate_cons_succ]) hcid.symm (by rw [hover]; cases ER.over <;> simp) hX
  have hsym : ColEq (gevs α β ((a, b) :: post)) ((gevs α β ((a, b) :: post)).map (GEv.rename σ0)) :=
    colEq_renameOn σ0 _ (names_inj_swap α β _ _ _ cfg.hRn)
  refine hsym.trans ?_
  rw [hT]
  refine ColEq.symm ?_
  simpa [List.append_assoc] using hr1

end cfirst
