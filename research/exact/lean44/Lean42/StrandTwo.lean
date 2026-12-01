/-
  Lean42.StrandTwo -- the code of a strand that crosses the old side `B` and one new side `S` of the fan triangle:
  the event with `B` becomes the event with `S` (DELTA_TO_R.md, section 3: cases A0 and A1s).
-/
import Lean42.TwoCross

namespace Lean42

theorem name_clash (e f S : Edge) (o : Bool) (c : CName) (hc : c = (e, S) ∨ c = (S, e))
    (h : (if o then (e, f) else (f, e)) = c) : f = S ∨ e = S := by
  cases o <;> rcases hc with rfl | rfl <;> simp at h <;> tauto

theorem rename_ite_fix (σ : CName → CName) (e f : Edge) (o p : Bool) (g1 : σ (e, f) = (e, f))
    (g2 : σ (f, e) = (f, e)) :
    GEv.rename σ (⟨if o then (e, f) else (f, e), o, p⟩ : GEv CName) = ⟨if o then (e, f) else (f, e), o, p⟩ := by
  cases o <;> simp [GEv.rename, g1, g2]

section strandtwo
variable {α β : ℚ} {a b c tA tB tC : Pt}

theorem er_rename_gen (σ : CName → CName) (e B S : Edge) (h1 : σ (e, B) = (e, S)) (h2 : σ (B, e) = (S, e))
    (o p : Bool) :
    (⟨if o then (e, S) else (S, e), o, p⟩ : GEv CName) =
      (⟨if o then (e, B) else (B, e), o, p⟩ : GEv CName).rename σ := by
  cases o <;> simp [GEv.rename, h1, h2]

/-- the events on a strand that crosses `B = sideE 2` and `S = sideE j` (j = 0 or 1), no other new side -/
theorem two_events (hO : Odet α β a b c ≠ 0) (j : Fin 3) (hj : j ≠ 2) (u v : Pt) (xB xS : Xing)
    (hnaB : nonAdj (u, v) (sideE a b c 2) = true) (hnaS : nonAdj (u, v) (sideE a b c j) = true)
    (hxB : xing α β (u, v) (sideE a b c 2) = some xB) (hxS : xing α β (u, v) (sideE a b c j) = some xS)
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ y : Pt, 0 ≤ la α β a b c y → 0 ≤ lb α β a b c y → 0 ≤ lc α β a b c y → InDrawn α β tA tB tC y)
    (hfr : Free α β tA tB tC u v) (σ : CName → CName)
    (h1 : σ ((u, v), sideE a b c 2) = ((u, v), sideE a b c j)) (h2 : σ (sideE a b c 2, (u, v)) = (sideE a b c j, (u, v))) :
    ∃ EB : GEv CName, ev1 α β (u, v) (sideE a b c 2) = some (xB.s, EB) ∧
      ev1 α β (u, v) (sideE a b c j) = some (xS.s, EB.rename σ) := by
  obtain ⟨hov, hp1, hp2⟩ := two_cross hO 2 j (Ne.symm hj) u v xB xS hxB hxS hpa hpb hpc hdr hfr
  have hk : kap 2 * kap j = -1 := by
    fin_cases j
    · simp [kap]
    · simp [kap]
    · exact absurd rfl hj
  have hpos := hp1 hk
  refine ⟨⟨if xB.eOver then ((u, v), sideE a b c 2) else (sideE a b c 2, (u, v)), xB.eOver, xB.pos⟩, ev1_of_xing _ _ _ _ hnaB xB hxB, ?_⟩
  rw [ev1_of_xing _ _ _ _ hnaS xS hxS, ← hov, ← hpos]
  rw [er_rename_gen σ (u, v) (sideE a b c 2) (sideE a b c j) h1 h2 xB.eOver xB.pos]

/-- **The code of a strand with feet on `B` and on one new side.** -/
theorem strand_two_code (hO : Odet α β a b c ≠ 0) (j : Fin 3) (hj : j ≠ 2) (hj2 : j = 0 ∨ j = 1)
    (pre post : List Edge)
    (hnd : (pre ++ sideE a b c 2 :: post).Nodup) (hRn : sideE a b c 0 ∉ pre ++ sideE a b c 2 :: post)
    (hLn : sideE a b c 1 ∉ pre ++ post)
    (hpd : ParDistinct α β (pre ++ sideE a b c 2 :: post))
    (hpd' : ParDistinct α β (pre ++ sideE a b c 1 :: sideE a b c 0 :: post))
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ y : Pt, 0 ≤ la α β a b c y → 0 ≤ lb α β a b c y → 0 ≤ lc α β a b c y → InDrawn α β tA tB tC y)
    (e : Edge) (he : e ∈ pre ++ post)
    (hnaB : nonAdj e (sideE a b c 2) = true) (hnaS : nonAdj e (sideE a b c j) = true)
    (xB xS : Xing) (hxB : xing α β e (sideE a b c 2) = some xB) (hxS : xing α β e (sideE a b c j) = some xS)
    (h3L : j = 0 → ev1 α β e (sideE a b c 1) = none) (h3R : j = 1 → ev1 α β e (sideE a b c 0) = none)
    (hfr : Free α β tA tB tC e.1 e.2)
    (hNF : ∀ f ∈ pre ++ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2)
    (σ : CName → CName) (h1 : σ (e, sideE a b c 2) = (e, sideE a b c j)) (h2 : σ (sideE a b c 2, e) = (sideE a b c j, e))
    (hfix : ∀ f ∈ pre ++ post, σ (e, f) = (e, f) ∧ σ (f, e) = (f, e)) :
    gcode α β (pre ++ sideE a b c 1 :: sideE a b c 0 :: post) e =
      (gcode α β (pre ++ sideE a b c 2 :: post) e).map (GEv.rename σ) := by
  have Bn : sideE a b c 2 ∉ pre ++ post := not_mem_of_nodup_mid hnd
  have hRO : sideE a b c 0 ∉ pre ++ post := fun h => hRn (by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hSO : sideE a b c j ∉ pre ++ post := by
    rcases hj2 with rfl | rfl
    · exact hRO
    · exact hLn
  obtain ⟨EB, hEB, hES⟩ := two_events hO j hj e.1 e.2 xB xS hnaB hnaS hxB hxS hpa hpb hpc hdr hfr σ h1 h2
  have hes : e ∈ pre ++ sideE a b c 2 :: post := by
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hes' : e ∈ pre ++ sideE a b c 1 :: sideE a b c 0 :: post := by
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hnd1 := hpd e hes
  have hnd2 := hpd' e hes'
  have hnotB : e ≠ sideE a b c 2 := fun h => Bn (h ▸ he)
  -- the new events
  have hN' : (ev1 α β e (sideE a b c 1)).toList ++ (ev1 α β e (sideE a b c 0)).toList = [(xS.s, EB.rename σ)] := by
    rcases hj2 with rfl | rfl
    · rw [h3L rfl]; simp only [Option.toList_none, List.nil_append]; rw [hES]; rfl
    · rw [h3R rfl]; simp only [Option.toList_none, List.append_nil]; rw [hES]; rfl
  refine strand_map α β pre post (sideE a b c 2) (sideE a b c 1) (sideE a b c 0) e hnd1 hnd2 ?_ (GEv.rename σ) ?_ ?_
  · intro z hz
    rw [hEB, hN']
    simp only [Option.toList_some, sortPar_single, List.mem_singleton, forall_eq]
    obtain ⟨f, hf, hzf⟩ : ∃ f ∈ pre ++ post, ev1 α β e f = some z := by
      rcases List.mem_append.1 hz with h | h
      · obtain ⟨f, hf, h'⟩ := evOn_mem _ _ _ _ _ h; exact ⟨f, List.mem_append_left _ hf, h'⟩
      · obtain ⟨f, hf, h'⟩ := evOn_mem _ _ _ _ _ h; exact ⟨f, List.mem_append_right _ hf, h'⟩
    obtain ⟨x, hnaf, hx, hzs, hz2⟩ := ev1_some_xing _ _ _ _ _ hzf
    have hef : e ≠ f := nonAdj_ne hnaf
    have hgap := chord_gap hO e.1 e.2 2 j (Ne.symm hj) xB xS hxB hxS f x hx (hNF f hf hef)
    have hzmemB : z ∈ evOn α β (pre ++ sideE a b c 2 :: post) e := by
      rcases List.mem_append.1 hz with h | h
      · exact mem_evOn_left _ _ _ _ _ _ h
      · exact mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ h)
    have hEBmem : (xB.s, EB) ∈ evOn α β (pre ++ sideE a b c 2 :: post) e :=
      mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_head _ _ _ _ _ _ hEB)
    have hzmemS : z ∈ evOn α β (pre ++ sideE a b c 1 :: sideE a b c 0 :: post) e := by
      rcases List.mem_append.1 hz with h | h
      · exact mem_evOn_left _ _ _ _ _ _ h
      · exact mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ h))
    have hESmem : (xS.s, EB.rename σ) ∈ evOn α β (pre ++ sideE a b c 1 :: sideE a b c 0 :: post) e := by
      refine mem_evOn_right _ _ _ _ _ _ ?_
      rcases hj2 with rfl | rfl
      · exact mem_evOn_cons_tail _ _ _ _ _ _ (mem_evOn_cons_head _ _ _ _ _ _ hES)
      · exact mem_evOn_cons_head _ _ _ _ _ _ hES
    have hz1 : z.1 ≠ xB.s := by
      intro h
      have h0 := keys_inj _ hnd1 z (xB.s, EB) hzmemB hEBmem h
      have hz2' : z.2 = EB := by rw [h0]
      rw [hz2] at hz2'
      have hcid := congrArg GEv.cid hz2'
      have hEBc : EB.cid = ((e, sideE a b c 2)) ∨ EB.cid = (sideE a b c 2, e) := by
        have := ev1_cid α β e _ (xB.s, EB) hEB; rcases this with h | h
        · exact Or.inl h
        · exact Or.inr h
      have hfn : f = sideE a b c 2 ∨ e = sideE a b c 2 := name_clash e f _ x.eOver _ hEBc hcid
      rcases hfn with h | h
      · exact Bn (h ▸ hf)
      · exact hnotB h
    have hz1' : z.1 ≠ xS.s := by
      intro h
      have h0 := keys_inj _ hnd2 z (xS.s, EB.rename σ) hzmemS hESmem h
      have hz2' : z.2 = EB.rename σ := by rw [h0]
      rw [hz2] at hz2'
      have hcid := congrArg GEv.cid hz2'
      have hEBc : EB.cid = ((e, sideE a b c 2)) ∨ EB.cid = (sideE a b c 2, e) := by
        have := ev1_cid α β e _ (xB.s, EB) hEB; rcases this with h | h
        · exact Or.inl h
        · exact Or.inr h
      have hres : (EB.rename σ).cid = (e, sideE a b c j) ∨ (EB.rename σ).cid = (sideE a b c j, e) := by
        simp only [GEv.rename]
        rcases hEBc with h | h <;> rw [h]
        · exact Or.inl h1
        · exact Or.inr h2
      have hfn : f = sideE a b c j ∨ e = sideE a b c j := name_clash e f _ x.eOver _ hres hcid
      rcases hfn with h | h
      · exact hSO (h ▸ hf)
      · exact hSO (h ▸ he)
    rw [← hzs] at hgap
    exact sep_of_not_between _ _ _ hz1 hz1' hgap
  · intro z hz
    simp only [GEv.rename]
    obtain ⟨f, hf, hzf⟩ : ∃ f ∈ pre ++ post, ev1 α β e f = some z := by
      rcases List.mem_append.1 hz with h | h
      · obtain ⟨f, hf, h'⟩ := evOn_mem _ _ _ _ _ h; exact ⟨f, List.mem_append_left _ hf, h'⟩
      · obtain ⟨f, hf, h'⟩ := evOn_mem _ _ _ _ _ h; exact ⟨f, List.mem_append_right _ hf, h'⟩
    obtain ⟨x, hnaf, hx, hzs, hz2⟩ := ev1_some_xing _ _ _ _ _ hzf
    obtain ⟨g1, g2⟩ := hfix f hf
    rw [hz2]
    exact rename_ite_fix σ e f x.eOver x.pos g1 g2
  · rw [hEB, hN']
    simp [sortPar_single]

end strandtwo

end Lean42
