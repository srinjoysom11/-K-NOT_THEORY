/-
  Lean42.StepFBR -- the elementary step with a vertex `V` of the knot inside the fan triangle whose two arms cross the old
  side `B` and the new side `R` (DELTA_TO_R.md, section 3, case FBR; the arm crossing `B` may come first or second).

  The arms `em = (u, V)` and `ep = (V, w)` are consecutive edges of the list.  The arm `eB` crosses `B`, the arm `eR`
  crosses `R`.  The crossing of `eB` with `B` is the event of `eB` next to `V`; after the step it is replaced by the
  crossing of `eR` with `R`, which is the event of `eR` next to `V`.  So in the flat code (`em` then `ep`) the event stays
  in place and only its name changes: `(eB, B) ↦ (eR, R)`.  On the path, the event keeps its place among the crossings
  with the passive chords (`bent_order`).  The step is a renaming.
-/
import Lean42.ArmCode

namespace Lean42

/-! ### The renaming -/

/-- the renaming of the step FBR: names with `B` go to names with `R`; the name of the arm `eB` with `B` goes to the name
    of the arm `eR` with `R` -/
def fbrN (B R eB eR : Edge) (n : CName) : CName :=
  if n = (eB, B) then (eR, R) else if n = (B, eB) then (R, eR) else swapN B R n

/-- its inverse on the names that occur -/
def fbrInv (B R eB eR : Edge) (n : CName) : CName :=
  if n = (eR, R) then (eB, B) else if n = (R, eR) then (B, eB) else swapN R B n

theorem fbrN_left (B R eB eR : Edge) : fbrN B R eB eR (eB, B) = (eR, R) := by simp [fbrN]

theorem fbrN_right (B R eB eR : Edge) (hne : eB ≠ B) : fbrN B R eB eR (B, eB) = (R, eR) := by
  simp [fbrN, hne, Ne.symm hne]

theorem fbrN_strand_left (B R eB eR e : Edge) (heB : e ≠ eB) (hB : e ≠ B) : fbrN B R eB eR (e, B) = (e, R) := by
  simp [fbrN, heB, hB, swapN, swapE]

theorem fbrN_strand_right (B R eB eR e : Edge) (heB : e ≠ eB) (hB : e ≠ B) : fbrN B R eB eR (B, e) = (R, e) := by
  simp [fbrN, heB, hB, swapN, swapE]

theorem fbrN_fix (B R eB eR e f : Edge) (he : e ≠ B) (hf : f ≠ B) : fbrN B R eB eR (e, f) = (e, f) := by
  simp [fbrN, he, hf, swapN, swapE]

theorem fbr_leftInv (B R eB eR : Edge) (es : List Edge) (hR : R ∉ es) (heR : eR ∈ es)
    (hBR : eB ≠ B)
    (n : CName) (h1 : n.1 ∈ es) (h2 : n.2 ∈ es) (hn1 : n ≠ (eR, B)) (hn2 : n ≠ (B, eR)) :
    fbrInv B R eB eR (fbrN B R eB eR n) = n := by
  have hRe : ∀ x ∈ es, x ≠ R := fun x hx h => hR (h ▸ hx)
  have heRR : eR ≠ R := hRe eR heR
  obtain ⟨x, y⟩ := n
  simp only at h1 h2
  have hxR := hRe x h1
  have hyR := hRe y h2
  by_cases hA : (x, y) = (eB, B)
  · rw [hA, fbrN_left]; simp [fbrInv]
  by_cases hA' : (x, y) = (B, eB)
  · rw [hA', fbrN_right _ _ _ _ hBR]; simp [fbrInv, heRR, Ne.symm heRR]
  have hs : fbrN B R eB eR (x, y) = swapN B R (x, y) := by simp only [fbrN, if_neg hA, if_neg hA']
  rw [hs]
  have hm1 : swapN B R (x, y) ≠ (eR, R) := by
    simp only [swapN, swapE, ne_eq, Prod.mk.injEq]
    intro ⟨e1, e2⟩
    split_ifs at e1 e2 with hx hy hy
    all_goals first | exact heRR e1.symm | exact hyR e2 | exact hn1 (by rw [e1, hy])
  have hm2 : swapN B R (x, y) ≠ (R, eR) := by
    simp only [swapN, swapE, ne_eq, Prod.mk.injEq]
    intro ⟨e1, e2⟩
    split_ifs at e1 e2 with hx hy hy
    all_goals first | exact heRR e2.symm | exact hn2 (by rw [hx, e2]) | exact hxR e1
  simp only [fbrInv, if_neg hm1, if_neg hm2]
  simp only [swapN, swapE]
  by_cases hx : x = B <;> by_cases hy : y = B <;> simp [hx, hy, hxR, hyR]

/-! ### The configuration -/

section fbr
variable {α β : ℚ} {a b c tA tB tC : Pt} {pre post : List Edge} {em ep eB eR : Edge}

/-- the hypotheses of the step FBR -/
structure FBRCfg (α β : ℚ) (a b c tA tB tC : Pt) (pre post : List Edge) (em ep eB eR : Edge) : Prop where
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
  hem : em ∈ pre ++ post
  hep : ep ∈ pre ++ post
  hmp : em ≠ ep
  hV : em.2 = ep.1
  hVin : ∀ k : Fin 3, 0 < cd α β a b c k em.2
  hcase : (eB = em ∧ eR = ep) ∨ (eB = ep ∧ eR = em)
  hBx : nonAdj eB (a, b) = true ∧ (xing α β eB (a, b)).isSome = true
  hBL : ev1 α β eB (a, c) = none
  hBR : ev1 α β eB (c, b) = none
  hRx : nonAdj eR (c, b) = true ∧ (xing α β eR (c, b)).isSome = true
  hRB : ev1 α β eR (a, b) = none
  hRL : ev1 α β eR (a, c) = none
  hfrm : Free α β tA tB tC em.1 em.2
  hfrp : Free α β tA tB tC ep.1 ep.2
  hstr : ∀ e ∈ pre ++ post, e ≠ em → e ≠ ep → ev1 α β e (a, c) = none ∧
    ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e)
  hNF : ∀ e ∈ pre ++ post, ∀ f ∈ pre ++ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2
  hvx : ∀ e ∈ pre ++ post, e ≠ em → e ≠ ep → ∀ r : ℚ, 0 < r → r < 1 → prj α β (lerp3 e.1 e.2 r) ≠ prj α β em.2

theorem FBRCfg.hBmem (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR) : eB ∈ pre ++ post := by
  rcases cfg.hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact cfg.hem
  · exact cfg.hep

theorem FBRCfg.hRmem (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR) : eR ∈ pre ++ post := by
  rcases cfg.hcase with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact cfg.hep
  · exact cfg.hem

theorem FBRCfg.hBR' (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR) : eB ≠ eR := by
  rcases cfg.hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact cfg.hmp
  · exact Ne.symm cfg.hmp

/-- **The code of a strand other than the arms is renamed.** -/
theorem fbr_strand (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR) (e : Edge) (he : e ∈ pre ++ post)
    (hem : e ≠ em) (hep : e ≠ ep) :
    gcode α β (pre ++ (a, c) :: (c, b) :: post) e =
      (gcode α β (pre ++ (a, b) :: post) e).map (GEv.rename (fbrN (a, b) (c, b) eB eR)) := by
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid cfg.hnd
  have hfB : ∀ f ∈ pre ++ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have heB : e ≠ eB := by rcases cfg.hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have hes : e ∈ pre ++ (a, b) :: post := by
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hes' : e ∈ pre ++ (a, c) :: (c, b) :: post := by
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hfixF : ∀ f ∈ pre ++ post, fbrN (a, b) (c, b) eB eR (e, f) = (e, f) ∧
      fbrN (a, b) (c, b) eB eR (f, e) = (f, e) := fun f hf =>
    ⟨fbrN_fix _ _ _ _ _ _ (hfB e he) (hfB f hf), fbrN_fix _ _ _ _ _ _ (hfB f hf) (hfB e he)⟩
  obtain ⟨hLn, hcase⟩ := cfg.hstr e he hem hep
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
      (cfg.hNF e he) (fbrN (a, b) (c, b) eB eR) (fbrN_strand_left _ _ _ _ _ heB (hfB e he))
      (fbrN_strand_right _ _ _ _ _ heB (hfB e he)) hfixF

/-- the crossings of the two arms with the sides, seen from the arms and from the path -/
theorem fbr_events (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR) :
    ∃ (y1 y2 : Xing) (EB ER EBa ERa : GEv CName),
      xing α β eB (a, b) = some y1 ∧ xing α β eR (c, b) = some y2 ∧
      ev1 α β eB (a, b) = some (y1.s, EB) ∧ ev1 α β eR (c, b) = some (y2.s, ER) ∧
      ev1 α β (a, b) eB = some (y1.t, EBa) ∧ ev1 α β (c, b) eR = some (y2.t, ERa) ∧
      EB.rename (fbrN (a, b) (c, b) eB eR) = ER ∧ EBa.rename (fbrN (a, b) (c, b) eB eR) = ERa ∧
      kR α β (c, b) eR = y2.t ∧ (EBa.cid = (eB, (a, b)) ∨ EBa.cid = ((a, b), eB)) ∧
      (ERa.cid = (eR, (c, b)) ∨ ERa.cid = ((c, b), eR)) := by
  obtain ⟨hn1, hB⟩ := cfg.hBx
  obtain ⟨hn2, hR⟩ := cfg.hRx
  obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.1 hB
  obtain ⟨y2, hy2⟩ := Option.isSome_iff_exists.1 hR
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid cfg.hnd
  have hBne : eB ≠ (a, b) := fun h => Bn (h ▸ cfg.hBmem)
  have hfrB : Free α β tA tB tC eB.1 eB.2 := by
    rcases cfg.hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact cfg.hfrm
    · exact cfg.hfrp
  have hfrR : Free α β tA tB tC eR.1 eR.2 := by
    rcases cfg.hcase with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact cfg.hfrp
    · exact cfg.hfrm
  -- same over bit and same sign
  have hpair : y1.eOver = y2.eOver ∧ y1.pos = y2.pos := by
    have hepq : ep = (em.2, ep.2) := by rw [cfg.hV]
    rcases cfg.hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hy1' : xing α β (em.1, em.2) (sideE a b c 2) = some y1 := by rw [← h1]; exact hy1
      have hy2' : xing α β (em.2, ep.2) (sideE a b c 0) = some y2 := by rw [← hepq, ← h2]; exact hy2
      have hfrp' : Free α β tA tB tC em.2 ep.2 := by rw [cfg.hV]; exact cfg.hfrp
      obtain ⟨ho, hp, -⟩ := arm_pair (tA := tA) (tB := tB) (tC := tC) cfg.hO 2 0 em.1 em.2 ep.2 y1 y2 hy1' hy2'
        cfg.hpa cfg.hpb cfg.hpc cfg.hdr cfg.hfrm hfrp' cfg.hVin
      exact ⟨ho, hp (by simp [kap])⟩
    · have hy2' : xing α β (em.1, em.2) (sideE a b c 0) = some y2 := by rw [← h2]; exact hy2
      have hy1' : xing α β (em.2, ep.2) (sideE a b c 2) = some y1 := by rw [← hepq, ← h1]; exact hy1
      have hfrp' : Free α β tA tB tC em.2 ep.2 := by rw [cfg.hV]; exact cfg.hfrp
      obtain ⟨ho, hp, -⟩ := arm_pair (tA := tA) (tB := tB) (tC := tC) cfg.hO 0 2 em.1 em.2 ep.2 y2 y1 hy2' hy1'
        cfg.hpa cfg.hpb cfg.hpc cfg.hdr cfg.hfrm hfrp' cfg.hVin
      exact ⟨ho.symm, (hp (by simp [kap])).symm⟩
  obtain ⟨hA1, -⟩ := arc_event (tA := tA) (tB := tB) (tC := tC) cfg.hO 2 eB cfg.hpa cfg.hpb cfg.hpc cfg.hdr hn1 y1 hy1 hfrB.toOpen
  obtain ⟨hA2, ⟨z2, hz2, hz2s⟩⟩ := arc_event (tA := tA) (tB := tB) (tC := tC) cfg.hO 0 eR cfg.hpa cfg.hpb cfg.hpc cfg.hdr hn2 y2 hy2 hfrR.toOpen
  have hRne : eR ≠ (c, b) := nonAdj_ne hn2
  refine ⟨y1, y2, _, _, _, _, hy1, hy2, ev1_of_xing α β eB (a, b) hn1 y1 hy1, ev1_of_xing α β eR (c, b) hn2 y2 hy2,
    hA1, hA2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hpair.1, ← hpair.2]
    cases y1.eOver <;> simp [GEv.rename, fbrN_left, fbrN_right _ _ _ _ hBne]
  · rw [← hpair.1, ← hpair.2]
    cases y1.eOver <;> simp [GEv.rename, sideE, fbrN_left, fbrN_right _ _ _ _ hBne]
  · have hz2' : xing α β (c, b) eR = some z2 := hz2
    simp [kR, hz2', hz2s]
  · simp only [sideE]; cases y1.eOver <;> simp
  · simp only [sideE]; cases y2.eOver <;> simp

theorem evOn_old_eq (a b : ℚ) (pre post : List Edge) (B e : Edge) :
    evOn a b (pre ++ B :: post) e = evOn a b pre e ++ (ev1 a b e B).toList ++ evOn a b post e := by
  rw [evOn_append, evOn_cons, List.append_assoc]

theorem evOn_new_eq (a b : ℚ) (pre post : List Edge) (L R e : Edge) :
    evOn a b (pre ++ L :: R :: post) e =
      evOn a b pre e ++ ((ev1 a b e L).toList ++ (ev1 a b e R).toList) ++ evOn a b post e := by
  rw [evOn_append, evOn_cons, evOn_cons]; simp [List.append_assoc]

/-- **The flat code of the two arms is renamed.** -/
theorem fbr_pair (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR) :
    gcode α β (pre ++ (a, c) :: (c, b) :: post) em ++ gcode α β (pre ++ (a, c) :: (c, b) :: post) ep =
      (gcode α β (pre ++ (a, b) :: post) em ++ gcode α β (pre ++ (a, b) :: post) ep).map
        (GEv.rename (fbrN (a, b) (c, b) eB eR)) := by
  obtain ⟨y1, y2, EB, ER, EBa, ERa, hy1, hy2, hEB, hER, -, -, hEBER, -, -, -, -⟩ := fbr_events cfg
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid cfg.hnd
  have hfB : ∀ f ∈ pre ++ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have memO : ∀ e ∈ pre ++ post, e ∈ pre ++ (a, b) :: post := by
    intro e he
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have memN : ∀ e ∈ pre ++ post, e ∈ pre ++ (a, c) :: (c, b) :: post := by
    intro e he
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hNFof : ∀ e ∈ pre ++ post, ∀ f ∈ pre ++ post, f ≠ e → NoShared α β a b c e.1 e.2 f.1 f.2 :=
    fun e he f hf hfe => cfg.hNF e he f hf (Ne.symm hfe)
  have hfix : ∀ e ∈ pre ++ post,
      ((sortPar (evOn α β pre e ++ evOn α β post e)).map Prod.snd).map (GEv.rename (fbrN (a, b) (c, b) eB eR)) =
        (sortPar (evOn α β pre e ++ evOn α β post e)).map Prod.snd := by
    intro e he
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hz' := (sortPar_perm _).subset hz
    rw [← evOn_append] at hz'
    obtain ⟨f, hf, hc⟩ := evOn_cid _ _ _ _ _ hz'
    exact rename_fix_gen _ e f z.2 hc (fbrN_fix _ _ _ _ _ _ (hfB e he) (hfB f hf))
      (fbrN_fix _ _ _ _ _ _ (hfB f hf) (hfB e he))
  have hVp : ∀ k : Fin 3, 0 < cd α β a b c k ep.1 := by rw [← cfg.hV]; exact cfg.hVin
  rcases cfg.hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hy1 hEB
    rw [h2] at hy2 hER
    have hBL := cfg.hBL; have hBR := cfg.hBR; have hRB := cfg.hRB; have hRL := cfg.hRL
    rw [h1] at hBL hBR
    rw [h2] at hRB hRL
    have go1 := arm_code_last cfg.hO 2 pre post _ em y1 EB hy1 cfg.hVin
      (by rw [evOn_old_eq, hEB]; simp) (cfg.hpd em (memO em cfg.hem)) (hNFof em cfg.hem)
    have gn1 := arm_code_plain (α := α) (β := β) pre post (pre ++ (a, c) :: (c, b) :: post) em
      (by rw [evOn_new_eq, hBL, hBR]; simp)
    have go2 := arm_code_plain (α := α) (β := β) pre post (pre ++ (a, b) :: post) ep
      (by rw [evOn_old_eq, hRB]; simp)
    have gn2 := arm_code_first cfg.hO 0 pre post _ ep y2 ER hy2 hVp
      (by rw [evOn_new_eq, hRL, hER]; simp) (cfg.hpd' ep (memN ep cfg.hep)) (hNFof ep cfg.hep)
    rw [go1, gn1, go2, gn2, List.map_append, List.map_append, hfix em cfg.hem, hfix ep cfg.hep]
    simp [hEBER]
  · rw [h1] at hy1 hEB
    rw [h2] at hy2 hER
    have hBL := cfg.hBL; have hBR := cfg.hBR; have hRB := cfg.hRB; have hRL := cfg.hRL
    rw [h1] at hBL hBR
    rw [h2] at hRB hRL
    have go1 := arm_code_plain (α := α) (β := β) pre post (pre ++ (a, b) :: post) em
      (by rw [evOn_old_eq, hRB]; simp)
    have gn1 := arm_code_last cfg.hO 0 pre post _ em y2 ER hy2 cfg.hVin
      (by rw [evOn_new_eq, hRL, hER]; simp) (cfg.hpd' em (memN em cfg.hem)) (hNFof em cfg.hem)
    have go2 := arm_code_first cfg.hO 2 pre post _ ep y1 EB hy1 hVp
      (by rw [evOn_old_eq, hEB]; simp) (cfg.hpd ep (memO ep cfg.hep)) (hNFof ep cfg.hep)
    have gn2 := arm_code_plain (α := α) (β := β) pre post (pre ++ (a, c) :: (c, b) :: post) ep
      (by rw [evOn_new_eq, hBL, hBR]; simp)
    rw [go1, gn1, go2, gn2, List.map_append, List.map_cons, hfix em cfg.hem, hfix ep cfg.hep]
    simp [hEBER]

/-- the map from the events on the old side to the events on the new path -/
def PhiFBR (α β : ℚ) (a b c : Pt) (σ : CName → CName) (eB eR : Edge) (z : ℚ × GEv CName) : ℚ × GEv CName :=
  if oth (a, b) z.2.cid = eB then (kR α β (c, b) eR + 1, z.2.rename σ)
  else (kR α β (c, b) (oth (a, b) z.2.cid) + 1, z.2.rename σ)

theorem perm_flatMap_append {γ δ : Type} (f g : γ → List δ) (X : List γ) :
    (X.flatMap fun e => f e ++ g e).Perm (X.flatMap f ++ X.flatMap g) := by
  have h := perm_flatMap_ex (fun e => f e ++ g e) f (fun _ => []) g X (fun e _ => by simp)
  have h0 : (X.flatMap fun _ => ([] : List δ)) = [] := by
    induction X with
    | nil => rfl
    | cons x X ih => simp
  rw [h0, List.append_nil] at h
  exact h

/-- the passive strands, seen from the old side and from the new path -/
theorem fbr_passive (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR) (e : Edge) (he : e ∈ pre ++ post)
    (hem : e ≠ em) (hep : e ≠ ep) :
    (ev1 α β (a, b) e = none ∧ ev1 α β (a, c) e = none ∧ ev1 α β (c, b) e = none) ∨
    (∃ (xB xR : Xing) (E : GEv CName), xing α β e (a, b) = some xB ∧ xing α β e (c, b) = some xR ∧
      ev1 α β (a, b) e = some (xB.t, E) ∧ ev1 α β (c, b) e = some (xR.t, E.rename (fbrN (a, b) (c, b) eB eR)) ∧
      ev1 α β (a, c) e = none ∧ kR α β (c, b) e = xR.t ∧ (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e))) := by
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid cfg.hnd
  have hfB : ∀ f ∈ pre ++ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have heB : e ≠ eB := by rcases cfg.hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  obtain ⟨hLn, hcase⟩ := cfg.hstr e he hem hep
  rcases hcase with ⟨h1, h2⟩ | ⟨hn1, hn2, hB, hR, hfr⟩
  · exact Or.inl ⟨ev1_none_symm _ _ _ _ h1, ev1_none_symm _ _ _ _ hLn, ev1_none_symm _ _ _ _ h2⟩
  · obtain ⟨xB, hxB⟩ := Option.isSome_iff_exists.1 hB
    obtain ⟨xR, hxR⟩ := Option.isSome_iff_exists.1 hR
    obtain ⟨E, h1, h2, ⟨y, hy, hys⟩⟩ := two_arc cfg.hO 0 (by decide) (Or.inl rfl) e cfg.hpa cfg.hpb cfg.hpc cfg.hdr
      hn1 hn2 xB xR hxB hxR hfr (fbrN (a, b) (c, b) eB eR)
      (fbrN_strand_left _ _ _ _ _ heB (hfB e he)) (fbrN_strand_right _ _ _ _ _ heB (hfB e he))
    have hy' : xing α β (c, b) e = some y := hy
    refine Or.inr ⟨xB, xR, E, hxB, hxR, h1, h2, ev1_none_symm _ _ _ _ hLn, ?_, ?_⟩
    · simp [kR, hy', hys]
    · exact (ev1_cid α β (a, b) e _ h1).symm

/-- the vertex parameter of an arm -/
theorem fbr_vpar (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR) :
    (∃ s1 : ℚ, (s1 = 0 ∨ s1 = 1) ∧ lerp3 eB.1 eB.2 s1 = em.2) ∧
    (∃ s2 : ℚ, (s2 = 0 ∨ s2 = 1) ∧ lerp3 eR.1 eR.2 s2 = em.2) := by
  rcases cfg.hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact ⟨⟨1, Or.inr rfl, lerp3_one _ _⟩, ⟨0, Or.inl rfl, by rw [lerp3_zero, cfg.hV]⟩⟩
  · exact ⟨⟨0, Or.inl rfl, by rw [lerp3_zero, cfg.hV]⟩, ⟨1, Or.inr rfl, lerp3_one _ _⟩⟩

/-- **The arc of the step FBR is renamed.** -/
theorem fbr_arc (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR) :
    gcode α β (pre ++ (a, c) :: (c, b) :: post) (a, c) ++ gcode α β (pre ++ (a, c) :: (c, b) :: post) (c, b) =
      (gcode α β (pre ++ (a, b) :: post) (a, b)).map (GEv.rename (fbrN (a, b) (c, b) eB eR)) := by
  set σ := fbrN (a, b) (c, b) eB eR with hσ
  set Φ := PhiFBR α β a b c σ eB eR with hΦ
  obtain ⟨y1, y2, EB, ER, EBa, ERa, hy1, hy2, -, -, hA1, hA2, -, hEa, hkR, hc1, hc2⟩ := fbr_events cfg
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid cfg.hnd
  have hfB : ∀ f ∈ pre ++ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have hRO : (c, b) ∉ pre ++ post := fun h => cfg.hRn (by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hfR : ∀ f ∈ pre ++ post, f ≠ (c, b) := fun f hf h => hRO (h ▸ hf)
  have hYnd : (pre ++ post).Nodup := (List.nodup_cons.1 (List.nodup_middle.1 cfg.hnd)).2
  have hBR := cfg.hBR'
  have hΦB : Φ (y1.t, EBa) = (y2.t + 1, ERa) := by
    have ho : oth (a, b) EBa.cid = eB := oth_eq _ eB (hfB eB cfg.hBmem) _ hc1.symm
    simp only [hΦ, PhiFBR, ho, if_true, hkR]
    rw [hσ, hEa]
  have hΦp : ∀ e ∈ pre ++ post, e ≠ eB → ∀ (xR : Xing) (E : GEv CName), kR α β (c, b) e = xR.t →
      (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e)) → ∀ k : ℚ, Φ (k, E) = (xR.t + 1, E.rename σ) := by
    intro e he heB xR E hk hc k
    have ho : oth (a, b) E.cid = e := oth_eq _ e (hfB e he) _ hc.symm
    simp only [hΦ, PhiFBR, ho, heB, if_false, hk]
  have hnarm : ∀ e, e ≠ eB → e ≠ eR → e ≠ em ∧ e ≠ ep := by
    intro e h1 h2
    rcases cfg.hcase with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rw [k1] at h1; rw [k2] at h2; exact ⟨h1, h2⟩
    · rw [k1] at h1; rw [k2] at h2; exact ⟨h2, h1⟩
  have hBev : ev1 α β (a, c) eB = none ∧ ev1 α β (c, b) eB = none :=
    ⟨ev1_none_symm _ _ _ _ cfg.hBL, ev1_none_symm _ _ _ _ cfg.hBR⟩
  have hRev : ev1 α β (a, b) eR = none ∧ ev1 α β (a, c) eR = none :=
    ⟨ev1_none_symm _ _ _ _ cfg.hRB, ev1_none_symm _ _ _ _ cfg.hRL⟩
  -- the permutation
  have hperm : ((evOn α β (pre ++ post) (a, b)).map Φ ++ []).Perm
      (evOn α β (pre ++ post) (a, c) ++ (evOn α β (pre ++ post) (c, b)).map shift1) := by
    rw [List.append_nil]
    set Y := pre ++ post with hY
    set w : ℚ × GEv CName := (y2.t + 1, ERa) with hw
    set O : Edge → List (ℚ × GEv CName) := fun e => (ev1 α β (a, b) e).toList.map Φ with hO'
    set N : Edge → List (ℚ × GEv CName) := fun e => (ev1 α β (a, c) e).toList ++ (ev1 α β (c, b) e).toList.map shift1
      with hN
    have e1 : (evOn α β Y (a, b)).map Φ = Y.flatMap O := by
      rw [evOn_eq, filterMap_eq_flatMap, List.map_flatMap]
    have e2 : (evOn α β Y (a, c) ++ (evOn α β Y (c, b)).map shift1).Perm (Y.flatMap N) := by
      rw [evOn_eq, evOn_eq, filterMap_eq_flatMap, filterMap_eq_flatMap, List.map_flatMap]
      exact (perm_flatMap_append _ _ Y).symm
    have e3 := perm_flatMap_ex O N (fun e => if e = eR then [w] else []) (fun e => if e = eB then [w] else []) Y
      (by
        intro e he
        by_cases h1 : e = eB
        · subst h1
          simp only [hO', hN, hA1, hBev.1, hBev.2, if_neg hBR, if_true, Option.toList_some, Option.toList_none,
            List.map_cons, List.map_nil, hΦB]
          simp
        · by_cases h2 : e = eR
          · subst h2
            simp only [hO', hN, hRev.1, hRev.2, hA2, if_true, if_neg h1, Option.toList_some, Option.toList_none,
              List.map_cons, List.map_nil, shift1]
            simp [hw]
          · obtain ⟨hem, hep⟩ := hnarm e h1 h2
            simp only [if_neg h1, if_neg h2, List.append_nil]
            rcases fbr_passive cfg e he hem hep with ⟨n1, n2, n3⟩ | ⟨xB, xR, E, -, -, k1, k2, k3, k4, k5⟩
            · simp [hO', hN, n1, n2, n3]
            · simp only [hO', hN, k1, k2, k3, Option.toList_some, Option.toList_none, List.map_cons, List.map_nil,
                List.nil_append, hΦp e he h1 xR E k4 k5, shift1]
              exact List.Perm.refl _)
    rw [flatMap_single eR [w] Y hYnd cfg.hRmem, flatMap_single eB [w] Y hYnd cfg.hBmem] at e3
    rw [e1]
    exact ((List.perm_append_right_iff [w]).1 e3).trans e2.symm
  -- the events on the old side
  have hsrc : ∀ x ∈ evOn α β (pre ++ (a, b) :: post) (a, b),
      (x = (y1.t, EBa) ∧ (Φ x).1 = y2.t + 1) ∨
      (∃ e ∈ pre ++ post, e ≠ eB ∧ e ≠ eR ∧ ∃ (xB xR : Xing) (E' : GEv CName), xing α β e (a, b) = some xB ∧
        xing α β e (c, b) = some xR ∧ x.1 = xB.t ∧ (Φ x).1 = xR.t + 1 ∧ ev1 α β (c, b) e = some (xR.t, E') ∧
        (E'.cid = (e, (c, b)) ∨ E'.cid = ((c, b), e)) ∧ (x.2.cid = (e, (a, b)) ∨ x.2.cid = ((a, b), e))) := by
    intro x hx
    rw [evOn_old] at hx
    obtain ⟨e, he, hxe⟩ := evOn_mem _ _ _ _ _ hx
    by_cases h1 : e = eB
    · subst h1; rw [hA1] at hxe
      have := Option.some.inj hxe; subst this
      exact Or.inl ⟨rfl, by rw [hΦB]⟩
    · by_cases h2 : e = eR
      · subst h2; rw [hRev.1] at hxe; simp at hxe
      · obtain ⟨hem, hep⟩ := hnarm e h1 h2
        rcases fbr_passive cfg e he hem hep with ⟨n1, -, -⟩ | ⟨xB, xR, E, k0, k0', k1, k2, -, k4, k5⟩
        · rw [n1] at hxe; simp at hxe
        · rw [k1] at hxe
          have := Option.some.inj hxe; subst this
          refine Or.inr ⟨e, he, h1, h2, xB, xR, E.rename σ, k0, k0', rfl, by rw [hΦp e he h1 xR E k4 k5], k2, ?_, k5⟩
          rcases k5 with h | h
          · left; simp [GEv.rename, h, hσ, fbrN_strand_left _ _ _ _ _ h1 (hfB e he)]
          · right; simp [GEv.rename, h, hσ, fbrN_strand_right _ _ _ _ _ h1 (hfB e he)]
  have hRmem : ∀ (w : ℚ × GEv CName) (e : Edge), e ∈ pre ++ post → ev1 α β (c, b) e = some w →
      w ∈ evOn α β (pre ++ (a, c) :: (c, b) :: post) (c, b) := by
    intro w e he hw
    rw [evOn_new _ _ pre post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)]
    unfold evOn; rw [List.mem_filterMap]; exact ⟨e, he, hw⟩
  have hndR := cfg.hpd' _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hy2t : ∀ e ∈ pre ++ post, e ≠ eR → ∀ (xR : Xing) (E' : GEv CName), ev1 α β (c, b) e = some (xR.t, E') →
      (E'.cid = (e, (c, b)) ∨ E'.cid = ((c, b), e)) → xR.t ≠ y2.t := by
    intro e he heR xR E' hE hc h
    have hk := keys_inj _ hndR _ _ (hRmem _ e he hE) (hRmem _ eR cfg.hRmem hA2) (by simpa using h)
    have hE' : E' = ERa := by simpa using congrArg Prod.snd hk
    rw [hE'] at hc
    exact heR (cid_eq_strand _ _ _ (hfR e he) (hfR eR cfg.hRmem) _ _ hc hc2 rfl)
  obtain ⟨⟨s1, hs1, hV1⟩, ⟨s2, hs2, hV2⟩⟩ := fbr_vpar cfg
  have hbent : ∀ e ∈ pre ++ post, e ≠ eB → e ≠ eR → ∀ xB xR : Xing, xing α β e (a, b) = some xB →
      xing α β e (c, b) = some xR → ¬ ((xB.t - y1.t) * (xR.t - y2.t) < 0) := by
    intro e he h1 h2 xB xR hxB hxR
    obtain ⟨hem, hep⟩ := hnarm e h1 h2
    exact bent_order cfg.hO e.1 e.2 xB xR hxB hxR eB.1 eB.2 y1 hy1 s1 hs1 eR.1 eR.2 y2 hy2 s2 hs2 em.2 hV1 hV2
      cfg.hVin (cfg.hNF e he eB cfg.hBmem h1) (cfg.hNF e he eR cfg.hRmem h2) (cfg.hvx e he hem hep)
  have hkeyne : ∀ x y : ℚ × GEv CName, x ∈ evOn α β (pre ++ (a, b) :: post) (a, b) →
      y ∈ evOn α β (pre ++ (a, b) :: post) (a, b) → x.1 = y.1 → x = y := fun x y hx hy h =>
    keys_inj _ (cfg.hpd _ (List.mem_append_right _ List.mem_cons_self)) x y hx hy h
  have hmono : ∀ x ∈ evOn α β (pre ++ (a, b) :: post) (a, b), ∀ y ∈ evOn α β (pre ++ (a, b) :: post) (a, b),
      x.1 < y.1 → (Φ x).1 < (Φ y).1 := by
    intro x hx y hy hxy
    rcases hsrc x hx with ⟨rfl, hΦx⟩ | ⟨e, he, h1, h2, xB, xR, Ex, hxB, hxR, hx1, hΦx, hEx, hEcx, hcx⟩ <;>
      rcases hsrc y hy with ⟨rfl, hΦy⟩ | ⟨e', he', h1', h2', xB', xR', Ey, hxB', hxR', hy1, hΦy, hEy, hEcy, hcy⟩
    · exact absurd hxy (lt_irrefl _)
    · -- the bent chord first
      rw [hΦx, hΦy]
      have hb := hbent e' he' h1' h2' xB' xR' hxB' hxR'
      have hne := hy2t e' he' h2' xR' Ey hEy hEcy
      have hpos : 0 < xB'.t - y1.t := by simp only at hxy; rw [hy1] at hxy; linarith
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd (mul_neg_of_pos_of_neg hpos (by linarith)) hb
      · linarith
    · rw [hΦx, hΦy]
      have hb := hbent e he h1 h2 xB xR hxB hxR
      have hne := hy2t e he h2 xR Ex hEx hEcx
      have hneg : xB.t - y1.t < 0 := by simp only at hxy; rw [hx1] at hxy; linarith
      rcases lt_or_gt_of_ne hne with h | h
      · linarith
      · exact absurd (mul_neg_of_neg_of_pos hneg (by linarith)) hb
    · have hee : e ≠ e' := by
        intro h; subst h
        rw [hxB] at hxB'
        have := Option.some.inj hxB'
        rw [hx1, hy1, this] at hxy; exact absurd hxy (lt_irrefl _)
      rw [hΦx, hΦy]
      have hRne : xR.t ≠ xR'.t := by
        intro h
        have hk := keys_inj _ hndR _ _ (hRmem _ e he hEx) (hRmem _ e' he' hEy) (by simpa using h)
        have hE : Ex = Ey := by simpa using congrArg Prod.snd hk
        exact hee (cid_eq_strand _ _ _ (hfR e he) (hfR e' he') _ _ (by rw [← hE] at hEcy; exact hEcx.imp id id) hEcy (by rw [hE]))
      have := passive_order cfg.hO e.1 e.2 e'.1 e'.2 xB xR xB' xR' hxB hxR hxB' hxR' (cfg.hNF e he e' he' hee) hRne
        (by rw [← hx1, ← hy1]; exact hxy)
      linarith
  have h := arc_extra α β pre post (a, b) (a, c) (c, b) (nonAdj_LR a b c) (nonAdj_RL a b c) Φ (GEv.rename σ)
    (fun z => by simp only [hΦ, PhiFBR]; split_ifs <;> rfl) [] hperm (by simp [SS]) (by simp) hmono
    (cfg.hpd _ (List.mem_append_right _ List.mem_cons_self))
    (cfg.hpd' _ (List.mem_append_right _ List.mem_cons_self)) hndR ?_ ?_
  · simpa using h
  · intro z hz
    rw [evOn_new _ _ pre post (a, c) (c, b) (a, c) (ev1_self _ _ _) (ev1_adj' _ _ _ _ (nonAdj_LR a b c))] at hz
    obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hz
    by_cases h1 : f = eB
    · rw [h1, hBev.1] at h; simp at h
    · by_cases h2 : f = eR
      · rw [h2, hRev.2] at h; simp at h
      · obtain ⟨hem, hep⟩ := hnarm f h1 h2
        rcases fbr_passive cfg f hf hem hep with ⟨-, n2, -⟩ | ⟨-, -, -, -, -, -, -, k3, -, -⟩
        · rw [n2] at h; simp at h
        · rw [k3] at h; simp at h
  · intro z hz
    rw [evOn_new _ _ pre post (a, c) (c, b) (c, b) (ev1_adj' _ _ _ _ (nonAdj_RL a b c)) (ev1_self _ _ _)] at hz
    obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hz
    obtain ⟨xx, -, hxx, hz1, -⟩ := ev1_some_xing _ _ _ _ _ h
    rw [hz1]
    exact (xing_params α β (c, b) f xx hxx).2.2.1

theorem gevs_cid_ev (a b : ℚ) (es : List Edge) (x : GEv CName) (hx : x ∈ gevs a b es) :
    ∃ e e' : Edge, ∃ z, ev1 a b e e' = some z ∧ (x.cid = (e, e') ∨ x.cid = (e', e)) := by
  rw [gevs_eq, List.mem_flatMap] at hx
  obtain ⟨e, -, hx⟩ := hx
  unfold gcode at hx
  rw [List.mem_map] at hx
  obtain ⟨⟨k, y⟩, hy, rfl⟩ := hx
  have hy' := (sortPar_perm _).subset hy
  unfold evOn at hy'
  rw [List.mem_filterMap] at hy'
  obtain ⟨e', -, hy''⟩ := hy'
  have h1 : ev1 a b e e' = some (k, y) := by unfold ev1; exact hy''
  exact ⟨e, e', _, h1, ev1_cid a b e e' _ h1⟩

theorem names_inj_FBR (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR) :
    ∀ x ∈ names (gevs α β (pre ++ (a, b) :: post)), ∀ y ∈ names (gevs α β (pre ++ (a, b) :: post)),
      fbrN (a, b) (c, b) eB eR x = fbrN (a, b) (c, b) eB eR y → x = y := by
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid cfg.hnd
  have hBne : eB ≠ (a, b) := fun h => Bn (h ▸ cfg.hBmem)
  have hRes : eR ∈ pre ++ (a, b) :: post := by
    rcases List.mem_append.1 cfg.hRmem with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hRB := cfg.hRB
  have hBR' := ev1_none_symm _ _ _ _ cfg.hRB
  have mem : ∀ n ∈ names (gevs α β (pre ++ (a, b) :: post)), n.1 ∈ pre ++ (a, b) :: post ∧
      n.2 ∈ pre ++ (a, b) :: post ∧ n ≠ (eR, (a, b)) ∧ n ≠ ((a, b), eR) := by
    intro n hn
    rw [names_mem] at hn
    obtain ⟨ev, hev, rfl⟩ := hn
    obtain ⟨e, e', z, hz, hc⟩ := gevs_cid_ev _ _ _ ev hev
    refine ⟨(gevs_cid_mem _ _ _ ev hev).1, (gevs_cid_mem _ _ _ ev hev).2, ?_, ?_⟩
    · intro h
      rcases hc with hc | hc <;> rw [hc] at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · rw [hRB] at hz; simp at hz
      · rw [hBR'] at hz; simp at hz
    · intro h
      rcases hc with hc | hc <;> rw [hc] at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · rw [hBR'] at hz; simp at hz
      · rw [hRB] at hz; simp at hz
  intro x hx y hy h
  obtain ⟨x1, x2, x3, x4⟩ := mem x hx
  obtain ⟨y1, y2, y3, y4⟩ := mem y hy
  have := congrArg (fbrInv (a, b) (c, b) eB eR) h
  rwa [fbr_leftInv _ _ _ _ _ cfg.hRn hRes hBne x x1 x2 x3 x4,
    fbr_leftInv _ _ _ _ _ cfg.hRn hRes hBne y y1 y2 y3 y4] at this

/-- **The step FBR.**  The arms `em`, `ep` are consecutive in the edge list. -/
theorem stepFBR {post1 post2 : List Edge} (cfg : FBRCfg α β a b c tA tB tC pre post em ep eB eR)
    (hpost : post = post1 ++ em :: ep :: post2) :
    ColEq (gevs α β (pre ++ (a, b) :: post)) (gevs α β (pre ++ (a, c) :: (c, b) :: post)) := by
  have hstr : ∀ e ∈ pre ++ post1 ++ post2,
      gcode α β (pre ++ (a, c) :: (c, b) :: post) e =
        (gcode α β (pre ++ (a, b) :: post) e).map (GEv.rename (fbrN (a, b) (c, b) eB eR)) := by
    intro e he
    have hnd := cfg.hnd
    rw [hpost] at hnd
    have hnd2 : (em :: ep :: (pre ++ post1 ++ post2)).Nodup := by
      have h1 := List.nodup_middle.1 hnd
      have h2 : ((a, b) :: (pre ++ (post1 ++ em :: ep :: post2))).Perm ((a, b) :: em :: ep :: (pre ++ post1 ++ post2)) := by
        refine List.Perm.cons _ ?_
        have : pre ++ (post1 ++ em :: ep :: post2) = (pre ++ post1) ++ em :: ep :: post2 := by simp
        rw [this]
        exact (List.perm_middle.trans (List.Perm.cons _ List.perm_middle))
      exact (List.nodup_cons.1 (h2.nodup_iff.1 h1)).2
    have hem : e ≠ em := fun h => (List.nodup_cons.1 hnd2).1 (List.mem_cons_of_mem _ (h ▸ he))
    have hep : e ≠ ep := fun h => (List.nodup_cons.1 (List.nodup_cons.1 hnd2).2).1 (h ▸ he)
    have he' : e ∈ pre ++ post := by
      rw [hpost]
      rcases List.mem_append.1 he with h | h
      · rcases List.mem_append.1 h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    exact fbr_strand cfg e he' hem hep
  have hpair := fbr_pair cfg
  have harc := fbr_arc cfg
  have hinj := names_inj_FBR cfg
  subst hpost
  exact step_rename_pair α β pre post1 post2 (a, b) (a, c) (c, b) em ep _ hstr hpair harc hinj

end fbr

end Lean42
