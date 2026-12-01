/-
  Lean42.StepCLast -- the last step of the fan: the two path edges `B1 = (z, b*)` and `B2 = (b*, b)` are replaced by
  the edge `M = (z, b)` (DELTA_TO_R.md, section 3, case C-last).  The only strand in the triangle `(z, b*, b)` is the corner
  strand `g = (b, q)`, which crosses `B1`; after the step it is adjacent to `M`.  The crossing is the last event of `B1`
  and the first event of `g`: an R1 move (a removal).
-/
import Lean42.StepCFirst

namespace Lean42

section clast
variable {α β : ℚ} {a b c : Pt} {post2 : List Edge}

theorem sortPar_cons_min (F : List (ℚ × GEv CName)) (x : ℚ × GEv CName) (hF : (F.map Prod.fst).Nodup)
    (hlt : ∀ z ∈ F, x.1 < z.1) : sortPar (x :: F) = x :: sortPar F := by
  have := sortPar_append_lt [x] F (by simp) hF (by simpa using hlt)
  simpa [sortPar_eq_of_SS_perm (show SS [x] by simp [SS]) (List.Perm.refl _)] using this

/-- points of the corner strand between the corner `c` and its foot on `B` are in the open triangle -/
theorem corner_open_B (hO : Odet α β a b c ≠ 0) (u v : Pt) (hu : u = c) (xB : Xing)
    (hB : xing α β (u, v) (a, b) = some xB) (r : ℚ) (hr1 : 0 < r) (hr2 : r < xB.s) :
    0 < la α β a b c (lerp3 u v r) ∧ 0 < lb α β a b c (lerp3 u v r) ∧ 0 < lc α β a b c (lerp3 u v r) := by
  obtain ⟨sB, tB, aB, cB, rB⟩ := xing_B_data hO u v xB hB
  have hlbu : lb α β a b c u = 0 := by rw [hu]; exact lb_c
  have hlcu : lc α β a b c u = 1 := by rw [hu]; exact lc_c hO
  have hlau : la α β a b c u = 0 := by rw [hu]; exact la_c hO
  have lbB : lb α β a b c u + xB.s * (lb α β a b c v - lb α β a b c u) = xB.t := by rw [← lb_lerp, ← tB]
  have lcB : lc α β a b c u + xB.s * (lc α β a b c v - lc α β a b c u) = 0 := by rw [← lc_lerp]; exact cB
  have laB : la α β a b c u + xB.s * (la α β a b c v - la α β a b c u) = 1 - xB.t := by rw [← la_lerp]; exact aB
  have hxs : 0 < xB.s := rB.1
  set θ := r / xB.s with hθ
  have hθ0 : 0 < θ := div_pos hr1 hxs
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hxs]; exact hr2
  have hrθ : r = θ * xB.s := by rw [hθ]; field_simp
  rw [hlbu] at lbB
  rw [hlcu] at lcB
  rw [hlau] at laB
  refine ⟨?_, ?_, ?_⟩
  · have : la α β a b c (lerp3 u v r) = θ * (1 - xB.t) := by
      rw [la_lerp, hlau, hrθ]; linear_combination θ * laB
    rw [this]; exact mul_pos hθ0 (by linarith [rB.2.2.2])
  · have : lb α β a b c (lerp3 u v r) = θ * xB.t := by
      rw [lb_lerp, hlbu, hrθ]; linear_combination θ * lbB
    rw [this]; exact mul_pos hθ0 rB.2.2.1
  · have : lc α β a b c (lerp3 u v r) = 1 - θ := by
      rw [lc_lerp, hlcu, hrθ]; linear_combination θ * lcB
    rw [this]; linarith

/-- the hypotheses of the step C-last (the first path edge is first in the list) -/
structure CLastCfg (α β : ℚ) (a b c : Pt) (post2 : List Edge) (g : Edge) : Prop where
  hO : Odet α β a b c ≠ 0
  hnd : ((a, b) :: (b, c) :: g :: post2).Nodup
  hpd : ParDistinct α β ((a, b) :: (b, c) :: g :: post2)
  hpd' : ParDistinct α β ((a, c) :: g :: post2)
  hg1 : g.1 = c
  hgB : nonAdj g (a, b) = true ∧ (xing α β g (a, b)).isSome = true
  hzB : ∀ x : Xing, xing α β g (a, b) = some x →
    g.1 2 + x.s * (g.2 2 - g.1 2) ≠ (a, b).1 2 + x.t * ((a, b).2 2 - (a, b).1 2)
  hstr : ∀ e ∈ post2, ev1 α β e (a, b) = none ∧ ev1 α β e (b, c) = none ∧ ev1 α β e (a, c) = none
  hNF : ∀ f ∈ post2, g ≠ f → NoShared α β a b c g.1 g.2 f.1 f.2

theorem nonAdj_false_of_eq (e e' : Edge) (h : e.1 = e'.2) : nonAdj e e' = false := by
  unfold nonAdj; simp [h]

theorem nonAdj_false_of_eq' (e e' : Edge) (h : e.2 = e'.1) : nonAdj e e' = false := by
  unfold nonAdj; simp [h]

/-- **The step C-last.** -/
theorem stepCLast {g : Edge} (cfg : CLastCfg α β a b c post2 g) :
    ColEq (gevs α β ((a, b) :: (b, c) :: g :: post2)) (gevs α β ((a, c) :: g :: post2)) := by
  obtain ⟨hna, hB⟩ := cfg.hgB
  obtain ⟨xB, hxB⟩ := Option.isSome_iff_exists.1 hB
  have hEv := ev1_of_xing α β g (a, b) hna xB hxB
  have hbg := ev1_swap α β g (a, b) hna xB hxB (cfg.hzB xB hxB)
  set E : GEv CName := ⟨if xB.eOver then (g, (a, b)) else ((a, b), g), xB.eOver, xB.pos⟩ with hEdef
  set bg : GEv CName := ⟨if xB.eOver then (g, (a, b)) else ((a, b), g), !xB.eOver, xB.pos⟩ with hbgdef
  have hB1B2 : ev1 α β (a, b) (b, c) = none := ev1_adj' _ _ _ _ (nonAdj_false_of_eq' _ _ rfl)
  have hB2B1 : ev1 α β (b, c) (a, b) = none := ev1_adj' _ _ _ _ (nonAdj_false_of_eq _ _ rfl)
  have hgB2 : ev1 α β g (b, c) = none := ev1_adj' _ _ _ _ (nonAdj_false_of_eq _ _ cfg.hg1)
  have hB2g : ev1 α β (b, c) g = none := ev1_adj' _ _ _ _ (nonAdj_false_of_eq' _ _ cfg.hg1.symm)
  have hgM : ev1 α β g (a, c) = none := ev1_adj' _ _ _ _ (nonAdj_false_of_eq _ _ cfg.hg1)
  have hMg : ev1 α β (a, c) g = none := ev1_adj' _ _ _ _ (nonAdj_false_of_eq' _ _ cfg.hg1.symm)
  set F := evOn α β post2 g with hF
  have hevo : evOn α β ((a, b) :: (b, c) :: g :: post2) g = [(xB.s, E)] ++ F := by
    rw [evOn_cons, evOn_cons, evOn_cons, hEv, hgB2, ev1_self]; simp [hF]
  have hevn : evOn α β ((a, c) :: g :: post2) g = F := by
    rw [evOn_cons, evOn_cons, hgM, ev1_self]; simp [hF]
  have hnd1 := cfg.hpd g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [hevo] at hnd1
  have hFnd : (F.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append] at hnd1; exact hnd1.2.1
  have hB1not : (a, b) ∉ post2 := by
    intro h
    have := cfg.hnd
    rw [List.nodup_cons] at this
    exact this.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hgnot : g ∉ post2 := by
    intro h
    have := cfg.hnd
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at this
    exact this.2.2.1 h
  have hFgt : ∀ z ∈ F, xB.s < z.1 := by
    intro z hz
    obtain ⟨f, hf, hzf⟩ := evOn_mem _ _ _ _ _ hz
    obtain ⟨x, hnaf, hx, hzs, hz2⟩ := ev1_some_xing _ _ _ _ _ hzf
    have hef : g ≠ f := nonAdj_ne hnaf
    have hzmem : z ∈ evOn α β ((a, b) :: (b, c) :: g :: post2) g := by rw [hevo]; simp [hz]
    have hxm : (xB.s, E) ∈ evOn α β ((a, b) :: (b, c) :: g :: post2) g := by rw [hevo]; simp
    have hne : z.1 ≠ xB.s := by
      intro h
      have h0 := keys_inj _ (cfg.hpd g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) z (xB.s, E) hzmem hxm h
      have hz2' : z.2 = E := by rw [h0]
      rw [hz2] at hz2'
      have hcid := congrArg GEv.cid hz2'
      have hfn : f = (a, b) ∨ g = (a, b) := by
        refine name_clash g f _ x.eOver _ ?_ hcid
        simp only [hEdef]; cases xB.eOver <;> simp
      rcases hfn with h | h
      · exact hB1not (h ▸ hf)
      · exact nonAdj_ne hna h
    by_contra hcon; push_neg at hcon
    have hlt : z.1 < xB.s := lt_of_le_of_ne hcon hne
    have hx1 := (xing_params α β g f x hx).2.2
    have hopen := corner_open_B cfg.hO g.1 g.2 cfg.hg1 xB hxB z.1 (by rw [hzs]; exact hx1.1) hlt
    have hpt := xing_point α β g f x hx
    simp only [dP, dQ] at hpt
    rw [← prj_lerp3, ← prj_lerp3] at hpt
    rw [hzs] at hopen
    exact cfg.hNF f hf hef x.s x.t hx1.1 hx1.2.1 hx1.2.2.1 hx1.2.2.2 hpt hopen
  have hgcode_old : gcode α β ((a, b) :: (b, c) :: g :: post2) g = E :: (sortPar F).map Prod.snd := by
    unfold gcode; rw [hevo, List.singleton_append, sortPar_cons_min F (xB.s, E) hFnd hFgt]; rfl
  have hgcode_new : gcode α β ((a, c) :: g :: post2) g = (sortPar F).map Prod.snd := by
    unfold gcode; rw [hevn]
  have hstrE : ∀ e ∈ post2, gcode α β ((a, b) :: (b, c) :: g :: post2) e = gcode α β ((a, c) :: g :: post2) e := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := cfg.hstr e he
    unfold gcode
    simp only [evOn_cons, h1, h2, h3, Option.toList_none, List.nil_append]
  have hP : post2.flatMap (gcode α β ((a, b) :: (b, c) :: g :: post2)) = post2.flatMap (gcode α β ((a, c) :: g :: post2)) :=
    List.flatMap_congr hstrE
  have hB1code : gcode α β ((a, b) :: (b, c) :: g :: post2) (a, b) = [bg] := by
    unfold gcode
    have : evOn α β ((a, b) :: (b, c) :: g :: post2) (a, b) = [(xB.t, bg)] := by
      rw [evOn_cons, evOn_cons, evOn_cons, ev1_self, hB1B2, hbg]
      have : evOn α β post2 (a, b) = [] :=
        evOn_nil_of_none _ _ _ _ (fun f hf => ev1_none_symm _ _ _ _ (cfg.hstr f hf).1)
      rw [this]; simp
    rw [this]; simp [sortPar_single]
  have hB2code : gcode α β ((a, b) :: (b, c) :: g :: post2) (b, c) = [] := by
    unfold gcode
    have : evOn α β ((a, b) :: (b, c) :: g :: post2) (b, c) = [] := by
      rw [evOn_cons, evOn_cons, evOn_cons, hB2B1, ev1_self, hB2g]
      have : evOn α β post2 (b, c) = [] :=
        evOn_nil_of_none _ _ _ _ (fun f hf => ev1_none_symm _ _ _ _ (cfg.hstr f hf).2.1)
      rw [this]; simp
    rw [this]; simp [sortPar_nil]
  have hMcode : gcode α β ((a, c) :: g :: post2) (a, c) = [] := by
    unfold gcode
    have : evOn α β ((a, c) :: g :: post2) (a, c) = [] := by
      rw [evOn_cons, evOn_cons, ev1_self, hMg]
      have : evOn α β post2 (a, c) = [] :=
        evOn_nil_of_none _ _ _ _ (fun f hf => ev1_none_symm _ _ _ _ (cfg.hstr f hf).2.2)
      rw [this]; simp
    rw [this]; simp [sortPar_nil]
  have hG : gevs α β ((a, b) :: (b, c) :: g :: post2) =
      [] ++ bg :: E :: ((sortPar F).map Prod.snd ++ post2.flatMap (gcode α β ((a, c) :: g :: post2))) := by
    rw [gevs_eq, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, hB1code, hB2code, hgcode_old, hP]
    simp
  have hG' : gevs α β ((a, c) :: g :: post2) =
      [] ++ ((sortPar F).map Prod.snd ++ post2.flatMap (gcode α β ((a, c) :: g :: post2))) := by
    rw [gevs_eq, List.flatMap_cons, List.flatMap_cons, hMcode, hgcode_new]
  rw [hG, hG']
  refine colEq_R1 [] _ bg E (by simp [hEdef, hbgdef]) (by simp [hEdef, hbgdef]) ?_
  intro e he
  have hbgc : bg.cid = (g, (a, b)) ∨ bg.cid = ((a, b), g) := by
    simp only [hbgdef]; cases xB.eOver <;> simp
  have hnot : e.cid ≠ (g, (a, b)) ∧ e.cid ≠ ((a, b), g) := by
    simp only [List.nil_append, List.mem_append] at he
    rcases he with he | he
    · rw [List.mem_map] at he
      obtain ⟨⟨k, y⟩, hy, rfl⟩ := he
      obtain ⟨f, hf, hzf⟩ := evOn_mem _ _ _ _ _ ((sortPar_perm F).subset hy)
      have hfc := ev1_cid α β g f _ hzf
      have hfB' : f ≠ (a, b) := fun h => hB1not (h ▸ hf)
      have hfg' : f ≠ g := fun h => hgnot (h ▸ hf)
      rcases hfc with h | h <;> simp only at h <;> rw [h]
      · exact ⟨fun h' => hfB' (Prod.mk.inj h').2, fun h' => nonAdj_ne hna (Prod.mk.inj h').1⟩
      · exact ⟨fun h' => hfg' (Prod.mk.inj h').1, fun h' => hfB' (Prod.mk.inj h').1⟩
    · rw [List.mem_flatMap] at he
      obtain ⟨e1, he1, hw⟩ := he
      obtain ⟨f, hf, hc⟩ := gcode_cid _ _ _ _ _ hw
      have he1B : e1 ≠ (a, b) := fun h => hB1not (h ▸ he1)
      have he1g : e1 ≠ g := fun h => hgnot (h ▸ he1)
      rcases hc with h | h <;> rw [h]
      · exact ⟨fun h' => he1g (Prod.mk.inj h').1, fun h' => he1B (Prod.mk.inj h').1⟩
      · exact ⟨fun h' => he1B (Prod.mk.inj h').2, fun h' => he1g (Prod.mk.inj h').2⟩
  rcases hbgc with h | h <;> rw [h]
  · exact hnot.1
  · exact hnot.2

end clast

end Lean42
