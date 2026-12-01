/-
  Lean42.StepBisect -- the step S/V: an edge `B = (a, b)` is bisected at the point `c = a + μ (b - a)`
  (DELTA_TO_R.md, 2.7).  Every crossing with `B` becomes a crossing with `L = (a, c)` or `R = (c, b)`; the code only changes
  by a renaming.
-/
import Lean42.Bisect

namespace Lean42

section stepbisect
variable {α β : ℚ} {a b : Pt} {μ : ℚ} {post : List Edge}

/-- the renaming of the crossing names, where `sd e` is the half that the crossing with `e` goes to -/
def swD (B : Edge) (sd : Edge → Edge) (n : CName) : CName :=
  ((if n.1 = B then sd n.2 else n.1), (if n.2 = B then sd n.1 else n.2))

theorem swD_left (B : Edge) (sd : Edge → Edge) (e : Edge) (hne : e ≠ B) : swD B sd (e, B) = (e, sd e) := by
  simp [swD, hne]

theorem swD_right (B : Edge) (sd : Edge → Edge) (e : Edge) (hne : e ≠ B) : swD B sd (B, e) = (sd e, e) := by
  simp [swD, hne]

theorem swD_fix (B : Edge) (sd : Edge → Edge) (e f : Edge) (he : e ≠ B) (hf : f ≠ B) : swD B sd (e, f) = (e, f) := by
  simp [swD, he, hf]

/-- the inverse of `swD` on the names that occur -/
def swDInv (L R B : Edge) (n : CName) : CName :=
  ((if n.1 = L ∨ n.1 = R then B else n.1), (if n.2 = L ∨ n.2 = R then B else n.2))

theorem swD_leftInv (B L R : Edge) (sd : Edge → Edge) (hsd : ∀ z, sd z = L ∨ sd z = R) (es : List Edge)
    (hL : L ∉ es) (hR : R ∉ es) (n : CName) (h1 : n.1 ∈ es) (h2 : n.2 ∈ es) (hne : n.1 ≠ n.2) :
    swDInv L R B (swD B sd n) = n := by
  obtain ⟨x, y⟩ := n
  simp only at h1 h2 hne
  have hxLR : x ≠ L ∧ x ≠ R := ⟨fun h => hL (h ▸ h1), fun h => hR (h ▸ h1)⟩
  have hyLR : y ≠ L ∧ y ≠ R := ⟨fun h => hL (h ▸ h2), fun h => hR (h ▸ h2)⟩
  by_cases hxB : x = B
  · subst hxB
    have hyB : y ≠ x := fun h => hne h.symm
    simp only [swD, swDInv, if_true, hyB, if_false]
    rcases hsd y with h | h <;> simp [h, hyLR.1, hyLR.2]
  · by_cases hyB : y = B
    · subst hyB
      simp only [swD, swDInv, hxB, if_false, if_true]
      rcases hsd x with h | h <;> simp [h, hxLR.1, hxLR.2]
    · simp [swD, swDInv, hxB, hyB, hxLR.1, hxLR.2, hyLR.1, hyLR.2]

/-- the parameter on `B` of the crossing of `B` with the strand `e` -/
def kB (α β : ℚ) (B e : Edge) : ℚ := ((xing α β B e).map Xing.s).getD 0

/-- the half where the crossing with `e` goes to -/
def halfOf (α β : ℚ) (L R B : Edge) (μ : ℚ) (e : Edge) : Edge := if kB α β B e < μ then L else R

/-- the new parameter on the new path of the event with parameter `t` on `B` -/
def phiMu (μ t : ℚ) : ℚ := if t < μ then t / μ else 1 + (t - μ) / (1 - μ)

theorem phiMu_mono (μ : ℚ) (h0 : 0 < μ) (h1 : μ < 1) (t1 t2 : ℚ) (h : t1 < t2) : phiMu μ t1 < phiMu μ t2 := by
  unfold phiMu
  have h1μ : 0 < 1 - μ := by linarith
  by_cases a1 : t1 < μ <;> by_cases a2 : t2 < μ <;> simp only [a1, a2, if_true, if_false]
  · exact (div_lt_div_iff_of_pos_right h0).2 h
  · have : t1 / μ < 1 := by rw [div_lt_one h0]; exact a1
    have : 0 ≤ (t2 - μ) / (1 - μ) := div_nonneg (by linarith [not_lt.1 a2]) h1μ.le
    linarith
  · exact absurd (lt_trans h a2) a1
  · have : (t1 - μ) / (1 - μ) < (t2 - μ) / (1 - μ) := (div_lt_div_iff_of_pos_right h1μ).2 (by linarith)
    linarith

/-- **Data of a strand that crosses the left half.** -/
theorem bis_left_data (μ : ℚ) (h0 : 0 < μ) (h1 : μ < 1) (e : Edge) (σ : CName → CName)
    (hσ1 : σ (e, (a, b)) = (e, (a, lerp3 a b μ))) (hσ2 : σ ((a, b), e) = ((a, lerp3 a b μ), e))
    (hnaB : nonAdj e (a, b) = true) (hnaL : nonAdj e (a, lerp3 a b μ) = true) (x : Xing)
    (hx : xing α β e (a, b) = some x) (ht : x.t < μ)
    (hz : e.1 2 + x.s * (e.2 2 - e.1 2) ≠ (a, b).1 2 + x.t * ((a, b).2 2 - (a, b).1 2)) :
    ∃ (E bE : GEv CName) (y : Xing), xing α β e (a, lerp3 a b μ) = some y ∧ xing α β e (lerp3 a b μ, b) = none ∧
      ev1 α β e (a, b) = some (x.s, E) ∧ ev1 α β e (a, lerp3 a b μ) = some (x.s, E.rename σ) ∧
      ev1 α β (a, b) e = some (x.t, bE) ∧ ev1 α β (a, lerp3 a b μ) e = some (x.t / μ, bE.rename σ) ∧
      (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e)) ∧ (bE.cid = (e, (a, b)) ∨ bE.cid = ((a, b), e)) ∧
      (∃ y' : Xing, xing α β (a, b) e = some y' ∧ y'.s = x.t) := by
  obtain ⟨hL, -⟩ := xing_sub_L e a b μ h0 h1 x hx
  obtain ⟨y, hy, hys, hyt, hyo, hyp⟩ := hL ht
  have hnone := (xing_sub_R e a b μ h0 h1 x hx).2 ht.le
  have hEB := ev1_of_xing α β e (a, b) hnaB x hx
  have hEL := ev1_of_xing α β e (a, lerp3 a b μ) hnaL y hy
  have hbB := ev1_swap α β e (a, b) hnaB x hx hz
  have hzL : e.1 2 + y.s * (e.2 2 - e.1 2) ≠ (a, lerp3 a b μ).1 2 + y.t * ((a, lerp3 a b μ).2 2 - (a, lerp3 a b μ).1 2) := by
    rw [hys, hyt]
    simp only [lerp3_apply]
    have : a 2 + x.t / μ * (a 2 + μ * (b 2 - a 2) - a 2) = a 2 + x.t * (b 2 - a 2) := by field_simp; ring
    rw [this]; exact hz
  have hbL := ev1_swap α β e (a, lerp3 a b μ) hnaL y hy hzL
  obtain ⟨y', hy', hy's, -, -⟩ := xing_swap α β e (a, b) x hx hz
  refine ⟨⟨if x.eOver then (e, (a, b)) else ((a, b), e), x.eOver, x.pos⟩,
    ⟨if x.eOver then (e, (a, b)) else ((a, b), e), !x.eOver, x.pos⟩, y, hy, hnone, hEB, ?_, hbB, ?_, ?_, ?_, y', hy', hy's⟩
  · rw [hEL, hys, hyo, hyp]
    rw [er_rename_gen σ e (a, b) (a, lerp3 a b μ) hσ1 hσ2 x.eOver x.pos]
  · rw [hbL, hyt, hyo, hyp]
    rw [er_rename_gen2 σ e (a, b) (a, lerp3 a b μ) hσ1 hσ2 x.eOver (!x.eOver) x.pos]
  · cases x.eOver <;> simp
  · cases x.eOver <;> simp

/-- **Data of a strand that crosses the right half.** -/
theorem bis_right_data (μ : ℚ) (h0 : 0 < μ) (h1 : μ < 1) (e : Edge) (σ : CName → CName)
    (hσ1 : σ (e, (a, b)) = (e, (lerp3 a b μ, b))) (hσ2 : σ ((a, b), e) = ((lerp3 a b μ, b), e))
    (hnaB : nonAdj e (a, b) = true) (hnaR : nonAdj e (lerp3 a b μ, b) = true) (x : Xing)
    (hx : xing α β e (a, b) = some x) (ht : μ < x.t)
    (hz : e.1 2 + x.s * (e.2 2 - e.1 2) ≠ (a, b).1 2 + x.t * ((a, b).2 2 - (a, b).1 2)) :
    ∃ (E bE : GEv CName) (y : Xing), xing α β e (lerp3 a b μ, b) = some y ∧ xing α β e (a, lerp3 a b μ) = none ∧
      ev1 α β e (a, b) = some (x.s, E) ∧ ev1 α β e (lerp3 a b μ, b) = some (x.s, E.rename σ) ∧
      ev1 α β (a, b) e = some (x.t, bE) ∧ ev1 α β (lerp3 a b μ, b) e = some ((x.t - μ) / (1 - μ), bE.rename σ) ∧
      (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e)) ∧ (bE.cid = (e, (a, b)) ∨ bE.cid = ((a, b), e)) ∧
      (∃ y' : Xing, xing α β (a, b) e = some y' ∧ y'.s = x.t) := by
  obtain ⟨hR, -⟩ := xing_sub_R e a b μ h0 h1 x hx
  obtain ⟨y, hy, hys, hyt, hyo, hyp⟩ := hR ht
  have hnone := (xing_sub_L e a b μ h0 h1 x hx).2 ht.le
  have hEB := ev1_of_xing α β e (a, b) hnaB x hx
  have hER := ev1_of_xing α β e (lerp3 a b μ, b) hnaR y hy
  have hbB := ev1_swap α β e (a, b) hnaB x hx hz
  have h1μ : (1 - μ) ≠ 0 := by linarith
  have hzR : e.1 2 + y.s * (e.2 2 - e.1 2) ≠ (lerp3 a b μ, b).1 2 + y.t * ((lerp3 a b μ, b).2 2 - (lerp3 a b μ, b).1 2) := by
    rw [hys, hyt]
    simp only [lerp3_apply]
    have : a 2 + μ * (b 2 - a 2) + (x.t - μ) / (1 - μ) * (b 2 - (a 2 + μ * (b 2 - a 2))) = a 2 + x.t * (b 2 - a 2) := by
      field_simp; ring
    rw [this]; exact hz
  have hbR := ev1_swap α β e (lerp3 a b μ, b) hnaR y hy hzR
  obtain ⟨y', hy', hy's, -, -⟩ := xing_swap α β e (a, b) x hx hz
  refine ⟨⟨if x.eOver then (e, (a, b)) else ((a, b), e), x.eOver, x.pos⟩,
    ⟨if x.eOver then (e, (a, b)) else ((a, b), e), !x.eOver, x.pos⟩, y, hy, hnone, hEB, ?_, hbB, ?_, ?_, ?_, y', hy', hy's⟩
  · rw [hER, hys, hyo, hyp]
    rw [er_rename_gen σ e (a, b) (lerp3 a b μ, b) hσ1 hσ2 x.eOver x.pos]
  · rw [hbR, hyt, hyo, hyp]
    rw [er_rename_gen2 σ e (a, b) (lerp3 a b μ, b) hσ1 hσ2 x.eOver (!x.eOver) x.pos]
  · cases x.eOver <;> simp
  · cases x.eOver <;> simp

/-- the hypotheses of the bisection step (the bisected edge is first in the list) -/
structure BisCfg (α β : ℚ) (a b : Pt) (μ : ℚ) (post : List Edge) : Prop where
  h0 : 0 < μ
  h1 : μ < 1
  hab : a ≠ b
  hnd : ((a, b) :: post).Nodup
  hRn : (lerp3 a b μ, b) ∉ (a, b) :: post
  hLn : (a, lerp3 a b μ) ∉ (a, b) :: post
  hpd : ParDistinct α β ((a, b) :: post)
  hpd' : ParDistinct α β ((a, lerp3 a b μ) :: (lerp3 a b μ, b) :: post)
  hstr : ∀ e ∈ post,
    (ev1 α β e (a, b) = none ∧ ev1 α β e (a, lerp3 a b μ) = none ∧ ev1 α β e (lerp3 a b μ, b) = none) ∨
    (nonAdj e (a, b) = true ∧ nonAdj e (a, lerp3 a b μ) = true ∧ nonAdj e (lerp3 a b μ, b) = true ∧
      ∃ x : Xing, xing α β e (a, b) = some x ∧ x.t ≠ μ ∧
        e.1 2 + x.s * (e.2 2 - e.1 2) ≠ (a, b).1 2 + x.t * ((a, b).2 2 - (a, b).1 2))

/-- the three kinds of strands of the bisection step -/
def BisCls (α β : ℚ) (a b : Pt) (μ : ℚ) (σ : CName → CName) (e : Edge) : Prop :=
  (ev1 α β (a, b) e = none ∧ ev1 α β (a, lerp3 a b μ) e = none ∧ ev1 α β (lerp3 a b μ, b) e = none ∧
    ev1 α β e (a, b) = none ∧ ev1 α β e (a, lerp3 a b μ) = none ∧ ev1 α β e (lerp3 a b μ, b) = none) ∨
  (∃ (x : Xing) (E bE : GEv CName), x.t < μ ∧ ev1 α β e (a, b) = some (x.s, E) ∧
    ev1 α β e (a, lerp3 a b μ) = some (x.s, E.rename σ) ∧ ev1 α β e (lerp3 a b μ, b) = none ∧
    ev1 α β (a, b) e = some (x.t, bE) ∧ ev1 α β (a, lerp3 a b μ) e = some (x.t / μ, bE.rename σ) ∧
    ev1 α β (lerp3 a b μ, b) e = none ∧ 0 < x.t ∧ (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e)) ∧
    (bE.cid = (e, (a, b)) ∨ bE.cid = ((a, b), e))) ∨
  (∃ (x : Xing) (E bE : GEv CName), μ < x.t ∧ ev1 α β e (a, b) = some (x.s, E) ∧
    ev1 α β e (lerp3 a b μ, b) = some (x.s, E.rename σ) ∧ ev1 α β e (a, lerp3 a b μ) = none ∧
    ev1 α β (a, b) e = some (x.t, bE) ∧ ev1 α β (lerp3 a b μ, b) e = some ((x.t - μ) / (1 - μ), bE.rename σ) ∧
    ev1 α β (a, lerp3 a b μ) e = none ∧ x.t < 1 ∧ (E.cid = (e, (a, b)) ∨ E.cid = ((a, b), e)) ∧
    (bE.cid = (e, (a, b)) ∨ bE.cid = ((a, b), e)))

theorem bis_cls (cfg : BisCfg α β a b μ post) (e : Edge) (he : e ∈ post) :
    BisCls α β a b μ (swD (a, b) (halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ)) e := by
  rcases cfg.hstr e he with ⟨h1, h2, h3⟩ | ⟨hnaB, hnaL, hnaR, x, hx, hxt, hz⟩
  · exact Or.inl ⟨ev1_none_symm _ _ _ _ h1, ev1_none_symm _ _ _ _ h2, ev1_none_symm _ _ _ _ h3, h1, h2, h3⟩
  · obtain ⟨y', hy', hy's, -, -⟩ := xing_swap α β e (a, b) x hx hz
    have hk : kB α β (a, b) e = x.t := by simp [kB, hy', hy's]
    have hr := (xing_params α β e (a, b) x hx).2.2
    rcases lt_or_gt_of_ne hxt with hlt | hgt
    · have hsd : halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ e = (a, lerp3 a b μ) := by
        simp [halfOf, hk, hlt]
      obtain ⟨E, bE, y, hy, hnone, hE1, hE2, hb1, hb2, hc1, hc2, -⟩ :=
        bis_left_data μ cfg.h0 cfg.h1 e (swD (a, b) (halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ)) (by
          rw [swD_left _ _ _ (nonAdj_ne hnaB), hsd]) (by rw [swD_right _ _ _ (nonAdj_ne hnaB), hsd]) hnaB hnaL x hx hlt hz
      exact Or.inr (Or.inl ⟨x, E, bE, hlt, hE1, hE2, ev1_none_of_xing _ _ _ _ hnone, hb1, hb2,
        ev1_none_symm _ _ _ _ (ev1_none_of_xing _ _ _ _ hnone), hr.2.2.1, hc1, hc2⟩)
    · have hsd : halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ e = (lerp3 a b μ, b) := by
        simp [halfOf, hk, not_lt.2 hgt.le]
      obtain ⟨E, bE, y, hy, hnone, hE1, hE2, hb1, hb2, hc1, hc2, -⟩ :=
        bis_right_data μ cfg.h0 cfg.h1 e (swD (a, b) (halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ)) (by
          rw [swD_left _ _ _ (nonAdj_ne hnaB), hsd]) (by rw [swD_right _ _ _ (nonAdj_ne hnaB), hsd]) hnaB hnaR x hx hgt hz
      exact Or.inr (Or.inr ⟨x, E, bE, hgt, hE1, hE2, ev1_none_of_xing _ _ _ _ hnone, hb1, hb2,
        ev1_none_symm _ _ _ _ (ev1_none_of_xing _ _ _ _ hnone), hr.2.2.2, hc1, hc2⟩)

theorem bis_strand (cfg : BisCfg α β a b μ post) (e : Edge) (he : e ∈ post) :
    gcode α β ((a, lerp3 a b μ) :: (lerp3 a b μ, b) :: post) e =
      (gcode α β ((a, b) :: post) e).map
        (GEv.rename (swD (a, b) (halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ))) := by
  set σ := swD (a, b) (halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ) with hσ
  have Bn : (a, b) ∉ post := fun h => (List.nodup_cons.1 cfg.hnd).1 h
  have hfB : ∀ f ∈ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have hes : e ∈ [] ++ (a, b) :: post := List.mem_cons_of_mem _ he
  have hes' : e ∈ [] ++ (a, lerp3 a b μ) :: (lerp3 a b μ, b) :: post :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
  have hnd1 := cfg.hpd e hes
  have hnd2 := cfg.hpd' e hes'
  have hfix : ∀ z ∈ evOn α β [] e ++ evOn α β post e, z.2.rename σ = z.2 := by
    intro z hz
    rcases List.mem_append.1 hz with h | h
    · simp [evOn] at h
    · obtain ⟨f, hf, hc⟩ := evOn_cid _ _ _ _ _ h
      exact rename_fix_gen σ e f z.2 hc (swD_fix _ _ _ _ (hfB e he) (hfB f hf)) (swD_fix _ _ _ _ (hfB f hf) (hfB e he))
  rcases bis_cls cfg e he with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨x, E, bE, hxt, hE1, hE2, hE3, hb1, hb2, hb3, hx0, hEc, hbc⟩ |
      ⟨x, E, bE, hxt, hE1, hE2, hE3, hb1, hb2, hb3, hx1, hEc, hbc⟩
  · exact strand_none_code α β [] post (a, b) (a, lerp3 a b μ) (lerp3 a b μ, b) e hnd1 hnd2 h4 h5 h6 _ hfix
  · refine strand_map α β [] post (a, b) (a, lerp3 a b μ) (lerp3 a b μ, b) e hnd1 hnd2 ?_ _ hfix ?_
    · intro z hz
      rw [hE1, hE2, hE3]
      simp only [Option.toList_some, Option.toList_none, List.append_nil, sortPar_single, List.mem_singleton, forall_eq]
      have hzf : ∃ f ∈ post, ev1 α β e f = some z := by
        rcases List.mem_append.1 hz with h | h
        · simp [evOn] at h
        · exact evOn_mem _ _ _ _ _ h
      obtain ⟨f, hf, hzf⟩ := hzf
      obtain ⟨xx, hnaf, hx, hzs, hz2⟩ := ev1_some_xing _ _ _ _ _ hzf
      have hzmem : z ∈ evOn α β ([] ++ (a, b) :: post) e :=
        mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ (by unfold evOn; rw [List.mem_filterMap]; exact ⟨f, hf, hzf⟩))
      have hEmem : (x.s, E) ∈ evOn α β ([] ++ (a, b) :: post) e :=
        mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_head _ _ _ _ _ _ hE1)
      have hne : z.1 ≠ x.s := by
        intro h
        have h0 := keys_inj _ hnd1 z (x.s, E) hzmem hEmem h
        have hz2' : z.2 = E := by rw [h0]
        rw [hz2] at hz2'
        have hcid := congrArg GEv.cid hz2'
        have hfn : f = (a, b) ∨ e = (a, b) := name_clash e f _ xx.eOver _ hEc hcid
        rcases hfn with h | h
        · exact hfB f hf h
        · exact hfB e he h
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, h⟩
      · exact Or.inr ⟨h, h⟩
    · rw [hE1, hE2, hE3]; simp [sortPar_single]; try rfl
  · refine strand_map α β [] post (a, b) (a, lerp3 a b μ) (lerp3 a b μ, b) e hnd1 hnd2 ?_ _ hfix ?_
    · intro z hz
      rw [hE1, hE2, hE3]
      simp only [Option.toList_some, Option.toList_none, List.nil_append, sortPar_single, List.mem_singleton, forall_eq]
      have hzf : ∃ f ∈ post, ev1 α β e f = some z := by
        rcases List.mem_append.1 hz with h | h
        · simp [evOn] at h
        · exact evOn_mem _ _ _ _ _ h
      obtain ⟨f, hf, hzf⟩ := hzf
      obtain ⟨xx, hnaf, hx, hzs, hz2⟩ := ev1_some_xing _ _ _ _ _ hzf
      have hzmem : z ∈ evOn α β ([] ++ (a, b) :: post) e :=
        mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ (by unfold evOn; rw [List.mem_filterMap]; exact ⟨f, hf, hzf⟩))
      have hEmem : (x.s, E) ∈ evOn α β ([] ++ (a, b) :: post) e :=
        mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_head _ _ _ _ _ _ hE1)
      have hne : z.1 ≠ x.s := by
        intro h
        have h0 := keys_inj _ hnd1 z (x.s, E) hzmem hEmem h
        have hz2' : z.2 = E := by rw [h0]
        rw [hz2] at hz2'
        have hcid := congrArg GEv.cid hz2'
        have hfn : f = (a, b) ∨ e = (a, b) := name_clash e f _ xx.eOver _ hEc hcid
        rcases hfn with h | h
        · exact hfB f hf h
        · exact hfB e he h
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, h⟩
      · exact Or.inr ⟨h, h⟩
    · rw [hE1, hE2, hE3]; simp [sortPar_single]; try rfl

theorem bis_arc (cfg : BisCfg α β a b μ post) :
    gcode α β ((a, lerp3 a b μ) :: (lerp3 a b μ, b) :: post) (a, lerp3 a b μ) ++
      gcode α β ((a, lerp3 a b μ) :: (lerp3 a b μ, b) :: post) (lerp3 a b μ, b) =
    (gcode α β ((a, b) :: post) (a, b)).map
      (GEv.rename (swD (a, b) (halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ))) := by
  set σ := swD (a, b) (halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ) with hσ
  have hcls := bis_cls cfg
  have hLR : nonAdj (a, lerp3 a b μ) (lerp3 a b μ, b) = false := nonAdj_false_of_eq' _ _ rfl
  have hRL : nonAdj (lerp3 a b μ, b) (a, lerp3 a b μ) = false := nonAdj_false_of_eq _ _ rfl
  refine arc_unified α β [] post (a, b) (a, lerp3 a b μ) (lerp3 a b μ, b) hLR hRL
    (fun z => (phiMu μ z.1, z.2.rename σ)) (GEv.rename σ) (fun z => rfl) ?_ ?_
    (cfg.hpd _ List.mem_cons_self) (cfg.hpd' _ List.mem_cons_self)
    (cfg.hpd' _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ ?_
  · intro e he
    rcases hcls e he with ⟨h1, h2, h3, -, -, -⟩ | ⟨x, E, bE, hxt, hE1, hE2, hE3, hb1, hb2, hb3, hx0, hEc, hbc⟩ |
        ⟨x, E, bE, hxt, hE1, hE2, hE3, hb1, hb2, hb3, hx1, hEc, hbc⟩
    · rw [h1, h2, h3]; simp
    · rw [hb1, hb2, hb3]
      simp only [Option.toList_some, Option.toList_none, List.map_cons, List.map_nil, List.append_nil, phiMu, hxt, if_true]
      try rfl
    · rw [hb1, hb2, hb3]
      simp only [Option.toList_some, Option.toList_none, List.map_cons, List.map_nil, List.nil_append, shift1, phiMu,
        not_lt.2 hxt.le, if_false]
      try rw [add_comm]
      try rfl
  · intro x hx y hy hxy
    simp only [phiMu_mono μ cfg.h0 cfg.h1 _ _ hxy]
  · -- events on `L`
    intro z hz
    rw [evOn_new _ _ [] post (a, lerp3 a b μ) (lerp3 a b μ, b) (a, lerp3 a b μ) (ev1_self _ _ _) (ev1_adj' _ _ _ _ hLR)] at hz
    obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hz
    have hf' : f ∈ post := by simpa using hf
    rcases hcls f hf' with ⟨h1, h2, h3, -, -, -⟩ | ⟨x, E, bE, hxt, hE1, hE2, hE3, hb1, hb2, hb3, hx0, hEc, hbc⟩ |
        ⟨x, E, bE, hxt, hE1, hE2, hE3, hb1, hb2, hb3, hx1, hEc, hbc⟩
    · rw [h2] at h; simp at h
    · rw [hb2] at h
      have := Option.some.inj h
      rw [← this]
      simp only
      rw [div_lt_one cfg.h0]; exact hxt
    · rw [hb3] at h; simp at h
  · -- events on `R`
    intro z hz
    rw [evOn_new _ _ [] post (a, lerp3 a b μ) (lerp3 a b μ, b) (lerp3 a b μ, b) (ev1_adj' _ _ _ _ hRL) (ev1_self _ _ _)] at hz
    obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hz
    have hf' : f ∈ post := by simpa using hf
    rcases hcls f hf' with ⟨h1, h2, h3, -, -, -⟩ | ⟨x, E, bE, hxt, hE1, hE2, hE3, hb1, hb2, hb3, hx0, hEc, hbc⟩ |
        ⟨x, E, bE, hxt, hE1, hE2, hE3, hb1, hb2, hb3, hx1, hEc, hbc⟩
    · rw [h3] at h; simp at h
    · rw [hb3] at h; simp at h
    · rw [hb2] at h
      have := Option.some.inj h
      rw [← this]
      simp only
      exact div_pos (by linarith) (by linarith [cfg.h1])

/-- **The bisection step.** -/
theorem stepBisect (cfg : BisCfg α β a b μ post) :
    ColEq (gevs α β ((a, b) :: post)) (gevs α β ((a, lerp3 a b μ) :: (lerp3 a b μ, b) :: post)) := by
  have hLB : (a, lerp3 a b μ) ∉ (a, b) :: post := cfg.hLn
  have hsd : ∀ z, halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ z = (a, lerp3 a b μ) ∨
      halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ z = (lerp3 a b μ, b) := by
    intro z; unfold halfOf; split_ifs <;> simp
  refine step_rename α β [] post (a, b) (a, lerp3 a b μ) (lerp3 a b μ, b)
    (swD (a, b) (halfOf α β (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b) μ)) (fun e he => bis_strand cfg e he)
    (bis_arc cfg) ?_
  intro x hx y hy h
  have mem : ∀ n ∈ names (gevs α β ((a, b) :: post)), n.1 ∈ (a, b) :: post ∧ n.2 ∈ (a, b) :: post ∧ n.1 ≠ n.2 := by
    intro n hn
    rw [names_mem] at hn
    obtain ⟨ev, hev, rfl⟩ := hn
    exact ⟨(gevs_cid_mem _ _ _ ev hev).1, (gevs_cid_mem _ _ _ ev hev).2, gevs_cid_ne _ _ _ ev hev⟩
  have h1 := mem x hx
  have h2 := mem y hy
  have := congrArg (swDInv (a, lerp3 a b μ) (lerp3 a b μ, b) (a, b)) h
  rw [swD_leftInv _ _ _ _ hsd _ hLB cfg.hRn x h1.1 h1.2.1 h1.2.2,
    swD_leftInv _ _ _ _ hsd _ hLB cfg.hRn y h2.1 h2.2.1 h2.2.2] at this
  exact this

end stepbisect

end Lean42
