/-
  Lean42.StepA0 -- the elementary step of the fan in which the turning ray sweeps over passive chords only
  (DELTA_TO_R.md, section 3, case A0).  The code changes by the renaming `B -> R` of the crossings of the passive strands.
-/
import Lean42.Order

namespace Lean42

theorem xing_isSome_symm (a b : ℚ) (e e' : Edge) : (xing a b e' e).isSome ↔ (xing a b e e').isSome := by
  rw [xing_isSome_iff, xing_isSome_iff]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩)

theorem xing_none_symm (a b : ℚ) (e e' : Edge) (h : xing a b e e' = none) : xing a b e' e = none := by
  have : ¬ (xing a b e' e).isSome := by
    rw [xing_isSome_symm, h]; simp
  cases hx : xing a b e' e with
  | none => rfl
  | some x => rw [hx] at this; simp at this

theorem ev1_none_symm (a b : ℚ) (e e' : Edge) (h : ev1 a b e e' = none) : ev1 a b e' e = none := by
  unfold ev1 at h ⊢
  by_cases hna : nonAdj e e' = true
  · rw [if_pos hna] at h
    have hx : xing a b e e' = none := by
      unfold evFrom at h
      cases hx : xing a b e e' with
      | none => rfl
      | some x => rw [hx] at h; simp at h
    have hna' : nonAdj e' e = true := by rw [nonAdj_symm]; exact hna
    rw [if_pos hna']
    unfold evFrom
    rw [xing_none_symm a b e e' hx]; rfl
  · have hna' : ¬ nonAdj e' e = true := by rw [nonAdj_symm]; exact hna
    rw [if_neg hna']

theorem evOn_mem (a b : ℚ) (es : List Edge) (e : Edge) (z : ℚ × GEv CName) (hz : z ∈ evOn a b es e) :
    ∃ f ∈ es, ev1 a b e f = some z := by
  unfold evOn at hz
  rw [List.mem_filterMap] at hz
  exact hz

theorem evOn_cid (a b : ℚ) (es : List Edge) (e : Edge) (z : ℚ × GEv CName) (hz : z ∈ evOn a b es e) :
    ∃ f ∈ es, z.2.cid = (e, f) ∨ z.2.cid = (f, e) := by
  obtain ⟨f, hf, h⟩ := evOn_mem a b es e z hz
  exact ⟨f, hf, ev1_cid a b e f z h⟩

/-- the renaming `B -> R` does not change an event between two edges that are not `B` -/
theorem rename_fix (B R e f : Edge) (z : GEv CName) (hz : z.cid = (e, f) ∨ z.cid = (f, e))
    (he : e ≠ B) (hf : f ≠ B) : z.rename (swapN B R) = z := by
  obtain ⟨c, o, p⟩ := z
  simp only [GEv.rename, swapN, swapE]
  rcases hz with h | h <;> (simp only at h; rw [h]; simp [he, hf])

theorem swapE_inj (B R : Edge) (es : List Edge) (hR : R ∉ es) (x y : Edge) (hx : x ∈ es) (hy : y ∈ es)
    (h : swapE B R x = swapE B R y) : x = y := by
  unfold swapE at h
  by_cases hxB : x = B <;> by_cases hyB : y = B
  · rw [hxB, hyB]
  · rw [if_pos hxB, if_neg hyB] at h; subst h; exact absurd hy hR
  · rw [if_neg hxB, if_pos hyB] at h; subst h; exact absurd hx hR
  · rw [if_neg hxB, if_neg hyB] at h; exact h

theorem ev1_some_xing (a b : ℚ) (e f : Edge) (z : ℚ × GEv CName) (h : ev1 a b e f = some z) :
    ∃ x, nonAdj e f = true ∧ xing a b e f = some x ∧ z.1 = x.s ∧ z.2 = ⟨if x.eOver then (e, f) else (f, e), x.eOver, x.pos⟩ := by
  unfold ev1 at h
  by_cases hna : nonAdj e f = true
  · rw [if_pos hna] at h
    unfold evFrom at h
    cases hx : xing a b e f with
    | none => rw [hx] at h; simp at h
    | some x =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨x, hna, rfl, rfl, rfl⟩
  · rw [if_neg hna] at h; simp at h

theorem mem_evOn_left (a b : ℚ) (X Y : List Edge) (e : Edge) (z : ℚ × GEv CName) (h : z ∈ evOn a b X e) :
    z ∈ evOn a b (X ++ Y) e := by
  rw [evOn_append]; exact List.mem_append_left _ h

theorem mem_evOn_right (a b : ℚ) (X Y : List Edge) (e : Edge) (z : ℚ × GEv CName) (h : z ∈ evOn a b Y e) :
    z ∈ evOn a b (X ++ Y) e := by
  rw [evOn_append]; exact List.mem_append_right _ h

theorem mem_evOn_cons_head (a b : ℚ) (x : Edge) (Y : List Edge) (e : Edge) (z : ℚ × GEv CName)
    (h : ev1 a b e x = some z) : z ∈ evOn a b (x :: Y) e := by
  rw [evOn_cons, h]; simp

theorem mem_evOn_cons_tail (a b : ℚ) (x : Edge) (Y : List Edge) (e : Edge) (z : ℚ × GEv CName)
    (h : z ∈ evOn a b Y e) : z ∈ evOn a b (x :: Y) e := by
  rw [evOn_cons]; exact List.mem_append_right _ h

theorem keys_inj (l : List (ℚ × GEv CName)) (hnd : (l.map Prod.fst).Nodup) (z z' : ℚ × GEv CName)
    (hz : z ∈ l) (hz' : z' ∈ l) (h : z.1 = z'.1) : z = z' :=
  List.inj_on_of_nodup_map hnd hz hz' h

section a0
variable {α β : ℚ} {a b c tA tB tC : Pt} {pre post : List Edge}

/-- a passive strand: it crosses `B` and `R` (and is not adjacent to them), and it does not meet the Delta-triangle -/
def PassiveAt (α β : ℚ) (a b c tA tB tC : Pt) (e : Edge) : Prop :=
  nonAdj e (a, b) = true ∧ nonAdj e (c, b) = true ∧ (xing α β e (a, b)).isSome ∧ (xing α β e (c, b)).isSome ∧
    Free α β tA tB tC e.1 e.2

theorem sortPar_nil : sortPar ([] : List (ℚ × GEv CName)) = [] := by simp [sortPar]
theorem sortPar_single (z : ℚ × GEv CName) : sortPar [z] = [z] := by simp [sortPar]

theorem not_mem_of_nodup_mid {pre post : List Edge} {B : Edge} (h : (pre ++ B :: post).Nodup) : B ∉ pre ++ post := by
  rw [List.nodup_middle] at h
  exact (List.nodup_cons.1 h).1

theorem er_rename (e B R : Edge) (hne : e ≠ B) (o p : Bool) :
    (⟨if o then (e, R) else (R, e), o, p⟩ : GEv CName) =
      (⟨if o then (e, B) else (B, e), o, p⟩ : GEv CName).rename (swapN B R) := by
  cases o <;> simp [GEv.rename, swapN, swapE, hne]

/-- **The code of a strand in the step A0 is renamed.** -/
theorem a0_strand (hO : Odet α β a b c ≠ 0) (pre post : List Edge)
    (hnd : (pre ++ (a, b) :: post).Nodup) (hRn : (c, b) ∉ pre ++ (a, b) :: post)
    (hpd : ParDistinct α β (pre ++ (a, b) :: post)) (hpd' : ParDistinct α β (pre ++ (a, c) :: (c, b) :: post))
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ x : Pt, 0 ≤ la α β a b c x → 0 ≤ lb α β a b c x → 0 ≤ lc α β a b c x → InDrawn α β tA tB tC x)
    (e : Edge) (he : e ∈ pre ++ post) (hL : ev1 α β e (a, c) = none)
    (hcase : (ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e)
    (hNF : ∀ f ∈ pre ++ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2) :
    gcode α β (pre ++ (a, c) :: (c, b) :: post) e =
      (gcode α β (pre ++ (a, b) :: post) e).map (GEv.rename (swapN (a, b) (c, b))) := by
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid hnd
  have heB : e ≠ (a, b) := fun h => Bn (h ▸ he)
  have hfB : ∀ f ∈ pre ++ post, f ≠ (a, b) := fun f hf h => Bn (h ▸ hf)
  have hFfix : ∀ z ∈ evOn α β pre e ++ evOn α β post e, z.2.rename (swapN (a, b) (c, b)) = z.2 := by
    intro z hz
    rcases List.mem_append.1 hz with h | h
    · obtain ⟨f, hf, hc⟩ := evOn_cid _ _ _ _ _ h
      exact rename_fix _ _ e f z.2 hc heB (hfB f (List.mem_append_left _ hf))
    · obtain ⟨f, hf, hc⟩ := evOn_cid _ _ _ _ _ h
      exact rename_fix _ _ e f z.2 hc heB (hfB f (List.mem_append_right _ hf))
  have hmapid : ∀ l : List (GEv CName), (∀ x ∈ l, ∃ z ∈ evOn α β pre e ++ evOn α β post e, z.2 = x) →
      l.map (GEv.rename (swapN (a, b) (c, b))) = l := by
    intro l hl
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id l)
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hl x hx
    exact hFfix z hz
  have hes : e ∈ pre ++ (a, b) :: post := by
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hes' : e ∈ pre ++ (a, c) :: (c, b) :: post := by
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hnd1 := hpd e hes
  have hnd2 := hpd' e hes'
  rcases hcase with ⟨h1, h2⟩ | hp
  · obtain ⟨A, C, hmem, g1, g2⟩ := strand_surgery α β pre post (a, b) (a, c) (c, b) e hnd1 hnd2 (by
      intro z _
      left
      rw [h1, h2, hL]
      simp [sortPar_nil])
    rw [h1] at g1
    rw [hL, h2] at g2
    simp only [Option.toList_none, List.nil_append, List.map_nil, List.append_nil, sortPar_nil] at g1 g2
    rw [g1, g2, List.map_append, hmapid A (fun x hx => hmem x (List.mem_append_left _ hx)),
      hmapid C (fun x hx => hmem x (List.mem_append_right _ hx))]
  · obtain ⟨hnaB, hnaR, hB, hR, hfr⟩ := hp
    obtain ⟨xB, xR, hxB, hxR, hov, hps⟩ := passive_ev hO e.1 e.2 hnaB hnaR hB hR hpa hpb hpc hdr hfr
    have hBe := ev1_of_xing α β e (a, b) hnaB xB hxB
    have hRe := ev1_of_xing α β e (c, b) hnaR xR hxR
    have hne : e ≠ (a, b) := nonAdj_ne hnaB
    have hRO : (c, b) ∉ pre ++ post := fun h => hRn (by
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
    set EB : GEv CName := ⟨if xB.eOver then (e, (a, b)) else ((a, b), e), xB.eOver, xB.pos⟩ with hEB
    have hER : (⟨if xR.eOver then (e, (c, b)) else ((c, b), e), xR.eOver, xR.pos⟩ : GEv CName) =
        EB.rename (swapN (a, b) (c, b)) := by
      rw [hov, hps]
      exact er_rename e (a, b) (c, b) hne xB.eOver xB.pos
    rw [hER] at hRe
    have hsep : ∀ z ∈ evOn α β pre e ++ evOn α β post e,
        ((∀ n ∈ (ev1 α β e (a, b)).toList, z.1 < n.1) ∧
          (∀ n ∈ sortPar ((ev1 α β e (a, c)).toList ++ (ev1 α β e (c, b)).toList), z.1 < n.1)) ∨
        ((∀ n ∈ (ev1 α β e (a, b)).toList, n.1 < z.1) ∧
          (∀ n ∈ sortPar ((ev1 α β e (a, c)).toList ++ (ev1 α β e (c, b)).toList), n.1 < z.1)) := by
      intro z hz
      rw [hBe, hL, hRe]
      simp only [Option.toList_some, Option.toList_none, List.nil_append, sortPar_single, List.mem_singleton,
        forall_eq]
      obtain ⟨f, hf, hzf⟩ : ∃ f ∈ pre ++ post, ev1 α β e f = some z := by
        rcases List.mem_append.1 hz with h | h
        · obtain ⟨f, hf, h'⟩ := evOn_mem _ _ _ _ _ h; exact ⟨f, List.mem_append_left _ hf, h'⟩
        · obtain ⟨f, hf, h'⟩ := evOn_mem _ _ _ _ _ h; exact ⟨f, List.mem_append_right _ hf, h'⟩
      obtain ⟨x, hnaf, hx, hzs, hz2⟩ := ev1_some_xing _ _ _ _ _ hzf
      have hef : e ≠ f := nonAdj_ne hnaf
      have hgap := passive_gap hO e.1 e.2 xB xR hxB hxR f x hx (hNF f hf hef)
      have hzmemB : z ∈ evOn α β (pre ++ (a, b) :: post) e := by
        rcases List.mem_append.1 hz with h | h
        · exact mem_evOn_left _ _ _ _ _ _ h
        · exact mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ h)
      have hEBmem : (xB.s, EB) ∈ evOn α β (pre ++ (a, b) :: post) e :=
        mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_head _ _ _ _ _ _ hBe)
      have hzmemR : z ∈ evOn α β (pre ++ (a, c) :: (c, b) :: post) e := by
        rcases List.mem_append.1 hz with h | h
        · exact mem_evOn_left _ _ _ _ _ _ h
        · exact mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ h))
      have hERmem : (xR.s, EB.rename (swapN (a, b) (c, b))) ∈ evOn α β (pre ++ (a, c) :: (c, b) :: post) e :=
        mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ (mem_evOn_cons_head _ _ _ _ _ _ hRe))
      have hz1 : z.1 ≠ xB.s := by
        intro h
        have h0 := keys_inj _ hnd1 z (xB.s, EB) hzmemB hEBmem h
        have hz2' : z.2 = EB := by rw [h0]
        rw [hz2] at hz2'
        have hcid := congrArg GEv.cid hz2'
        have hfn : f = (a, b) ∨ e = (a, b) := by
          cases hxo : x.eOver <;> cases hbo : xB.eOver <;> simp [hEB, hxo, hbo] at hcid <;> tauto
        rcases hfn with h | h
        · exact hfB f hf h
        · exact hne h
      have hz1' : z.1 ≠ xR.s := by
        intro h
        have h0 := keys_inj _ hnd2 z (xR.s, EB.rename (swapN (a, b) (c, b))) hzmemR hERmem h
        have hz2' : z.2 = EB.rename (swapN (a, b) (c, b)) := by rw [h0]
        rw [hz2] at hz2'
        have hcid := congrArg GEv.cid hz2'
        have hfn : f = (c, b) ∨ e = (c, b) := by
          cases hxo : x.eOver <;> cases hbo : xB.eOver <;>
            simp [hEB, GEv.rename, swapN, swapE, hne, hxo, hbo] at hcid <;> tauto
        rcases hfn with h | h
        · exact hRO (h ▸ hf)
        · exact hRO (h ▸ he)
      rw [← hzs] at hgap
      rcases lt_or_gt_of_ne hz1 with h1 | h1 <;> rcases lt_or_gt_of_ne hz1' with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd ⟨lt_of_le_of_lt (min_le_right _ _) h2, lt_of_lt_of_le h1 (le_max_left _ _)⟩ hgap
      · exact absurd ⟨lt_of_le_of_lt (min_le_left _ _) h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩ hgap
      · exact Or.inr ⟨h1, h2⟩
    obtain ⟨A, C, hmem, g1, g2⟩ := strand_surgery α β pre post (a, b) (a, c) (c, b) e hnd1 hnd2 hsep
    rw [hBe] at g1
    rw [hL, hRe] at g2
    simp only [Option.toList_some, Option.toList_none, List.nil_append, sortPar_single, List.map_cons,
      List.map_nil] at g1 g2
    rw [g1, g2]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [hmapid A (fun x hx => hmem x (List.mem_append_left _ hx)),
      hmapid C (fun x hx => hmem x (List.mem_append_right _ hx))]

/-- **The events of a passive strand on the arc.**  The crossing of the strand with `B` and with `R` give events on
    `B` and on `R`; the second is the first renamed. -/
theorem passive_arc (hO : Odet α β a b c ≠ 0) (e : Edge)
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ x : Pt, 0 ≤ la α β a b c x → 0 ≤ lb α β a b c x → 0 ≤ lc α β a b c x → InDrawn α β tA tB tC x)
    (hp : PassiveAt α β a b c tA tB tC e) :
    ∃ xB xR : Xing, ∃ E' : GEv CName, xing α β e (a, b) = some xB ∧ xing α β e (c, b) = some xR ∧
      ev1 α β (a, b) e = some (xB.t, E') ∧ ev1 α β (c, b) e = some (xR.t, E'.rename (swapN (a, b) (c, b))) ∧
      (∃ y : Xing, xing α β (c, b) e = some y ∧ y.s = xR.t) := by
  obtain ⟨hnaB, hnaR, hB, hR, hfr⟩ := hp
  obtain ⟨xB, xR, hxB, hxR, hov, hps⟩ := passive_ev hO e.1 e.2 hnaB hnaR hB hR hpa hpb hpc hdr hfr
  have hne : e ≠ (a, b) := nonAdj_ne hnaB
  -- the heights differ at the two crossings
  obtain ⟨sB, tB', aB, cB, rB⟩ := xing_B_data hO e.1 e.2 xB hxB
  obtain ⟨sR, tR', cR, aR, rR⟩ := xing_R_data hO e.1 e.2 xR hxR
  have hinB : InDrawn α β tA tB tC (lerp3 e.1 e.2 xB.s) := by
    refine hdr _ ?_ ?_ ?_
    · rw [aB]; linarith [rB.2.2.2]
    · rw [← tB']; linarith [rB.2.2.1]
    · rw [cB]
  have hinR : InDrawn α β tA tB tC (lerp3 e.1 e.2 xR.s) := by
    refine hdr _ ?_ ?_ ?_
    · rw [aR]
    · rw [← tR']; linarith [rR.2.2.1]
    · rw [cR]; linarith [rR.2.2.2]
  have hzB := hz_of_hgt (tA := tA) (tB := tB) (tC := tC) α β e.1 e.2 a b xB hxB hpa hpb
    (hfr.ne _ rB.1.le rB.2.1.le hinB)
  have hzR := hz_of_hgt (tA := tA) (tB := tB) (tC := tC) α β e.1 e.2 c b xR hxR hpc hpb
    (hfr.ne _ rR.1.le rR.2.1.le hinR)
  have hsB := ev1_swap α β e (a, b) hnaB xB hxB hzB
  have hsR := ev1_swap α β e (c, b) hnaR xR hxR hzR
  obtain ⟨y, hy, hys, -, -⟩ := xing_swap α β e (c, b) xR hxR hzR
  refine ⟨xB, xR, ⟨if xB.eOver then (e, (a, b)) else ((a, b), e), !xB.eOver, xB.pos⟩, hxB, hxR, hsB, ?_, ⟨y, hy, hys⟩⟩
  rw [hsR, hov, hps]
  have := er_rename e (a, b) (c, b) hne xB.eOver xB.pos
  cases hh : xB.eOver <;> simp [hh, GEv.rename, swapN, swapE, hne]

/-- the hypotheses of the step A0 -/
structure A0Cfg (α β : ℚ) (a b c tA tB tC : Pt) (pre post : List Edge) : Prop where
  hO : Odet α β a b c ≠ 0
  hnd : (pre ++ (a, b) :: post).Nodup
  hRn : (c, b) ∉ pre ++ (a, b) :: post
  hpd : ParDistinct α β (pre ++ (a, b) :: post)
  hpd' : ParDistinct α β (pre ++ (a, c) :: (c, b) :: post)
  hpa : hgt α β tA tB tC a = 0
  hpb : hgt α β tA tB tC b = 0
  hpc : hgt α β tA tB tC c = 0
  hdr : ∀ x : Pt, 0 ≤ la α β a b c x → 0 ≤ lb α β a b c x → 0 ≤ lc α β a b c x → InDrawn α β tA tB tC x
  hstr : ∀ e ∈ pre ++ post, ev1 α β e (a, c) = none ∧
    ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e)
  hNF : ∀ e ∈ pre ++ post, ∀ f ∈ pre ++ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2

theorem evOn_nil_of_none (a b : ℚ) (X : List Edge) (e : Edge) (h : ∀ f ∈ X, ev1 a b e f = none) :
    evOn a b X e = [] := by
  unfold evOn
  rw [List.filterMap_eq_nil_iff]
  exact h

/-- the key of an event on the arc is the parameter on the arc of the crossing with the strand `e` -/
def kR (α β : ℚ) (R : Edge) (e : Edge) : ℚ := ((xing α β R e).map Xing.s).getD 0

/-- the other edge of a crossing name -/
def oth (B : Edge) (n : CName) : Edge := if n.1 = B then n.2 else n.1

/-- the map from the events on the old arc to the events on the new arc -/
def phiA (α β : ℚ) (B R : Edge) (z : ℚ × GEv CName) : ℚ × GEv CName :=
  (kR α β R (oth B z.2.cid), z.2.rename (swapN B R))

theorem oth_eq (B e : Edge) (hne : e ≠ B) (n : CName) (hn : n = (B, e) ∨ n = (e, B)) : oth B n = e := by
  unfold oth
  rcases hn with rfl | rfl <;> simp [hne]

theorem nonAdj_self (e : Edge) : nonAdj e e = false := by
  unfold nonAdj; simp

theorem nonAdj_LR (a b c : Pt) : nonAdj (a, c) (c, b) = false := by
  unfold nonAdj; simp

theorem nonAdj_RL (a b c : Pt) : nonAdj (c, b) (a, c) = false := by
  unfold nonAdj; simp

/-- the data of the arc events of a passive strand, in the form used for the sorting of the arc -/
theorem passive_phi (hO : Odet α β a b c ≠ 0) (e : Edge)
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ x : Pt, 0 ≤ la α β a b c x → 0 ≤ lb α β a b c x → 0 ≤ lc α β a b c x → InDrawn α β tA tB tC x)
    (hp : PassiveAt α β a b c tA tB tC e) :
    ∃ xB xR : Xing, xing α β e (a, b) = some xB ∧ xing α β e (c, b) = some xR ∧
      (∀ z, ev1 α β (a, b) e = some z → z.1 = xB.t ∧ phiA α β (a, b) (c, b) z = (xR.t, z.2.rename (swapN (a, b) (c, b))) ∧
        ev1 α β (c, b) e = some (phiA α β (a, b) (c, b) z)) := by
  obtain ⟨xB, xR, E', hxB, hxR, hB, hR, y, hy, hys⟩ := passive_arc hO e hpa hpb hpc hdr hp
  have hne : e ≠ (a, b) := nonAdj_ne hp.1
  refine ⟨xB, xR, hxB, hxR, ?_⟩
  · intro z hz
    rw [hB] at hz
    have hz' := Option.some.inj hz
    subst hz'
    have hc := ev1_cid α β (a, b) e _ hB
    have ho : oth (a, b) E'.cid = e := oth_eq _ e hne _ hc
    have hk : kR α β (c, b) e = xR.t := by simp [kR, hy, hys]
    have hphi : phiA α β (a, b) (c, b) (xB.t, E') = (xR.t, E'.rename (swapN (a, b) (c, b))) := by
      simp only [phiA, ho, hk]
    exact ⟨rfl, hphi, by rw [hphi]; exact hR⟩

theorem rename_cid_inj (B R e e' : Edge) (heB : e ≠ B) (he'B : e' ≠ B) (heR : e ≠ R) (he'R : e' ≠ R)
    (c1 c2 : CName) (h1 : c1 = (B, e) ∨ c1 = (e, B)) (h2 : c2 = (B, e') ∨ c2 = (e', B))
    (h : swapN B R c1 = swapN B R c2) : e = e' := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    simp [swapN, swapE, heB, he'B] at h <;> first | exact h | exact h.symm | (exfalso; tauto)

theorem sortPar_map_snd {β : Type} (l : List (ℚ × β)) : ((sortPar l).map Prod.snd) = (sortPar l).map Prod.snd := rfl

/-- **The arc in the step A0.** -/
theorem a0_arc (cfg : A0Cfg α β a b c tA tB tC pre post) :
    gcode α β (pre ++ (a, c) :: (c, b) :: post) (a, c) ++ gcode α β (pre ++ (a, c) :: (c, b) :: post) (c, b) =
      (gcode α β (pre ++ (a, b) :: post) (a, b)).map (GEv.rename (swapN (a, b) (c, b))) := by
  have Bn : (a, b) ∉ pre ++ post := not_mem_of_nodup_mid cfg.hnd
  have hRO : (c, b) ∉ pre ++ post := fun h => cfg.hRn (by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hRB : (c, b) ≠ (a, b) := fun h => cfg.hRn (by rw [h]; exact List.mem_append_right _ (List.mem_cons_self))
  have hL : ∀ e ∈ pre ++ post, ev1 α β (a, c) e = none := fun e he => ev1_none_symm _ _ _ _ (cfg.hstr e he).1
  -- the arc `L` is empty
  have evL : evOn α β (pre ++ (a, c) :: (c, b) :: post) (a, c) = [] := by
    rw [evOn_append, evOn_cons, evOn_cons]
    have h1 : evOn α β pre (a, c) = [] := evOn_nil_of_none _ _ _ _ (fun f hf => hL f (List.mem_append_left _ hf))
    have h2 : evOn α β post (a, c) = [] := evOn_nil_of_none _ _ _ _ (fun f hf => hL f (List.mem_append_right _ hf))
    have h3 : ev1 α β (a, c) (a, c) = none := by unfold ev1; rw [nonAdj_self]; rfl
    have h4 : ev1 α β (a, c) (c, b) = none := by unfold ev1; rw [nonAdj_LR]; rfl
    rw [h1, h2, h3, h4]; rfl
  have gL : gcode α β (pre ++ (a, c) :: (c, b) :: post) (a, c) = [] := by
    unfold gcode; rw [evL]; simp [sortPar_nil]
  rw [gL, List.nil_append]
  -- the relation between the two arcs
  have hstrR : ∀ e ∈ pre ++ post, ev1 α β (c, b) e = (ev1 α β (a, b) e).map (phiA α β (a, b) (c, b)) := by
    intro e he
    rcases (cfg.hstr e he).2 with ⟨h1, h2⟩ | hp
    · rw [ev1_none_symm _ _ _ _ h1, ev1_none_symm _ _ _ _ h2]; rfl
    · obtain ⟨xB, xR, hxB, hxR, hphi⟩ := passive_phi cfg.hO e cfg.hpa cfg.hpb cfg.hpc cfg.hdr hp
      obtain ⟨xB', xR', E', hxB', hxR', hB, hR, y, hy, hys⟩ := passive_arc cfg.hO e cfg.hpa cfg.hpb cfg.hpc cfg.hdr hp
      rw [hB]
      exact (hphi _ hB).2.2
  have hsub : ∀ X : List Edge, (∀ f ∈ X, f ∈ pre ++ post) →
      evOn α β X (c, b) = (evOn α β X (a, b)).map (phiA α β (a, b) (c, b)) := by
    intro X hX
    unfold evOn
    rw [List.map_filterMap]
    apply List.filterMap_congr
    intro f hf
    exact hstrR f (hX f hf)
  have hpreO : ∀ f ∈ pre, f ∈ pre ++ post := fun f hf => List.mem_append_left _ hf
  have hpostO : ∀ f ∈ post, f ∈ pre ++ post := fun f hf => List.mem_append_right _ hf
  have evR : evOn α β (pre ++ (a, c) :: (c, b) :: post) (c, b) =
      (evOn α β (pre ++ (a, b) :: post) (a, b)).map (phiA α β (a, b) (c, b)) := by
    rw [evOn_append, evOn_cons, evOn_cons, evOn_append, evOn_cons]
    have h3 : ev1 α β (c, b) (a, c) = none := by unfold ev1; rw [nonAdj_RL]; rfl
    have h4 : ev1 α β (c, b) (c, b) = none := by unfold ev1; rw [nonAdj_self]; rfl
    have h5 : ev1 α β (a, b) (a, b) = none := by unfold ev1; rw [nonAdj_self]; rfl
    rw [h3, h4, h5, hsub pre hpreO, hsub post hpostO]
    simp
  -- the passive strands
  have hpass : ∀ e ∈ pre ++ post, ∀ z, ev1 α β (a, b) e = some z → PassiveAt α β a b c tA tB tC e := by
    intro e he z hz
    rcases (cfg.hstr e he).2 with ⟨h1, h2⟩ | hp
    · rw [ev1_none_symm _ _ _ _ h1] at hz; simp at hz
    · exact hp
  have hmono : ∀ x ∈ evOn α β (pre ++ (a, b) :: post) (a, b), ∀ y ∈ evOn α β (pre ++ (a, b) :: post) (a, b),
      x.1 < y.1 → (phiA α β (a, b) (c, b) x).1 < (phiA α β (a, b) (c, b) y).1 := by
    intro x hx y hy hxy
    have hxe : ∃ e ∈ pre ++ post, ev1 α β (a, b) e = some x := by
      obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hx
      rcases List.mem_append.1 hf with h' | h'
      · exact ⟨f, List.mem_append_left _ h', h⟩
      · rcases List.mem_cons.1 h' with h'' | h''
        · rw [h''] at h
          have : ev1 α β (a, b) (a, b) = none := by unfold ev1; rw [nonAdj_self]; rfl
          rw [this] at h; simp at h
        · exact ⟨f, List.mem_append_right _ h'', h⟩
    have hye : ∃ e ∈ pre ++ post, ev1 α β (a, b) e = some y := by
      obtain ⟨f, hf, h⟩ := evOn_mem _ _ _ _ _ hy
      rcases List.mem_append.1 hf with h' | h'
      · exact ⟨f, List.mem_append_left _ h', h⟩
      · rcases List.mem_cons.1 h' with h'' | h''
        · rw [h''] at h
          have : ev1 α β (a, b) (a, b) = none := by unfold ev1; rw [nonAdj_self]; rfl
          rw [this] at h; simp at h
        · exact ⟨f, List.mem_append_right _ h'', h⟩
    obtain ⟨e, he, hxe⟩ := hxe
    obtain ⟨e', he', hye⟩ := hye
    have hpe := hpass e he x hxe
    have hpe' := hpass e' he' y hye
    obtain ⟨xB, xR, hxB, hxR, hphi⟩ := passive_phi cfg.hO e cfg.hpa cfg.hpb cfg.hpc cfg.hdr hpe
    obtain ⟨xB', xR', hxB', hxR', hphi'⟩ := passive_phi cfg.hO e' cfg.hpa cfg.hpb cfg.hpc cfg.hdr hpe'
    obtain ⟨hx1, hx2, hx3⟩ := hphi x hxe
    obtain ⟨hy1, hy2, hy3⟩ := hphi' y hye
    have hee : e ≠ e' := by
      intro h; subst h
      rw [hxe] at hye
      have := Option.some.inj hye
      rw [this] at hxy; exact lt_irrefl _ hxy
    rw [hx2, hy2]
    simp only
    -- the keys on the new arc are different
    have hRmem : ∀ (g : Edge) (zz : ℚ × GEv CName), g ∈ pre ++ post → ev1 α β (c, b) g = some zz →
        zz ∈ evOn α β (pre ++ (a, c) :: (c, b) :: post) (c, b) := by
      intro g zz hg hz
      rcases List.mem_append.1 hg with h' | h'
      · exact mem_evOn_left _ _ _ _ _ _ (by
          unfold evOn; rw [List.mem_filterMap]; exact ⟨g, h', hz⟩)
      · exact mem_evOn_right _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ (mem_evOn_cons_tail _ _ _ _ _ _ (by
          unfold evOn; rw [List.mem_filterMap]; exact ⟨g, h', hz⟩)))
    have hne : xR.t ≠ xR'.t := by
      intro h
      have hz1 := hRmem e (phiA α β (a, b) (c, b) x) he hx3
      have hz2 := hRmem e' (phiA α β (a, b) (c, b) y) he' hy3
      rw [hx2] at hz1; rw [hy2] at hz2
      have := keys_inj _ (cfg.hpd' _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
        _ _ hz1 hz2 h
      have hcid := congrArg (fun z => z.2.cid) this
      simp only [GEv.rename] at hcid
      have hc1 := ev1_cid α β (a, b) e x hxe
      have hc2 := ev1_cid α β (a, b) e' y hye
      have hfe : e ≠ (a, b) := fun h => Bn (h ▸ he)
      have hfe' : e' ≠ (a, b) := fun h => Bn (h ▸ he')
      have hfR : e ≠ (c, b) := fun h => hRO (h ▸ he)
      have hfR' : e' ≠ (c, b) := fun h => hRO (h ▸ he')
      exact hee (rename_cid_inj (a, b) (c, b) e e' hfe hfe' hfR hfR' _ _ hc1 hc2 hcid)
    exact passive_order cfg.hO e.1 e.2 e'.1 e'.2 xB xR xB' xR' hxB hxR hxB' hxR'
      (cfg.hNF e he e' he' hee) hne (by rw [← hx1, ← hy1]; exact hxy)
  have hnodup : ((evOn α β (pre ++ (a, b) :: post) (a, b)).map Prod.fst).Nodup :=
    cfg.hpd _ (List.mem_append_right _ List.mem_cons_self)
  have hs : sortPar (evOn α β (pre ++ (a, c) :: (c, b) :: post) (c, b)) =
      (sortPar (evOn α β (pre ++ (a, b) :: post) (a, b))).map (phiA α β (a, b) (c, b)) := by
    rw [evR]; exact sortPar_map_mono _ _ hnodup hmono
  unfold gcode
  rw [hs, List.map_map, List.map_map]
  rfl

theorem names_inj_A0 (cfg : A0Cfg α β a b c tA tB tC pre post) :
    ∀ x ∈ names (gevs α β (pre ++ (a, b) :: post)), ∀ y ∈ names (gevs α β (pre ++ (a, b) :: post)),
      swapN (a, b) (c, b) x = swapN (a, b) (c, b) y → x = y := by
  intro x hx y hy h
  have mem : ∀ n ∈ names (gevs α β (pre ++ (a, b) :: post)), n.1 ∈ pre ++ (a, b) :: post ∧ n.2 ∈ pre ++ (a, b) :: post := by
    intro n hn
    rw [names_mem] at hn
    obtain ⟨ev, hev, rfl⟩ := hn
    exact gevs_cid_mem _ _ _ ev hev
  have h1 := (mem x hx)
  have h2 := (mem y hy)
  simp only [swapN, Prod.mk.injEq] at h
  exact Prod.ext (swapE_inj _ _ _ cfg.hRn _ _ h1.1 h2.1 h.1) (swapE_inj _ _ _ cfg.hRn _ _ h1.2 h2.2 h.2)

/-- **The step A0.**  When the turning ray sweeps only over passive chords, the count of colourings is unchanged. -/
theorem stepA0 (cfg : A0Cfg α β a b c tA tB tC pre post) :
    ColEq (gevs α β (pre ++ (a, b) :: post)) (gevs α β (pre ++ (a, c) :: (c, b) :: post)) := by
  refine step_rename α β pre post (a, b) (a, c) (c, b) (swapN (a, b) (c, b)) ?_ (a0_arc cfg) (names_inj_A0 cfg)
  intro e he
  exact a0_strand cfg.hO pre post cfg.hnd cfg.hRn cfg.hpd cfg.hpd' cfg.hpa cfg.hpb cfg.hpc cfg.hdr e he
    (cfg.hstr e he).1 (cfg.hstr e he).2 (cfg.hNF e he)

end a0

end Lean42
