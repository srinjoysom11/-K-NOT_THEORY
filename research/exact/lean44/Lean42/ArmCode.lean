/-
  Lean42.ArmCode -- list-level tools for the steps with a vertex feature (DELTA_TO_R.md, section 3, FBR, FBB, FRR).

  * `arm_code_last`, `arm_code_first`: the code of an arm whose crossing with a side of the fan triangle is next to the
    vertex is the code of its other events with that crossing appended (the arm ends at the vertex) or prepended (the arm
    starts there);
  * `arm_code_plain`: the code of an edge whose events are those of the strands only;
  * `step_rename_pair`: a step whose code is renamed, except that one event moves from one arm to the next one (the two
    arms are consecutive in the edge list, so the flat code is still renamed);
  * `perm_flatMap_ex`, `flatMap_single`: bookkeeping for the arc when one event moves from one strand to another.
-/
import Lean42.Arm
import Lean42.StepA1s

namespace Lean42

section armcode
variable {α β : ℚ} {a b c : Pt}

/-- the events of an arm with the strands, given that the arm does not meet another strand in the open triangle -/
theorem arm_keys (hO : Odet α β a b c ≠ 0) (i : Fin 3) (Y : List Edge) (e : Edge) (x : Xing)
    (hx : xing α β e (sideE a b c i) = some x) (sv : ℚ) (hsv : sv = 0 ∨ sv = 1)
    (hV : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 e.1 e.2 sv))
    (hNF : ∀ f ∈ Y, f ≠ e → NoShared α β a b c e.1 e.2 f.1 f.2)
    (z : ℚ × GEv CName) (hz : z ∈ evOn α β Y e) (hne : z.1 ≠ x.s) :
    (sv = 1 → z.1 < x.s) ∧ (sv = 0 → x.s < z.1) := by
  obtain ⟨f, hf, hzf⟩ := evOn_mem _ _ _ _ _ hz
  obtain ⟨y, hna, hy, hzs, -⟩ := ev1_some_xing _ _ _ _ _ hzf
  have hfe : f ≠ e := fun h => nonAdj_ne hna h.symm
  have hgap := arm_gap hO i e.1 e.2 x hx sv hV f y hy (hNF f hf hfe)
  obtain ⟨_, _, hys⟩ := xing_params α β e f y hy
  rw [hzs] at hne ⊢
  unfold ArmPar at hgap
  push_neg at hgap
  constructor
  · intro h1; subst h1
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact absurd (hgap.1 h) (not_lt.2 hys.2.1.le)
  · intro h0; subst h0
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hgap.2 hys.1.le) (not_le.2 h)
    · exact h

/-- **The arm that ends at the vertex:** its crossing with the side is its last event. -/
theorem arm_code_last (hO : Odet α β a b c ≠ 0) (i : Fin 3) (pre post X : List Edge) (e : Edge) (x : Xing)
    (E : GEv CName) (hx : xing α β e (sideE a b c i) = some x)
    (hV : ∀ k : Fin 3, 0 < cd α β a b c k e.2)
    (hX : evOn α β X e = evOn α β pre e ++ (x.s, E) :: evOn α β post e)
    (hnd : ((evOn α β X e).map Prod.fst).Nodup)
    (hNF : ∀ f ∈ pre ++ post, f ≠ e → NoShared α β a b c e.1 e.2 f.1 f.2) :
    gcode α β X e = (sortPar (evOn α β pre e ++ evOn α β post e)).map Prod.snd ++ [E] := by
  set F := evOn α β pre e ++ evOn α β post e with hF
  have hp : (evOn α β X e).Perm (F ++ [(x.s, E)]) := by
    rw [hX, hF]; exact List.perm_middle.trans (List.perm_append_singleton _ _).symm
  have hnd2 : ((F ++ [(x.s, E)]).map Prod.fst).Nodup := ((hp.map Prod.fst).nodup_iff).1 hnd
  have hFnd : (F.map Prod.fst).Nodup := by rw [List.map_append] at hnd2; exact (List.nodup_append.1 hnd2).1
  have hlt : ∀ z ∈ F, z.1 < x.s := by
    intro z hz
    have hne : z.1 ≠ x.s := by
      rw [List.map_append, List.nodup_append] at hnd2
      exact hnd2.2.2 z.1 (List.mem_map_of_mem hz) x.s (by simp)
    have hzY : z ∈ evOn α β (pre ++ post) e := by rw [evOn_append]; exact hz
    exact (arm_keys hO i (pre ++ post) e x hx 1 (Or.inr rfl) (by rw [lerp3_one]; exact hV) hNF z hzY hne).1 rfl
  unfold gcode
  rw [sortPar_eq_of_perm hp hnd, sortPar_snoc_max F _ hFnd hlt]
  simp

/-- **The arm that starts at the vertex:** its crossing with the side is its first event. -/
theorem arm_code_first (hO : Odet α β a b c ≠ 0) (i : Fin 3) (pre post X : List Edge) (e : Edge) (x : Xing)
    (E : GEv CName) (hx : xing α β e (sideE a b c i) = some x)
    (hV : ∀ k : Fin 3, 0 < cd α β a b c k e.1)
    (hX : evOn α β X e = evOn α β pre e ++ (x.s, E) :: evOn α β post e)
    (hnd : ((evOn α β X e).map Prod.fst).Nodup)
    (hNF : ∀ f ∈ pre ++ post, f ≠ e → NoShared α β a b c e.1 e.2 f.1 f.2) :
    gcode α β X e = E :: (sortPar (evOn α β pre e ++ evOn α β post e)).map Prod.snd := by
  set F := evOn α β pre e ++ evOn α β post e with hF
  have hp : (evOn α β X e).Perm ((x.s, E) :: F) := by
    rw [hX, hF]; exact List.perm_middle
  have hnd2 : (((x.s, E) :: F).map Prod.fst).Nodup := ((hp.map Prod.fst).nodup_iff).1 hnd
  have hFnd : (F.map Prod.fst).Nodup := by rw [List.map_cons] at hnd2; exact (List.nodup_cons.1 hnd2).2
  have hgt : ∀ z ∈ F, x.s < z.1 := by
    intro z hz
    have hne : z.1 ≠ x.s := by
      rw [List.map_cons, List.nodup_cons] at hnd2
      intro h; exact hnd2.1 (by show x.s ∈ F.map Prod.fst; rw [← h]; exact List.mem_map_of_mem hz)
    have hzY : z ∈ evOn α β (pre ++ post) e := by rw [evOn_append]; exact hz
    exact (arm_keys hO i (pre ++ post) e x hx 0 (Or.inl rfl) (by rw [lerp3_zero]; exact hV) hNF z hzY hne).2 rfl
  unfold gcode
  rw [sortPar_eq_of_perm hp hnd, sortPar_cons_min F _ hFnd hgt]
  simp

/-- the code of an edge whose events are those with the strands -/
theorem arm_code_plain (pre post X : List Edge) (e : Edge)
    (hX : evOn α β X e = evOn α β pre e ++ evOn α β post e) :
    gcode α β X e = (sortPar (evOn α β pre e ++ evOn α β post e)).map Prod.snd := by
  unfold gcode; rw [hX]

end armcode

/-! ### Bookkeeping -/

theorem filterMap_eq_flatMap {γ δ : Type} (f : γ → Option δ) (X : List γ) :
    X.filterMap f = X.flatMap fun e => (f e).toList := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [List.filterMap_cons, List.flatMap_cons, ih]
    cases f x <;> rfl

theorem perm_flatMap_ex {γ δ : Type} (O N ex ex' : γ → List δ) :
    ∀ X : List γ, (∀ e ∈ X, (O e ++ ex e).Perm (N e ++ ex' e)) →
      (X.flatMap O ++ X.flatMap ex).Perm (X.flatMap N ++ X.flatMap ex')
  | [], _ => by simp
  | e :: X, h => by
    have ih := perm_flatMap_ex O N ex ex' X (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have h1 := h e List.mem_cons_self
    simp only [List.flatMap_cons]
    have p1 : (O e ++ X.flatMap O ++ (ex e ++ X.flatMap ex)).Perm ((O e ++ ex e) ++ (X.flatMap O ++ X.flatMap ex)) :=
      perm_swap4 _ _ _ _
    have p2 : (N e ++ X.flatMap N ++ (ex' e ++ X.flatMap ex')).Perm ((N e ++ ex' e) ++ (X.flatMap N ++ X.flatMap ex')) :=
      perm_swap4 _ _ _ _
    exact p1.trans ((h1.append ih).trans p2.symm)

theorem flatMap_single {γ δ : Type} [DecidableEq γ] (e0 : γ) (w : List δ) :
    ∀ X : List γ, X.Nodup → e0 ∈ X → (X.flatMap fun e => if e = e0 then w else []) = w
  | [], _, h => absurd h (List.not_mem_nil)
  | e :: X, hnd, h => by
    rw [List.flatMap_cons]
    by_cases he : e = e0
    · subst he
      have hn : e ∉ X := (List.nodup_cons.1 hnd).1
      have : (X.flatMap fun e' => if e' = e then w else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro x hx
        have : x ≠ e := fun h' => hn (h' ▸ hx)
        simp [this]
      rw [this]; simp
    · have h' : e0 ∈ X := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm he
        · exact h
      rw [if_neg he, List.nil_append]
      exact flatMap_single e0 w X (List.nodup_cons.1 hnd).2 h'

/-- **A step that renames, with one event moving to the next arm.** -/
theorem step_rename_pair (a b : ℚ) (pre post1 post2 : List Edge) (B L R em ep : Edge) (σ : CName → CName)
    (hstr : ∀ e ∈ pre ++ post1 ++ post2,
      gcode a b (pre ++ L :: R :: (post1 ++ em :: ep :: post2)) e =
        (gcode a b (pre ++ B :: (post1 ++ em :: ep :: post2)) e).map (GEv.rename σ))
    (hpair : gcode a b (pre ++ L :: R :: (post1 ++ em :: ep :: post2)) em ++
        gcode a b (pre ++ L :: R :: (post1 ++ em :: ep :: post2)) ep =
      (gcode a b (pre ++ B :: (post1 ++ em :: ep :: post2)) em ++
        gcode a b (pre ++ B :: (post1 ++ em :: ep :: post2)) ep).map (GEv.rename σ))
    (harc : gcode a b (pre ++ L :: R :: (post1 ++ em :: ep :: post2)) L ++
        gcode a b (pre ++ L :: R :: (post1 ++ em :: ep :: post2)) R =
      (gcode a b (pre ++ B :: (post1 ++ em :: ep :: post2)) B).map (GEv.rename σ))
    (hinj : ∀ x ∈ names (gevs a b (pre ++ B :: (post1 ++ em :: ep :: post2))),
      ∀ y ∈ names (gevs a b (pre ++ B :: (post1 ++ em :: ep :: post2))), σ x = σ y → x = y) :
    ColEq (gevs a b (pre ++ B :: (post1 ++ em :: ep :: post2)))
      (gevs a b (pre ++ L :: R :: (post1 ++ em :: ep :: post2))) := by
  set X := pre ++ B :: (post1 ++ em :: ep :: post2) with hX
  set X' := pre ++ L :: R :: (post1 ++ em :: ep :: post2) with hX'
  have h : gevs a b X' = (gevs a b X).map (GEv.rename σ) := by
    rw [hX', gevs_split2, hX, gevs_split]
    rw [← hX', ← hX]
    have congrL : ∀ l : List Edge, (∀ e ∈ l, gcode a b X' e = (gcode a b X e).map (GEv.rename σ)) →
        l.flatMap (gcode a b X') = (l.flatMap (gcode a b X)).map (GEv.rename σ) := by
      intro l hl
      rw [List.map_flatMap]
      exact List.flatMap_congr hl
    have e1 := congrL pre (fun e he => hstr e (List.mem_append_left _ (List.mem_append_left _ he)))
    have e2 := congrL post1 (fun e he => hstr e (List.mem_append_left _ (List.mem_append_right _ he)))
    have e3 := congrL post2 (fun e he => hstr e (List.mem_append_right _ he))
    simp only [List.flatMap_append, List.flatMap_cons, List.map_append]
    rw [e1, e2, e3]
    have hp := hpair
    rw [List.map_append] at hp
    rw [← List.append_assoc (gcode a b X' L), harc, ← List.append_assoc (gcode a b X' em), hp]
    simp only [List.append_assoc]
  rw [h]
  exact colEq_renameOn σ _ hinj

end Lean42
