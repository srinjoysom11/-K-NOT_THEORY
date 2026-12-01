/-
  Lean42.Step -- one elementary step of a path move: the edge `B` of an edge list is replaced by two edges `L, R`
  (DELTA_TO_R.md, 2.6).

  `es = pre ++ B :: post` and `es' = pre ++ L :: R :: post`.  The other edges `O = pre ++ post` are the *strands*.
  The signed code of `es` is the concatenation of the codes of the edges (`gcode`): the code of an edge is its events
  sorted by parameter.  For a strand `e`, the events of `e` in `es` and in `es'` differ only in the events with `B`
  (in `es`) and with `L, R` (in `es'`).  `strand_surgery` says that, when no other event of `e` has a parameter
  between them, the two codes of `e` differ only in these events.  `step_rename` is the case in which the whole
  code only changes by a renaming of the crossings.
-/
import Lean42.Surgery
import Lean42.Rm

namespace Lean42
open Quandles

/-- the event on `e` coming from `e'`, if they are not adjacent and cross -/
def ev1 (a b : ℚ) (e e' : Edge) : Option (ℚ × GEv CName) := if nonAdj e e' then evFrom a b e e' else none

theorem evOn_eq (a b : ℚ) (es : List Edge) (e : Edge) : evOn a b es e = es.filterMap (ev1 a b e) := rfl

/-- the code of one edge -/
def gcode (a b : ℚ) (es : List Edge) (e : Edge) : List (GEv CName) := (sortPar (evOn a b es e)).map Prod.snd

theorem gevs_eq (a b : ℚ) (es : List Edge) : gevs a b es = es.flatMap (gcode a b es) := rfl

theorem evOn_append (a b : ℚ) (X Y : List Edge) (e : Edge) : evOn a b (X ++ Y) e = evOn a b X e ++ evOn a b Y e := by
  simp only [evOn_eq, List.filterMap_append]

theorem evOn_cons (a b : ℚ) (x : Edge) (Y : List Edge) (e : Edge) :
    evOn a b (x :: Y) e = (ev1 a b e x).toList ++ evOn a b Y e := by
  simp only [evOn_eq, List.filterMap_cons]
  cases ev1 a b e x <;> rfl

/-! ### Names that occur -/

theorem ev1_cid (a b : ℚ) (e e' : Edge) (x : ℚ × GEv CName) (h : ev1 a b e e' = some x) :
    x.2.cid = (e, e') ∨ x.2.cid = (e', e) := by
  unfold ev1 at h
  split_ifs at h with hn
  unfold evFrom at h
  cases hx : xing a b e e' with
  | none => rw [hx] at h; simp at h
  | some y =>
    rw [hx] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    simp only
    split_ifs
    · left; rfl
    · right; rfl

theorem ev1_adj (a b : ℚ) (e e' : Edge) (h : nonAdj e e' = false) : ev1 a b e e' = none := by
  unfold ev1; rw [h]; rfl

theorem gevs_cid_mem (a b : ℚ) (es : List Edge) (x : GEv CName) (hx : x ∈ gevs a b es) :
    x.cid.1 ∈ es ∧ x.cid.2 ∈ es := by
  rw [gevs_eq, List.mem_flatMap] at hx
  obtain ⟨e, he, hx⟩ := hx
  unfold gcode at hx
  rw [List.mem_map] at hx
  obtain ⟨⟨k, y⟩, hy, rfl⟩ := hx
  have hy' := (sortPar_perm _).subset hy
  unfold evOn at hy'
  rw [List.mem_filterMap] at hy'
  obtain ⟨e', he', hy''⟩ := hy'
  have h1 : ev1 a b e e' = some (k, y) := by
    unfold ev1; exact hy''
  rcases ev1_cid a b e e' _ h1 with h | h
  · simp only at h; rw [h]; exact ⟨he, he'⟩
  · simp only at h; rw [h]; exact ⟨he', he⟩

/-! ### The strand lemma -/

theorem perm_mid {α : Type} (X M Y : List α) : (X ++ M ++ Y).Perm (X ++ Y ++ M) := by
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem SS_toList {β : Type} (o : Option (ℚ × β)) : SS o.toList := by
  cases o <;> simp [SS]

/-- **Strand surgery.**  The events of the strand `e` with `B` (in `es`) and with `L`, `R` (in `es'`) lie in one gap of the
    other events of `e`; then the two codes of `e` differ only there. -/
theorem strand_surgery (a b : ℚ) (pre post : List Edge) (B L R e : Edge)
    (hnd : ((evOn a b (pre ++ B :: post) e).map Prod.fst).Nodup)
    (hnd' : ((evOn a b (pre ++ L :: R :: post) e).map Prod.fst).Nodup)
    (hsep : ∀ z ∈ evOn a b pre e ++ evOn a b post e,
      ((∀ n ∈ (ev1 a b e B).toList, z.1 < n.1) ∧ (∀ n ∈ sortPar ((ev1 a b e L).toList ++ (ev1 a b e R).toList), z.1 < n.1)) ∨
      ((∀ n ∈ (ev1 a b e B).toList, n.1 < z.1) ∧ (∀ n ∈ sortPar ((ev1 a b e L).toList ++ (ev1 a b e R).toList), n.1 < z.1))) :
    ∃ A C : List (GEv CName), (∀ x ∈ A ++ C, ∃ z ∈ evOn a b pre e ++ evOn a b post e, z.2 = x) ∧
      gcode a b (pre ++ B :: post) e = A ++ (ev1 a b e B).toList.map Prod.snd ++ C ∧
      gcode a b (pre ++ L :: R :: post) e =
        A ++ (sortPar ((ev1 a b e L).toList ++ (ev1 a b e R).toList)).map Prod.snd ++ C := by
  set F := evOn a b pre e ++ evOn a b post e with hF
  set N := (ev1 a b e B).toList with hN
  set M := (ev1 a b e L).toList ++ (ev1 a b e R).toList with hM
  set N' := sortPar M with hN'
  have p1 : (evOn a b (pre ++ B :: post) e).Perm (F ++ N) := by
    rw [evOn_append, evOn_cons, hF, hN, ← List.append_assoc]
    exact perm_mid _ _ _
  have p2 : (evOn a b (pre ++ L :: R :: post) e).Perm (F ++ M) := by
    rw [evOn_append, evOn_cons, evOn_cons, hF, hM]
    have := perm_mid (evOn a b pre e) ((ev1 a b e L).toList ++ (ev1 a b e R).toList) (evOn a b post e)
    simpa [List.append_assoc] using this
  have n1 : ((F ++ N).map Prod.fst).Nodup := ((p1.map Prod.fst).nodup_iff).1 hnd
  have n2 : ((F ++ M).map Prod.fst).Nodup := ((p2.map Prod.fst).nodup_iff).1 hnd'
  have hFn : (F.map Prod.fst).Nodup := by
    rw [List.map_append] at n1; exact (List.nodup_append.1 n1).1
  have hMn : (M.map Prod.fst).Nodup := by
    rw [List.map_append] at n2; exact (List.nodup_append.1 n2).2.1
  have hN'ss : SS N' := sortPar_ss M hMn
  obtain ⟨A, C, hAC, h1, h2⟩ := gap F N N' hFn (SS_toList _) hN'ss hsep
  refine ⟨A.map Prod.snd, C.map Prod.snd, ?_, ?_, ?_⟩
  · intro x hx
    rw [← List.map_append, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hAC y hy, rfl⟩
  · unfold gcode
    rw [sortPar_eq_of_perm p1 hnd, h1]
    simp only [List.map_append]
  · unfold gcode
    have p3 : (F ++ N').Perm (F ++ M) := (sortPar_perm M).append_left F
    have hnd3 : ((F ++ N').map Prod.fst).Nodup := ((p3.map Prod.fst).nodup_iff).2 n2
    rw [sortPar_eq_of_perm p2 hnd', ← sortPar_eq_of_perm p3 hnd3, h2]
    simp only [List.map_append]

/-! ### Steps that only rename the crossings -/

theorem gevs_split (a b : ℚ) (pre post : List Edge) (B : Edge) :
    gevs a b (pre ++ B :: post) =
      pre.flatMap (gcode a b (pre ++ B :: post)) ++ (gcode a b (pre ++ B :: post) B ++
        post.flatMap (gcode a b (pre ++ B :: post))) := by
  rw [gevs_eq, List.flatMap_append, List.flatMap_cons]

theorem gevs_split2 (a b : ℚ) (pre post : List Edge) (L R : Edge) :
    gevs a b (pre ++ L :: R :: post) =
      pre.flatMap (gcode a b (pre ++ L :: R :: post)) ++ (gcode a b (pre ++ L :: R :: post) L ++
        (gcode a b (pre ++ L :: R :: post) R ++ post.flatMap (gcode a b (pre ++ L :: R :: post)))) := by
  rw [gevs_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_cons]

/-- **A step that renames.**  If every strand and the arc are renamed by `σ`, the number of colourings is unchanged. -/
theorem step_rename (a b : ℚ) (pre post : List Edge) (B L R : Edge) (σ : CName → CName)
    (hstr : ∀ e ∈ pre ++ post, gcode a b (pre ++ L :: R :: post) e = (gcode a b (pre ++ B :: post) e).map (GEv.rename σ))
    (harc : gcode a b (pre ++ L :: R :: post) L ++ gcode a b (pre ++ L :: R :: post) R =
      (gcode a b (pre ++ B :: post) B).map (GEv.rename σ))
    (hinj : ∀ x ∈ names (gevs a b (pre ++ B :: post)), ∀ y ∈ names (gevs a b (pre ++ B :: post)), σ x = σ y → x = y) :
    ColEq (gevs a b (pre ++ B :: post)) (gevs a b (pre ++ L :: R :: post)) := by
  have h : gevs a b (pre ++ L :: R :: post) = (gevs a b (pre ++ B :: post)).map (GEv.rename σ) := by
    rw [gevs_split2, gevs_split, List.map_append, List.map_append, ← harc]
    have e1 : pre.flatMap (gcode a b (pre ++ L :: R :: post)) =
        (pre.flatMap (gcode a b (pre ++ B :: post))).map (GEv.rename σ) := by
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro e he
      exact hstr e (List.mem_append_left _ he)
    have e2 : post.flatMap (gcode a b (pre ++ L :: R :: post)) =
        (post.flatMap (gcode a b (pre ++ B :: post))).map (GEv.rename σ) := by
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro e he
      exact hstr e (List.mem_append_right _ he)
    rw [e1, e2]
    simp [List.append_assoc]
  rw [h]
  exact colEq_renameOn σ _ hinj

end Lean42
