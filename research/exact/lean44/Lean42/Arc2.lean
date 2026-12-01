/-
  Lean42.Arc2 -- the code of the moving path in an elementary step (DELTA_TO_R.md, 2.6, backbone lemma).

  The events on the new path are the events on `L` followed by the events on `R`.  Shifting the parameters on `R` by 1,
  they are the events on `L ∪ R` sorted along the new path.  If a map `Φ` of events takes the events on `B` to the events
  on the new path strand by strand, and is increasing on the parameters, the code of the new path is the code of `B`
  renamed (`arc_unified`).
-/
import Lean42.StrandTwo

namespace Lean42

/-- shift the parameter by one -/
def shift1 (z : ℚ × GEv CName) : ℚ × GEv CName := (z.1 + 1, z.2)

theorem sortPar_append_lt {β : Type} (X Y : List (ℚ × β)) (hX : (X.map Prod.fst).Nodup) (hY : (Y.map Prod.fst).Nodup)
    (hlt : ∀ x ∈ X, ∀ y ∈ Y, x.1 < y.1) : sortPar (X ++ Y) = sortPar X ++ sortPar Y := by
  apply sortPar_eq_of_SS_perm
  · have h1 := sortPar_ss X hX
    have h2 := sortPar_ss Y hY
    unfold SS at h1 h2 ⊢
    rw [List.pairwise_append]
    refine ⟨h1, h2, ?_⟩
    intro x hx y hy
    exact hlt x ((sortPar_perm X).subset hx) y ((sortPar_perm Y).subset hy)
  · exact ((sortPar_perm X).append (sortPar_perm Y))

theorem perm_swap4 {α : Type} (l1 r1 l2 r2 : List α) :
    (l1 ++ r1 ++ (l2 ++ r2)).Perm ((l1 ++ l2) ++ (r1 ++ r2)) := by
  have h1 : (r1 ++ l2).Perm (l2 ++ r1) := List.perm_append_comm
  have h2 : (l1 ++ r1 ++ (l2 ++ r2)) = l1 ++ ((r1 ++ l2) ++ r2) := by simp
  have h3 : ((l1 ++ l2) ++ (r1 ++ r2)) = l1 ++ ((l2 ++ r1) ++ r2) := by simp
  rw [h2, h3]
  exact List.Perm.append_left _ (h1.append_right _)

theorem perm_arc (a b : ℚ) (B L R : Edge) (Φ : ℚ × GEv CName → ℚ × GEv CName) :
    ∀ X : List Edge, (∀ e ∈ X, ((ev1 a b B e).toList).map Φ = (ev1 a b L e).toList ++ ((ev1 a b R e).toList).map shift1) →
      ((evOn a b X B).map Φ).Perm (evOn a b X L ++ (evOn a b X R).map shift1)
  | [], _ => by simp [evOn]
  | e :: X, h => by
    have ih := perm_arc a b B L R Φ X (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have h1 := h e List.mem_cons_self
    rw [evOn_cons, evOn_cons, evOn_cons, List.map_append, List.map_append, h1]
    have h2 : ((ev1 a b L e).toList ++ ((ev1 a b R e).toList).map shift1 ++ (evOn a b X B).map Φ).Perm
        ((ev1 a b L e).toList ++ ((ev1 a b R e).toList).map shift1 ++ (evOn a b X L ++ (evOn a b X R).map shift1)) :=
      List.Perm.append_left _ ih
    exact h2.trans (perm_swap4 _ _ _ _)

theorem nonAdj_self' (e : Edge) : nonAdj e e = false := by unfold nonAdj; simp

theorem ev1_self (a b : ℚ) (e : Edge) : ev1 a b e e = none := by unfold ev1; rw [nonAdj_self']; rfl

theorem ev1_adj' (a b : ℚ) (e e' : Edge) (h : nonAdj e e' = false) : ev1 a b e e' = none := by
  unfold ev1; rw [h]; rfl

theorem evOn_new (a b : ℚ) (pre post : List Edge) (L R E : Edge) (hEL : ev1 a b E L = none)
    (hER : ev1 a b E R = none) :
    evOn a b (pre ++ L :: R :: post) E = evOn a b (pre ++ post) E := by
  rw [evOn_append, evOn_cons, evOn_cons, hEL, hER, evOn_append]
  simp

theorem evOn_old (a b : ℚ) (pre post : List Edge) (B : Edge) :
    evOn a b (pre ++ B :: post) B = evOn a b (pre ++ post) B := by
  rw [evOn_append, evOn_cons, ev1_self, evOn_append]
  simp

/-- **The arc.**  If `Φ` takes the events on `B` to the events on the new path strand by strand and is increasing on the
    parameters, the code of the new path is the code of `B` renamed. -/
theorem arc_unified (a b : ℚ) (pre post : List Edge) (B L R : Edge)
    (hLR : nonAdj L R = false) (hRL : nonAdj R L = false)
    (Φ : ℚ × GEv CName → ℚ × GEv CName) (ρ : GEv CName → GEv CName) (hΦ : ∀ z, (Φ z).2 = ρ z.2)
    (hper : ∀ e ∈ pre ++ post, ((ev1 a b B e).toList).map Φ = (ev1 a b L e).toList ++ ((ev1 a b R e).toList).map shift1)
    (hmono : ∀ x ∈ evOn a b (pre ++ B :: post) B, ∀ y ∈ evOn a b (pre ++ B :: post) B, x.1 < y.1 → (Φ x).1 < (Φ y).1)
    (hndB : ((evOn a b (pre ++ B :: post) B).map Prod.fst).Nodup)
    (hndL : ((evOn a b (pre ++ L :: R :: post) L).map Prod.fst).Nodup)
    (hndR : ((evOn a b (pre ++ L :: R :: post) R).map Prod.fst).Nodup)
    (hLlt : ∀ z ∈ evOn a b (pre ++ L :: R :: post) L, z.1 < 1)
    (hRpos : ∀ z ∈ evOn a b (pre ++ L :: R :: post) R, 0 < z.1) :
    gcode a b (pre ++ L :: R :: post) L ++ gcode a b (pre ++ L :: R :: post) R =
      (gcode a b (pre ++ B :: post) B).map ρ := by
  have hLR' : ev1 a b L R = none := ev1_adj' _ _ _ _ hLR
  have hRL' : ev1 a b R L = none := ev1_adj' _ _ _ _ hRL
  have eU : evOn a b (pre ++ B :: post) B = evOn a b (pre ++ post) B := evOn_old a b pre post B
  have eL : evOn a b (pre ++ L :: R :: post) L = evOn a b (pre ++ post) L := evOn_new a b pre post L R L (ev1_self _ _ _) hLR'
  have eR : evOn a b (pre ++ L :: R :: post) R = evOn a b (pre ++ post) R := evOn_new a b pre post L R R hRL' (ev1_self _ _ _)
  have hperm := perm_arc a b B L R Φ (pre ++ post) hper
  set U := evOn a b (pre ++ post) B with hU
  set XL := evOn a b (pre ++ post) L with hXL
  set XR := evOn a b (pre ++ post) R with hXR
  rw [eU] at hmono hndB
  rw [eL] at hndL hLlt
  rw [eR] at hndR hRpos
  have hXR' : ((XR.map shift1).map Prod.fst).Nodup := by
    rw [List.map_map]
    have : (Prod.fst ∘ shift1) = fun z : ℚ × GEv CName => z.1 + 1 := rfl
    rw [this]
    have h2 := hndR
    unfold List.Nodup at h2 ⊢
    rw [List.pairwise_map] at h2 ⊢
    exact h2.imp fun h h' => h (by linarith)
  have hlt : ∀ x ∈ XL, ∀ y ∈ XR.map shift1, x.1 < y.1 := by
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := hLlt x hx
    have := hRpos z hz
    simp only [shift1]
    linarith
  have s1 : sortPar (XL ++ XR.map shift1) = sortPar XL ++ sortPar (XR.map shift1) := sortPar_append_lt _ _ hndL hXR' hlt
  have s2 : sortPar (XR.map shift1) = (sortPar XR).map shift1 := by
    apply sortPar_map_mono _ _ hndR
    intro x _ y _ h
    simp only [shift1]; linarith
  have s3 : sortPar ((U.map Φ)) = (sortPar U).map Φ := sortPar_map_mono Φ U hndB hmono
  have hndUL : ((XL ++ XR.map shift1).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hndL, hXR', ?_⟩
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    have := hlt p hp q hq
    rw [hxy] at this; exact lt_irrefl _ this
  have s4 : sortPar (XL ++ XR.map shift1) = sortPar (U.map Φ) := sortPar_eq_of_perm hperm.symm hndUL
  have key : sortPar XL ++ (sortPar XR).map shift1 = (sortPar U).map Φ := by
    rw [← s2, ← s1, s4, s3]
  have key2 := congrArg (List.map Prod.snd) key
  rw [List.map_append, List.map_map, List.map_map] at key2
  unfold gcode
  rw [eL, eR, eU]
  rw [List.map_map]
  have e1 : (Prod.snd ∘ shift1 : ℚ × GEv CName → GEv CName) = Prod.snd := rfl
  have e2 : (Prod.snd ∘ Φ : ℚ × GEv CName → GEv CName) = ρ ∘ Prod.snd := funext fun z => hΦ z
  rw [e1, e2] at key2
  exact key2

theorem perm_arc2 (a b : ℚ) (B L R : Edge) (Φ : ℚ × GEv CName → ℚ × GEv CName)
    (ex : Edge → List (ℚ × GEv CName)) :
    ∀ X : List Edge, (∀ e ∈ X, ((ev1 a b B e).toList).map Φ ++ ex e =
        (ev1 a b L e).toList ++ ((ev1 a b R e).toList).map shift1) →
      ((evOn a b X B).map Φ ++ X.flatMap ex).Perm (evOn a b X L ++ (evOn a b X R).map shift1)
  | [], _ => by simp [evOn]
  | e :: X, h => by
    have ih := perm_arc2 a b B L R Φ ex X (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have h1 := h e List.mem_cons_self
    rw [evOn_cons, evOn_cons, evOn_cons, List.map_append, List.map_append, List.flatMap_cons]
    set A1 := ((ev1 a b B e).toList).map Φ
    set Bx := ex e
    set r := (evOn a b X B).map Φ
    set t := X.flatMap ex
    have h2 : ((A1 ++ r) ++ (Bx ++ t)).Perm ((A1 ++ Bx) ++ (r ++ t)) := by
      have : (A1 ++ r ++ (Bx ++ t)) = A1 ++ ((r ++ Bx) ++ t) := by simp
      have h3 : (A1 ++ Bx ++ (r ++ t)) = A1 ++ ((Bx ++ r) ++ t) := by simp
      rw [this, h3]
      exact List.Perm.append_left _ (List.perm_append_comm.append_right _)
    refine h2.trans ?_
    rw [h1]
    exact (List.Perm.append_left _ ih).trans (perm_swap4 _ _ _ _)

/-- **The arc with extra events.**  Like `arc_unified`, but the new path has some extra events `extra` (a pair of crossings of
    one strand with `L` and `R` that did not exist on `B`), which come first on the new path. -/
theorem arc_extra (a b : ℚ) (pre post : List Edge) (B L R : Edge)
    (hLR : nonAdj L R = false) (hRL : nonAdj R L = false)
    (Φ : ℚ × GEv CName → ℚ × GEv CName) (ρ : GEv CName → GEv CName) (hΦ : ∀ z, (Φ z).2 = ρ z.2)
    (extra : List (ℚ × GEv CName))
    (hperm : ((evOn a b (pre ++ post) B).map Φ ++ extra).Perm
      (evOn a b (pre ++ post) L ++ (evOn a b (pre ++ post) R).map shift1))
    (hextra : SS extra) (hextra_lt : ∀ x ∈ extra, ∀ y ∈ (evOn a b (pre ++ post) B).map Φ, x.1 < y.1)
    (hmono : ∀ x ∈ evOn a b (pre ++ B :: post) B, ∀ y ∈ evOn a b (pre ++ B :: post) B, x.1 < y.1 → (Φ x).1 < (Φ y).1)
    (hndB : ((evOn a b (pre ++ B :: post) B).map Prod.fst).Nodup)
    (hndL : ((evOn a b (pre ++ L :: R :: post) L).map Prod.fst).Nodup)
    (hndR : ((evOn a b (pre ++ L :: R :: post) R).map Prod.fst).Nodup)
    (hLlt : ∀ z ∈ evOn a b (pre ++ L :: R :: post) L, z.1 < 1)
    (hRpos : ∀ z ∈ evOn a b (pre ++ L :: R :: post) R, 0 < z.1) :
    gcode a b (pre ++ L :: R :: post) L ++ gcode a b (pre ++ L :: R :: post) R =
      extra.map Prod.snd ++ (gcode a b (pre ++ B :: post) B).map ρ := by
  have hLR' : ev1 a b L R = none := ev1_adj' _ _ _ _ hLR
  have hRL' : ev1 a b R L = none := ev1_adj' _ _ _ _ hRL
  have eU : evOn a b (pre ++ B :: post) B = evOn a b (pre ++ post) B := evOn_old a b pre post B
  have eL : evOn a b (pre ++ L :: R :: post) L = evOn a b (pre ++ post) L := evOn_new a b pre post L R L (ev1_self _ _ _) hLR'
  have eR : evOn a b (pre ++ L :: R :: post) R = evOn a b (pre ++ post) R := evOn_new a b pre post L R R hRL' (ev1_self _ _ _)
  set U := evOn a b (pre ++ post) B with hU
  set XL := evOn a b (pre ++ post) L with hXL
  set XR := evOn a b (pre ++ post) R with hXR
  rw [eU] at hmono hndB
  rw [eL] at hndL hLlt
  rw [eR] at hndR hRpos
  have hXR' : ((XR.map shift1).map Prod.fst).Nodup := by
    rw [List.map_map]
    have : (Prod.fst ∘ shift1) = fun z : ℚ × GEv CName => z.1 + 1 := rfl
    rw [this]
    have h2 := hndR
    unfold List.Nodup at h2 ⊢
    rw [List.pairwise_map] at h2 ⊢
    exact h2.imp fun h h' => h (by linarith)
  have hlt : ∀ x ∈ XL, ∀ y ∈ XR.map shift1, x.1 < y.1 := by
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := hLlt x hx
    have := hRpos z hz
    simp only [shift1]
    linarith
  have s1 : sortPar (XL ++ XR.map shift1) = sortPar XL ++ sortPar (XR.map shift1) := sortPar_append_lt _ _ hndL hXR' hlt
  have s2 : sortPar (XR.map shift1) = (sortPar XR).map shift1 := by
    apply sortPar_map_mono _ _ hndR
    intro x _ y _ h
    simp only [shift1]; linarith
  have s3 : sortPar ((U.map Φ)) = (sortPar U).map Φ := sortPar_map_mono Φ U hndB hmono
  have hndUL : ((XL ++ XR.map shift1).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hndL, hXR', ?_⟩
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    have := hlt p hp q hq
    rw [hxy] at this; exact lt_irrefl _ this
  have hndUE : (((U.map Φ) ++ extra).map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.2 hndUL
  have hndU : ((U.map Φ).map Prod.fst).Nodup := by
    rw [List.map_append] at hndUE; exact (List.nodup_append.1 hndUE).1
  have hndE : (extra.map Prod.fst).Nodup := SS_nodup hextra
  have s4 : sortPar (XL ++ XR.map shift1) = sortPar ((U.map Φ) ++ extra) := (sortPar_eq_of_perm hperm.symm hndUL)
  have s5 : sortPar ((U.map Φ) ++ extra) = sortPar (extra ++ U.map Φ) :=
    sortPar_eq_of_perm List.perm_append_comm hndUE
  have s6 : sortPar (extra ++ U.map Φ) = extra ++ sortPar (U.map Φ) := by
    rw [sortPar_append_lt _ _ hndE hndU hextra_lt]
    congr 1
    exact sortPar_eq_of_SS_perm hextra (List.Perm.refl _)
  have key : sortPar XL ++ (sortPar XR).map shift1 = extra ++ (sortPar U).map Φ := by
    rw [← s2, ← s1, s4, s5, s6, s3]
  have key2 := congrArg (List.map Prod.snd) key
  rw [List.map_append, List.map_append, List.map_map, List.map_map] at key2
  unfold gcode
  rw [eL, eR, eU]
  rw [List.map_map]
  have e1 : (Prod.snd ∘ shift1 : ℚ × GEv CName → GEv CName) = Prod.snd := rfl
  have e2 : (Prod.snd ∘ Φ : ℚ × GEv CName → GEv CName) = ρ ∘ Prod.snd := funext fun z => hΦ z
  rw [e1, e2] at key2
  exact key2

end Lean42
