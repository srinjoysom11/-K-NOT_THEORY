/-
  Lean42.FXTools -- list-level tools for the step FX (DELTA_TO_R.md, section 3, case FX).

  * `o2`: a pair of events in the order of their keys;
  * `r3hyp_of`: the R3 hypotheses from the names, over bits, keys and the sign condition of the three pairs;
  * `split_two`: two different members of a list split it into three pieces;
  * `arc_swap`: the arc lemma when the map of events is increasing except on one adjacent pair, whose order is reversed
    (the feet of the two crossing chords).
-/
import Lean42.R3Wrap
import Lean42.FXGeom
import Lean42.StepFBB

namespace Lean42

/-- two events in the order of their keys -/
def o2 {γ : Type} (k1 : ℚ) (u : γ) (k2 : ℚ) (v : γ) : γ × γ := if k1 < k2 then (u, v) else (v, u)

theorem o2_comm {γ : Type} (k1 k2 : ℚ) (u v : γ) (h : k1 ≠ k2) : o2 k2 v k1 u = o2 k1 u k2 v := by
  unfold o2
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h', not_lt.2 h'.le]
  · simp [h', not_lt.2 h'.le]

theorem o2_swap {γ : Type} (k1 k2 : ℚ) (u v : γ) (h : k1 ≠ k2) : (o2 k1 u k2 v).swap = o2 k1 v k2 u := by
  unfold o2
  rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', not_lt.2 h'.le]

section r3of
variable {ν : Type} [DecidableEq ν]

/-- **The R3 hypotheses from keys.** -/
theorem r3hyp_of (xT yT xM zM yB zB : GEv ν) (kxT kyT kxM kzM kyB kzB : ℚ) (x y z : ν)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxT : xT.cid = x ∧ xT.over = true) (hyT : yT.cid = y ∧ yT.over = true)
    (hxM : xM.cid = x ∧ xM.over = false) (hzM : zM.cid = z ∧ zM.over = true)
    (hyB : yB.cid = y ∧ yB.over = false) (hzB : zB.cid = z ∧ zB.over = false)
    (hkM : kxM ≠ kzM) (hkB : kyB ≠ kzB)
    (hs : (xM.pos = yB.pos) ↔ (decide (kxM < kzM) = decide (kyB < kzB))) :
    R3Hyp (o2 kxT xT kyT yT).1 (o2 kxT xT kyT yT).2 (o2 kxM xM kzM zM).1 (o2 kxM xM kzM zM).2
      (o2 kyB yB kzB zB).1 (o2 kyB yB kzB zB).2 x y z := by
  have hzx : zM.cid ≠ x := by rw [hzM.1]; exact Ne.symm hxz
  have hzy : zB.cid ≠ y := by rw [hzB.1]; exact Ne.symm hyz
  refine ⟨hxy, hxz, hyz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold o2; split_ifs; exacts [hxT.2, hyT.2]
  · unfold o2; split_ifs; exacts [hyT.2, hxT.2]
  · unfold o2; split_ifs
    · exact Or.inl ⟨hxT.1, hyT.1⟩
    · exact Or.inr ⟨hyT.1, hxT.1⟩
  · unfold o2; split_ifs
    · exact Or.inl ⟨hxM.2, hxM.1, hzM.2, hzM.1⟩
    · exact Or.inr ⟨hzM.2, hzM.1, hxM.2, hxM.1⟩
  · unfold o2; split_ifs; exacts [hyB.2, hzB.2]
  · unfold o2; split_ifs; exacts [hzB.2, hyB.2]
  · unfold o2; split_ifs
    · exact Or.inl ⟨hyB.1, hzB.1⟩
    · exact Or.inr ⟨hzB.1, hyB.1⟩
  · unfold o2
    by_cases h1 : kxM < kzM <;> by_cases h2 : kyB < kzB <;>
      simp only [h1, h2, if_true, if_false, hxM.2, hzM.2, hyB.1, hzy, decide_true, decide_false] <;>
      simp [h1, h2] at hs <;> simp [hs, hzM.2]
end r3of

theorem split_two {γ : Type} (l : List γ) (e1 e2 : γ) (h1 : e1 ∈ l) (h2 : e2 ∈ l) (hne : e1 ≠ e2) :
    ∃ P1 P2 P3 : List γ, l = P1 ++ e1 :: (P2 ++ e2 :: P3) ∨ l = P1 ++ e2 :: (P2 ++ e1 :: P3) := by
  obtain ⟨Q1, Q2, hQ⟩ := List.append_of_mem h1
  rw [hQ] at h2
  rcases List.mem_append.1 h2 with h | h
  · obtain ⟨R1, R2, hR⟩ := List.append_of_mem h
    exact ⟨R1, R2, Q2, Or.inr (by rw [hQ, hR]; simp)⟩
  · rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm hne
    · obtain ⟨R1, R2, hR⟩ := List.append_of_mem h
      exact ⟨Q1, R1, R2, Or.inl (by rw [hQ, hR])⟩

/-- **The arc with one reversed pair.** -/
theorem arc_swap (a b : ℚ) (pre post : List Edge) (B L R : Edge)
    (hLR : nonAdj L R = false) (hRL : nonAdj R L = false)
    (Φ : ℚ × GEv CName → ℚ × GEv CName) (ρ : GEv CName → GEv CName) (hΦ : ∀ z, (Φ z).2 = ρ z.2)
    (hper : ∀ e ∈ pre ++ post, ((ev1 a b B e).toList).map Φ = (ev1 a b L e).toList ++ ((ev1 a b R e).toList).map shift1)
    (A C : List (ℚ × GEv CName)) (p q : ℚ × GEv CName)
    (hsort : sortPar (evOn a b (pre ++ B :: post) B) = A ++ p :: q :: C)
    (hmono : ∀ x ∈ evOn a b (pre ++ B :: post) B, ∀ y ∈ evOn a b (pre ++ B :: post) B, x.1 < y.1 →
      ¬ (x = p ∧ y = q) → (Φ x).1 < (Φ y).1)
    (hqp : (Φ q).1 < (Φ p).1)
    (hndB : ((evOn a b (pre ++ B :: post) B).map Prod.fst).Nodup)
    (hndL : ((evOn a b (pre ++ L :: R :: post) L).map Prod.fst).Nodup)
    (hndR : ((evOn a b (pre ++ L :: R :: post) R).map Prod.fst).Nodup)
    (hLlt : ∀ z ∈ evOn a b (pre ++ L :: R :: post) L, z.1 < 1)
    (hRpos : ∀ z ∈ evOn a b (pre ++ L :: R :: post) R, 0 < z.1) :
    gcode a b (pre ++ L :: R :: post) L ++ gcode a b (pre ++ L :: R :: post) R =
      (A.map Prod.snd).map ρ ++ ρ q.2 :: ρ p.2 :: (C.map Prod.snd).map ρ := by
  have hLR' : ev1 a b L R = none := ev1_adj' _ _ _ _ hLR
  have hRL' : ev1 a b R L = none := ev1_adj' _ _ _ _ hRL
  have eU : evOn a b (pre ++ B :: post) B = evOn a b (pre ++ post) B := evOn_old a b pre post B
  have eL : evOn a b (pre ++ L :: R :: post) L = evOn a b (pre ++ post) L := evOn_new a b pre post L R L (ev1_self _ _ _) hLR'
  have eR : evOn a b (pre ++ L :: R :: post) R = evOn a b (pre ++ post) R := evOn_new a b pre post L R R hRL' (ev1_self _ _ _)
  have hperm := perm_arc a b B L R Φ (pre ++ post) hper
  set U := evOn a b (pre ++ post) B with hU
  set XL := evOn a b (pre ++ post) L with hXL
  set XR := evOn a b (pre ++ post) R with hXR
  rw [eU] at hmono hndB hsort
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
  -- the sorted image of the old side
  have hSS := sortPar_ss U hndB
  rw [hsort] at hSS
  have hmem : ∀ w ∈ A ++ p :: q :: C, w ∈ U := fun w hw => (sortPar_perm U).subset (hsort ▸ hw)
  have hne_pq : ∀ w ∈ A ++ p :: q :: C, ∀ w' ∈ A ++ p :: q :: C, w.1 < w'.1 → ¬ (w = p ∧ w' = q) →
      (Φ w).1 < (Φ w').1 := fun w hw w' hw' h h' => hmono w (hmem w hw) w' (hmem w' hw') h h'
  have s3 : sortPar (U.map Φ) = A.map Φ ++ Φ q :: Φ p :: C.map Φ := by
    apply sortPar_eq_of_SS_perm
    · unfold SS at hSS
      rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hSS
      obtain ⟨hA, ⟨hp, hq, hC⟩, hAx⟩ := hSS
      have hpq : p.1 < q.1 := hp q List.mem_cons_self
      have hqpne : q ≠ p := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
      have mA : ∀ w ∈ A, w ∈ A ++ p :: q :: C := fun w hw => List.mem_append_left _ hw
      have mP : p ∈ A ++ p :: q :: C := by simp
      have mQ : q ∈ A ++ p :: q :: C := by simp
      have mC : ∀ w ∈ C, w ∈ A ++ p :: q :: C := fun w hw => by simp [hw]
      have hpA : ∀ w ∈ A, w ≠ p := fun w hw h => by
        have := hAx w hw p List.mem_cons_self; rw [h] at this; exact lt_irrefl _ this
      have hqC : ∀ w ∈ C, w ≠ q := fun w hw h => by
        have := hq w hw; rw [h] at this; exact lt_irrefl _ this
      have hpC : ∀ w ∈ C, w ≠ p := fun w hw h => by
        have := hp w (List.mem_cons_of_mem _ hw); rw [h] at this; exact lt_irrefl _ this
      have hAR : List.Pairwise (fun x y => (Φ x).1 < (Φ y).1) A :=
        hA.imp_of_mem (fun hx hy h => hne_pq _ (mA _ hx) _ (mA _ hy) h (fun h' => hpA _ hx h'.1))
      have hCR : List.Pairwise (fun x y => (Φ x).1 < (Φ y).1) C :=
        hC.imp_of_mem (fun hx hy h => hne_pq _ (mC _ hx) _ (mC _ hy) h (fun h' => hpC _ hx h'.1))
      have Rqc : ∀ c0 ∈ C, (Φ q).1 < (Φ c0).1 := fun c0 hc0 =>
        hne_pq q mQ c0 (mC c0 hc0) (hq c0 hc0) (fun h => hqpne h.1)
      have Rpc : ∀ c0 ∈ C, (Φ p).1 < (Φ c0).1 := fun c0 hc0 =>
        hne_pq p mP c0 (mC c0 hc0) (hp c0 (List.mem_cons_of_mem _ hc0)) (fun h => hqC c0 hc0 h.2)
      have hM : List.Pairwise (fun x y => (Φ x).1 < (Φ y).1) (A ++ q :: p :: C) := by
        rw [List.pairwise_append]
        refine ⟨hAR, List.Pairwise.cons ?_ (List.Pairwise.cons Rpc hCR), ?_⟩
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hqp
          · exact Rqc y hy
        · intro x hx y hy
          have hxy : x.1 < y.1 := by
            rcases List.mem_cons.1 hy with rfl | hy
            · exact hAx x hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.1 hy with rfl | hy
              · exact hAx x hx _ List.mem_cons_self
              · exact hAx x hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
          have hy' : y ∈ A ++ p :: q :: C := by
            rcases List.mem_cons.1 hy with rfl | hy
            · exact mQ
            · rcases List.mem_cons.1 hy with rfl | hy
              · exact mP
              · exact mC y hy
          exact hne_pq x (mA x hx) y hy' hxy (fun h => hpA x hx h.1)
      have e : A.map Φ ++ Φ q :: Φ p :: C.map Φ = (A ++ q :: p :: C).map Φ := by simp
      rw [e]; unfold SS; rw [List.pairwise_map]; exact hM
    · have hp' : (A ++ p :: q :: C).Perm U := by rw [← hsort]; exact sortPar_perm U
      have h1 : (A.map Φ ++ Φ q :: Φ p :: C.map Φ).Perm ((A ++ p :: q :: C).map Φ) := by
        simp only [List.map_append, List.map_cons]
        exact List.Perm.append_left _ (List.Perm.swap _ _ _)
      exact h1.trans (hp'.map Φ)
  have hndUL : ((XL ++ XR.map shift1).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hndL, hXR', ?_⟩
    intro x hx y hy hxy
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hx
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hy
    have := hlt p' hp' q' hq'
    rw [hxy] at this; exact lt_irrefl _ this
  have s4 : sortPar (XL ++ XR.map shift1) = sortPar (U.map Φ) := sortPar_eq_of_perm hperm.symm hndUL
  have key : sortPar XL ++ (sortPar XR).map shift1 = A.map Φ ++ Φ q :: Φ p :: C.map Φ := by
    rw [← s2, ← s1, s4, s3]
  have key2 := congrArg (List.map Prod.snd) key
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_map, List.map_map, List.map_map] at key2
  unfold gcode
  rw [eL, eR]
  rw [List.map_map]
  have e1 : (Prod.snd ∘ shift1 : ℚ × GEv CName → GEv CName) = Prod.snd := rfl
  have e2 : (Prod.snd ∘ Φ : ℚ × GEv CName → GEv CName) = ρ ∘ Prod.snd := funext fun z => hΦ z
  rw [e1, e2, hΦ, hΦ] at key2
  rw [key2]; simp [List.map_map]

end Lean42
