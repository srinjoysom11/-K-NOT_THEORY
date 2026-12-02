/-
  Lean42.StepFX2 -- assembly of the step FX: the signs of the crossings (`pos_of_xing`), the R3 sign condition from the
  three-line identity (`sign_from_three`), the decomposition of the two codes into three pairs (`fx_codes`), and the
  theorem `stepFX`.
-/
import Lean42.StepFX

namespace Lean42

/-- the drawn direction of an edge -/
def dvec (α β : ℚ) (e : Edge) : ℚ × ℚ := ((prj α β e.2).1 - (prj α β e.1).1, (prj α β e.2).2 - (prj α β e.1).2)

theorem den_dvec (α β : ℚ) (e e' : Edge) : (pd α β e e').2.2.1 = det2 (dvec α β e) (dvec α β e') := by
  simp [pd, dvec, det2]

theorem xing_den_ne (α β : ℚ) (e e' : Edge) (x : Xing) (h : xing α β e e' = some x) : (pd α β e e').2.2.1 ≠ 0 := by
  intro h0; rw [xing_unfold', if_pos h0] at h; simp at h

/-- **The sign of a crossing** is the sign of `det(d_over, d_under)`. -/
theorem pos_of_xing (α β : ℚ) (e e' : Edge) (x : Xing) (h : xing α β e e' = some x) :
    x.pos = if x.eOver then decide (0 < det2 (dvec α β e) (dvec α β e')) else decide (0 < det2 (dvec α β e') (dvec α β e)) := by
  have hd := (xing_data α β e e' x h).2
  have hne := xing_den_ne α β e e' x h
  rw [den_dvec] at hd hne
  have hsw : det2 (dvec α β e') (dvec α β e) = -det2 (dvec α β e) (dvec α β e') := by unfold det2; ring
  rw [hd, hsw]
  cases x.eOver
  · simp only [Bool.false_eq_true, if_false]
    rcases lt_or_gt_of_ne hne with h1 | h1
    · simp [not_lt.2 h1.le, h1]
    · simp [h1, not_lt.2 (neg_neg_of_pos h1).le]
  · rfl

theorem det2_ne_of_xing (α β : ℚ) (e e' : Edge) (x : Xing) (h : xing α β e e' = some x) :
    det2 (dvec α β e) (dvec α β e') ≠ 0 := by rw [← den_dvec]; exact xing_den_ne α β e e' x h

theorem det2_swap_ne {u v : ℚ × ℚ} (h : det2 u v ≠ 0) : det2 v u ≠ 0 := by
  intro h0; apply h; unfold det2 at h0 ⊢; linarith

/-- **The R3 sign condition** in terms of keys. -/
theorem sign_from_three (μ ν dm db kx kz ky kz' : ℚ) (h : μ * dm = ν * db) (hm : dm ≠ 0) (hb : db ≠ 0)
    (hμ : μ = kz - kx) (hν : ν = kz' - ky) (h1 : kx ≠ kz) (h2 : ky ≠ kz') :
    (decide (0 < dm) = decide (0 < db)) ↔ (decide (kx < kz) = decide (ky < kz')) := by
  have := three_line_sign μ ν dm db h (by rw [hμ]; exact sub_ne_zero.2 (Ne.symm h1))
    (by rw [hν]; exact sub_ne_zero.2 (Ne.symm h2)) hm hb
  rw [this, hμ, hν]
  simp only [sub_pos]

/-- the three-line identity for three edges, from their pairwise crossing points -/
theorem three_line_edges (α β : ℚ) (T M Bt : Edge) (sTx sTy sMx sMz sBy sBz : ℚ)
    (hx : dl (dP α β T) (dQ α β T) sTx = dl (dP α β M) (dQ α β M) sMx)
    (hy : dl (dP α β T) (dQ α β T) sTy = dl (dP α β Bt) (dQ α β Bt) sBy)
    (hz : dl (dP α β M) (dQ α β M) sMz = dl (dP α β Bt) (dQ α β Bt) sBz) :
    (sMz - sMx) * det2 (dvec α β T) (dvec α β M) = (sBz - sBy) * det2 (dvec α β T) (dvec α β Bt) :=
  three_line _ _ _ _ _ _ _ _ _ _ _ _ hx hy hz

/-- **The two codes of the step FX, around three pairs.** -/
theorem fx_codes {α β : ℚ} (es es' : List Edge) (B L R f g : Edge) (P1 P2 P3 : List Edge) (ρ : GEv CName → GEv CName)
    (hes : es = B :: (P1 ++ f :: (P2 ++ g :: P3))) (hes' : es' = L :: R :: (P1 ++ f :: (P2 ++ g :: P3)))
    (A C Af Cf Ag Cg : List (GEv CName)) (a1 a2 f1 f2 g1 g2 : GEv CName)
    (gB : gcode α β es B = A ++ a1 :: a2 :: C)
    (gLR : gcode α β es' L ++ gcode α β es' R = A.map ρ ++ ρ a2 :: ρ a1 :: C.map ρ)
    (gf : gcode α β es f = Af ++ f1 :: f2 :: Cf) (gf' : gcode α β es' f = Af.map ρ ++ ρ f2 :: ρ f1 :: Cf.map ρ)
    (gg : gcode α β es g = Ag ++ g1 :: g2 :: Cg) (gg' : gcode α β es' g = Ag.map ρ ++ ρ g2 :: ρ g1 :: Cg.map ρ)
    (hstr : ∀ e ∈ P1 ++ P2 ++ P3, gcode α β es' e = (gcode α β es e).map ρ) :
    (gevs α β es).map ρ = code3 (A.map ρ) (C.map ρ ++ ((P1.flatMap (gcode α β es)).map ρ ++ Af.map ρ))
        (Cf.map ρ ++ ((P2.flatMap (gcode α β es)).map ρ ++ Ag.map ρ)) (Cg.map ρ ++ (P3.flatMap (gcode α β es)).map ρ)
        (ρ a1) (ρ a2) (ρ f1) (ρ f2) (ρ g1) (ρ g2) ∧
    gevs α β es' = code3 (A.map ρ) (C.map ρ ++ ((P1.flatMap (gcode α β es)).map ρ ++ Af.map ρ))
        (Cf.map ρ ++ ((P2.flatMap (gcode α β es)).map ρ ++ Ag.map ρ)) (Cg.map ρ ++ (P3.flatMap (gcode α β es)).map ρ)
        (ρ a2) (ρ a1) (ρ f2) (ρ f1) (ρ g2) (ρ g1) := by
  have hfl : ∀ l : List Edge, (∀ e ∈ l, e ∈ P1 ++ P2 ++ P3) →
      l.flatMap (gcode α β es') = (l.flatMap (gcode α β es)).map ρ := by
    intro l hl; rw [List.map_flatMap]; exact List.flatMap_congr (fun e he => hstr e (hl e he))
  have h1 := hfl P1 (fun e he => by simp [he])
  have h2 := hfl P2 (fun e he => by simp [he])
  have h3 := hfl P3 (fun e he => by simp [he])
  have hfm : ∀ F : Edge → List (GEv CName), es.flatMap F =
      F B ++ (P1.flatMap F ++ (F f ++ (P2.flatMap F ++ (F g ++ P3.flatMap F)))) := by
    intro F; rw [hes]; simp [List.flatMap_append]
  have hfm' : ∀ F : Edge → List (GEv CName), es'.flatMap F =
      F L ++ (F R ++ (P1.flatMap F ++ (F f ++ (P2.flatMap F ++ (F g ++ P3.flatMap F))))) := by
    intro F; rw [hes']; simp [List.flatMap_append]
  constructor
  · rw [gevs_eq, hfm, gB, gf, gg]
    simp only [code3, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  · rw [gevs_eq, hfm', ← List.append_assoc (gcode α β es' L), gLR, gf', gg', h1, h2, h3]
    simp only [code3, List.append_assoc, List.cons_append]

end Lean42

namespace Lean42

theorem o2_map {γ : Type} (ρ : γ → γ) (k1 k2 : ℚ) (u v : γ) :
    ρ (o2 k1 u k2 v).1 = (o2 k1 (ρ u) k2 (ρ v)).1 ∧ ρ (o2 k1 u k2 v).2 = (o2 k1 (ρ u) k2 (ρ v)).2 := by
  unfold o2; split_ifs <;> simp

/-- a name with a component outside `{e1, e2, R}` is none of the three R3 names -/
theorem name_out (e1 e2 R : Edge) (n : CName) (u : Edge) (hu1 : u ≠ e1) (hu2 : u ≠ e2) (hu3 : u ≠ R)
    (h : n.1 = u ∨ n.2 = u) (p q : Edge) (hp : p = e1 ∨ p = e2 ∨ p = R) (hq : q = e1 ∨ q = e2 ∨ q = R) : n ≠ (p, q) := by
  rintro rfl
  rcases h with h | h <;> simp only at h <;> subst h <;> rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    simp_all

end Lean42

namespace Lean42

/-- the six role assignments of `colEq_R3_any` -/
def Disj6 {ν : Type} [DecidableEq ν] (p1 p2 q1 q2 s1 s2 : GEv ν) (x y z : ν) : Prop :=
  R3Hyp p1 p2 q1 q2 s1 s2 x y z ∨ R3Hyp p1 p2 s1 s2 q1 q2 x y z ∨ R3Hyp q1 q2 s1 s2 p1 p2 x y z ∨
    R3Hyp q1 q2 p1 p2 s1 s2 x y z ∨ R3Hyp s1 s2 p1 p2 q1 q2 x y z ∨ R3Hyp s1 s2 q1 q2 p1 p2 x y z

theorem disj6_swap {ν : Type} [DecidableEq ν] (p1 p2 q1 q2 s1 s2 : GEv ν) (x y z : ν)
    (h : Disj6 p1 p2 q1 q2 s1 s2 x y z) : Disj6 p1 p2 s1 s2 q1 q2 x y z := by
  unfold Disj6 at h ⊢
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))

/-- a name whose two components are among `e1`, `e2`, `R` -/
def In3 (e1 e2 R : Edge) (n : CName) : Prop :=
  (n.1 = e1 ∨ n.1 = e2 ∨ n.1 = R) ∧ (n.2 = e1 ∨ n.2 = e2 ∨ n.2 = R)

/-- **The roles in the R3 move of the step FX**, for the three legal height patterns. -/
theorem fx_roles (e1 e2 R : Edge) (h12 : e1 ≠ e2) (h1R : e1 ≠ R) (h2R : e2 ≠ R) (η1 η2 p1 p2 px : Bool)
    (kA1 kA2 k1B k1x k2B k2x : ℚ) (hA : kA1 ≠ kA2) (h1 : k1B ≠ k1x) (h2 : k2B ≠ k2x)
    (hpat : ¬ (η1 = false ∧ η2 = true))
    (S1 : η1 = true → η2 = true → ((px = p1) ↔ (decide (k2x < k2B) = decide (kA1 < kA2))))
    (S2 : η1 = false → η2 = false → ((p1 = p2) ↔ (decide (k1B < k1x) = decide (k2B < k2x))))
    (S3 : η1 = true → η2 = false → ((p1 = px) ↔ (decide (kA1 < kA2) = decide (k2x < k2B)))) :
    ∃ x y z : CName, In3 e1 e2 R x ∧ In3 e1 e2 R y ∧ In3 e1 e2 R z ∧
      Disj6 (o2 kA1 (⟨if η1 then (e1, R) else (R, e1), !η1, p1⟩ : GEv CName) kA2 ⟨if η2 then (e2, R) else (R, e2), !η2, p2⟩).1
        (o2 kA1 (⟨if η1 then (e1, R) else (R, e1), !η1, p1⟩ : GEv CName) kA2 ⟨if η2 then (e2, R) else (R, e2), !η2, p2⟩).2
        (o2 k1B (⟨if η1 then (e1, R) else (R, e1), η1, p1⟩ : GEv CName) k1x ⟨(e1, e2), true, px⟩).1
        (o2 k1B (⟨if η1 then (e1, R) else (R, e1), η1, p1⟩ : GEv CName) k1x ⟨(e1, e2), true, px⟩).2
        (o2 k2B (⟨if η2 then (e2, R) else (R, e2), η2, p2⟩ : GEv CName) k2x ⟨(e1, e2), false, px⟩).1
        (o2 k2B (⟨if η2 then (e2, R) else (R, e2), η2, p2⟩ : GEv CName) k2x ⟨(e1, e2), false, px⟩).2 x y z := by
  have ne1 : (e1, e2) ≠ (e1, R) := by simp [h2R]
  have ne2 : (e1, e2) ≠ (e2, R) := by simp [h12]
  have ne3 : (e1, R) ≠ (e2, R) := by simp [h12]
  have ne4 : (R, e1) ≠ (R, e2) := by simp [h12]
  have ne5 : (R, e1) ≠ (e1, e2) := by simp [Ne.symm h1R]
  have ne6 : (R, e2) ≠ (e1, e2) := by simp [Ne.symm h1R]
  have ne7 : (e1, R) ≠ (R, e2) := by simp [h1R]
  cases η1 <;> cases η2
  · -- both under the plane: top the path, middle `e1`, bottom `e2`
    refine ⟨(R, e1), (R, e2), (e1, e2), ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, Or.inl ?_⟩
    simp only [Bool.false_eq_true, if_false, Bool.not_false]
    exact r3hyp_of _ _ _ _ _ _ kA1 kA2 k1B k1x k2B k2x _ _ _ ne4 ne5 ne6 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h1 h2 (S2 rfl rfl)
  · exact absurd ⟨rfl, rfl⟩ hpat
  · -- `e1` over the plane, `e2` under it: top `e1`, middle the path, bottom `e2`
    refine ⟨(e1, R), (e1, e2), (R, e2), ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    simp only [Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true]
    rw [o2_comm k2x k2B _ _ (Ne.symm h2)]
    exact r3hyp_of _ _ _ _ _ _ k1B k1x kA1 kA2 k2x k2B _ _ _ (Ne.symm ne1) ne7 (Ne.symm ne6) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hA (Ne.symm h2) (S3 rfl rfl)
  · -- both over the plane: top `e1`, middle `e2`, bottom the path
    refine ⟨(e1, e2), (e1, R), (e2, R), ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩,
      Or.inr (Or.inr (Or.inl ?_))⟩
    simp only [if_true, Bool.not_true]
    rw [o2_comm k1x k1B _ _ (Ne.symm h1), o2_comm k2x k2B _ _ (Ne.symm h2)]
    exact r3hyp_of _ _ _ _ _ _ k1x k1B k2x k2B kA1 kA2 _ _ _ ne1 ne2 ne3 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (Ne.symm h2) hA (S1 rfl rfl)

end Lean42

namespace Lean42

section fxmain
variable {α β : ℚ} {a b c tA tB tC : Pt} {post : List Edge} {e1 e2 : Edge} {x0 : Xing}

theorem o2_map1 {γ : Type} (ρ : γ → γ) (k1 k2 : ℚ) (u v : γ) :
    ρ (o2 k1 u k2 v).1 = (o2 k1 (ρ u) k2 (ρ v)).1 := (o2_map ρ k1 k2 u v).1

theorem o2_map2 {γ : Type} (ρ : γ → γ) (k1 k2 : ℚ) (u v : γ) :
    ρ (o2 k1 u k2 v).2 = (o2 k1 (ρ u) k2 (ρ v)).2 := (o2_map ρ k1 k2 u v).2

theorem mem_split3 {γ : Type} (post P1 P2 P3 : List γ) (f g : γ) (hnd : post.Nodup)
    (hp : post = P1 ++ f :: (P2 ++ g :: P3)) : ∀ e ∈ P1 ++ P2 ++ P3, e ∈ post ∧ e ≠ f ∧ e ≠ g := by
  subst hp
  have h1 := List.nodup_middle.1 hnd
  have h2 := (List.nodup_cons.1 h1).2
  have h3 := List.nodup_middle.1 (show ((P1 ++ P2) ++ g :: P3).Nodup by simpa [List.append_assoc] using h2)
  have hmf : f ∉ P1 ++ (P2 ++ g :: P3) := (List.nodup_cons.1 h1).1
  have hmg : g ∉ P1 ++ P2 ++ P3 := (List.nodup_cons.1 h3).1
  intro e he
  refine ⟨by simp only [List.mem_append, List.mem_cons] at he ⊢; tauto, ?_, ?_⟩
  · rintro rfl; apply hmf; simp only [List.mem_append, List.mem_cons] at he ⊢; tauto
  · rintro rfl; exact hmg he

theorem swapN_fix_pair (B R e f : Edge) (he : e ≠ B) (hf : f ≠ B) : swapN B R (e, f) = (e, f) := by
  simp [swapN, swapE, he, hf]

/-- **The step FX.** -/
theorem stepFX (cfg : FXCfg α β a b c tA tB tC post e1 e2 x0) :
    ColEq (gevs α β ((a, b) :: post)) (gevs α β ((a, c) :: (c, b) :: post)) := by
  set ρ := GEv.rename (swapN (a, b) (c, b)) with hρ
  have hBn : (a, b) ∉ post := (List.nodup_cons.1 cfg.hnd).1
  have hfB : ∀ g ∈ post, g ≠ (a, b) := fun g hg h => hBn (h ▸ hg)
  have hRpost : (c, b) ∉ post := fun h => cfg.hRn (List.mem_cons_of_mem _ h)
  have hfR : ∀ g ∈ post, g ≠ (c, b) := fun g hg h => hRpost (h ▸ hg)
  have hpostnd : post.Nodup := (List.nodup_cons.1 cfg.hnd).2
  have h1B := hfB e1 cfg.he1
  have h2B := hfB e2 cfg.he2
  have h1R := hfR e1 cfg.he1
  have h2R := hfR e2 cfg.he2
  -- the path
  obtain ⟨y1, y2, E1, E2, A, C, hy1, hy2, hB1, hB2, hkey, gB, garc, hACc⟩ := fx_arc cfg
  -- the crossing seen from `e2`
  have hz0 := (xing_data α β e1 e2 x0 cfg.hx).1.1 cfg.hov
  obtain ⟨xx2, hxx2, hxs2, -, hxo2⟩ := xing_swap α β e1 e2 x0 cfg.hx (ne_of_gt hz0)
  have hpt := xing_point α β e1 e2 x0 cfg.hx
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have hin2 : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 e2.1 e2.2 xx2.s) := by
    intro k; rw [hxs2, ← cd_prj k _ _ hpt]; exact cfg.hin k
  have hNF1 : ∀ g ∈ post, g ≠ e1 → g ≠ e2 → NoShared α β a b c e1.1 e1.2 g.1 g.2 := fun g hg h1 h2 =>
    cfg.hNF e1 cfg.he1 g hg (Ne.symm h1) (fun h => h2 h.2) (fun h => cfg.h12 h.1)
  have hNF2 : ∀ g ∈ post, g ≠ e2 → g ≠ e1 → NoShared α β a b c e2.1 e2.2 g.1 g.2 := fun g hg h1 h2 =>
    cfg.hNF e2 cfg.he2 g hg (Ne.symm h1) (fun h => cfg.h12 h.1.symm) (fun h => h2 h.2)
  have hn21 : nonAdj e2 e1 = true := (nonAdj_symm e1 e2).trans cfg.hn12
  obtain ⟨yB1, -, EB1, A1, C1, hyB1, -, -, hEB1c, hEB1o, hEB1p, hk1, g1o, g1n, h1c⟩ :=
    fx_strand cfg.hO cfg.hnd cfg.hRn cfg.hpd cfg.hpd' cfg.hpa cfg.hpb cfg.hpc cfg.hdr e1 e2 cfg.he1 cfg.he2 cfg.hp1 cfg.hL1
      x0 cfg.hx cfg.hn12 cfg.hin hNF1
  obtain ⟨yB2, -, EB2, A2, C2, hyB2, -, -, hEB2c, hEB2o, hEB2p, hk2, g2o, g2n, h2c⟩ :=
    fx_strand cfg.hO cfg.hnd cfg.hRn cfg.hpd cfg.hpd' cfg.hpa cfg.hpb cfg.hpc cfg.hdr e2 e1 cfg.he2 cfg.he1 cfg.hp2 cfg.hL2
      xx2 hxx2 hn21 hin2 hNF2
  have hyy1 : yB1 = y1 := Option.some.inj (hyB1.symm.trans hy1)
  have hyy2 : yB2 = y2 := Option.some.inj (hyB2.symm.trans hy2)
  subst hyy1
  subst hyy2
  -- the events, explicitly
  obtain ⟨hn1B, -, -, -, hfr1⟩ := cfg.hp1
  obtain ⟨hn2B, -, -, -, hfr2⟩ := cfg.hp2
  obtain ⟨hA1, -⟩ := arc_event (tA := tA) (tB := tB) (tC := tC) cfg.hO 2 e1 cfg.hpa cfg.hpb cfg.hpc cfg.hdr hn1B yB1 hyB1 hfr1.toOpen
  obtain ⟨hA2, -⟩ := arc_event (tA := tA) (tB := tB) (tC := tC) cfg.hO 2 e2 cfg.hpa cfg.hpb cfg.hpc cfg.hdr hn2B yB2 hyB2 hfr2.toOpen
  have hA1' : ev1 α β (a, b) e1 = some (yB1.t, ⟨if yB1.eOver then (e1, (a, b)) else ((a, b), e1), !yB1.eOver, yB1.pos⟩) := hA1
  have hA2' : ev1 α β (a, b) e2 = some (yB2.t, ⟨if yB2.eOver then (e2, (a, b)) else ((a, b), e2), !yB2.eOver, yB2.pos⟩) := hA2
  have hE1 := (Prod.mk.inj (Option.some.inj (hB1.symm.trans hA1'))).2
  have hE2 := (Prod.mk.inj (Option.some.inj (hB2.symm.trans hA2'))).2
  have hxo2' : xx2.eOver = false := by rw [hxo2, cfg.hov]; rfl
  have hpos0 := pos_of_xing α β e1 e2 x0 cfg.hx
  have hposx := pos_of_xing α β e2 e1 xx2 hxx2
  simp only [cfg.hov, if_true] at hpos0
  simp only [hxo2', Bool.false_eq_true, if_false] at hposx
  have hpp : xx2.pos = x0.pos := by rw [hpos0, hposx]
  -- the renamed events
  have rE1 : ρ E1 = ⟨if yB1.eOver then (e1, (c, b)) else ((c, b), e1), !yB1.eOver, yB1.pos⟩ := by
    rw [hE1, hρ]; cases yB1.eOver <;> simp [GEv.rename, swapN, swapE, h1B]
  have rE2 : ρ E2 = ⟨if yB2.eOver then (e2, (c, b)) else ((c, b), e2), !yB2.eOver, yB2.pos⟩ := by
    rw [hE2, hρ]; cases yB2.eOver <;> simp [GEv.rename, swapN, swapE, h2B]
  have rEB1 : ρ EB1 = ⟨if yB1.eOver then (e1, (c, b)) else ((c, b), e1), yB1.eOver, yB1.pos⟩ := by
    rw [hρ]; simp only [GEv.rename, hEB1c, hEB1o, hEB1p]; cases yB1.eOver <;> simp [swapN, swapE, h1B]
  have rEB2 : ρ EB2 = ⟨if yB2.eOver then (e2, (c, b)) else ((c, b), e2), yB2.eOver, yB2.pos⟩ := by
    rw [hρ]; simp only [GEv.rename, hEB2c, hEB2o, hEB2p]; cases yB2.eOver <;> simp [swapN, swapE, h2B]
  have rX1 : ρ (⟨if x0.eOver then (e1, e2) else (e2, e1), x0.eOver, x0.pos⟩ : GEv CName) = ⟨(e1, e2), true, x0.pos⟩ := by
    rw [hρ]; simp [GEv.rename, cfg.hov, swapN_fix_pair _ _ _ _ h1B h2B]
  have rX2 : ρ (⟨if xx2.eOver then (e2, e1) else (e1, e2), xx2.eOver, xx2.pos⟩ : GEv CName) = ⟨(e1, e2), false, x0.pos⟩ := by
    rw [hρ]; simp [GEv.rename, hxo2', hpp, swapN_fix_pair _ _ _ _ h1B h2B]
  -- the sign conditions, from the three-line identity
  have xp12 := xing_point α β e1 e2 x0 cfg.hx
  have xp1B := xing_point α β e1 (a, b) yB1 hyB1
  have xp2B := xing_point α β e2 (a, b) yB2 hyB2
  have hp1 := pos_of_xing α β e1 (a, b) yB1 hyB1
  have hp2 := pos_of_xing α β e2 (a, b) yB2 hyB2
  have d12 := det2_ne_of_xing α β e1 e2 x0 cfg.hx
  have d1B := det2_ne_of_xing α β e1 (a, b) yB1 hyB1
  have d2B := det2_ne_of_xing α β e2 (a, b) yB2 hyB2
  have hk2' : yB2.s ≠ x0.t := by rw [← hxs2]; exact hk2
  have S1 : yB1.eOver = true → yB2.eOver = true →
      ((x0.pos = yB1.pos) ↔ (decide (x0.t < yB2.s) = decide (yB1.t < yB2.t))) := by
    intro h1 _
    rw [hpos0, hp1, h1, if_pos rfl]
    have := three_line_edges α β e1 e2 (a, b) x0.s yB1.s x0.t yB2.s yB1.t yB2.t xp12 xp1B xp2B
    exact sign_from_three _ _ _ _ x0.t yB2.s yB1.t yB2.t this d12 d1B rfl rfl (Ne.symm hk2') hkey
  have S2 : yB1.eOver = false → yB2.eOver = false →
      ((yB1.pos = yB2.pos) ↔ (decide (yB1.s < x0.s) = decide (yB2.s < x0.t))) := by
    intro h1 h2
    rw [hp1, hp2, h1, h2]
    simp only [Bool.false_eq_true, if_false]
    have := three_line_edges α β (a, b) e1 e2 yB1.t yB2.t yB1.s x0.s yB2.s x0.t xp1B.symm xp2B.symm xp12
    exact sign_from_three _ _ _ _ yB1.s x0.s yB2.s x0.t this (det2_swap_ne d1B) (det2_swap_ne d2B) rfl rfl hk1 hk2'
  have S3 : yB1.eOver = true → yB2.eOver = false →
      ((yB1.pos = x0.pos) ↔ (decide (yB1.t < yB2.t) = decide (x0.t < yB2.s))) := by
    intro h1 _
    rw [hp1, hpos0, h1, if_pos rfl]
    have := three_line_edges α β e1 (a, b) e2 yB1.s x0.s yB1.t yB2.t x0.t yB2.s xp1B xp12 xp2B.symm
    exact sign_from_three _ _ _ _ yB1.t yB2.t x0.t yB2.s this d1B d12 rfl rfl hkey (Ne.symm hk2')
  have hpat := fx_pattern cfg.hO e1.1 e1.2 e2.1 e2.2 x0 cfg.hx cfg.hov cfg.hin cfg.hdr cfg.hpa cfg.hpb hfr1 hfr2
    yB1 yB2 hyB1 hyB2
  obtain ⟨x, y, z, hx3, hy3, hz3, hD⟩ := fx_roles e1 e2 (c, b) cfg.h12 h1R h2R yB1.eOver yB2.eOver yB1.pos yB2.pos x0.pos
    yB1.t yB2.t yB1.s x0.s yB2.s x0.t hkey hk1 hk2' hpat S1 S2 S3
  -- the names outside the three crossings
  set Out : GEv CName → Prop := fun w => ∃ u : Edge, u ≠ e1 ∧ u ≠ e2 ∧ u ≠ (c, b) ∧ (w.cid.1 = u ∨ w.cid.2 = u) with hOut
  have out_of : ∀ (w : GEv CName) (u v : Edge), u ≠ e1 → u ≠ e2 → u ≠ (c, b) → u ≠ (a, b) →
      (w.cid = (u, v) ∨ w.cid = (v, u)) → Out (ρ w) := by
    intro w u v h1 h2 h3 h4 hc
    refine ⟨u, h1, h2, h3, ?_⟩
    rcases hc with hc | hc <;> simp [hρ, GEv.rename, hc, swapN, swapE, h4]
  have hX : ∀ e ∈ post, ∀ w ∈ gcode α β ((a, b) :: post) e, w ∈ gevs α β ((a, b) :: post) := by
    intro e he w hw; rw [gevs_eq, List.mem_flatMap]; exact ⟨e, List.mem_cons_of_mem _ he, hw⟩
  have outA : ∀ w ∈ A ++ C, Out (ρ w) := by
    intro w hw
    obtain ⟨γ, hγ, hγ1, hγ2, hc⟩ := hACc w hw
    exact out_of w γ (a, b) hγ1 hγ2 (hfR γ hγ) (hfB γ hγ) hc
  have outS : ∀ e ∈ post, e ≠ e1 → e ≠ e2 → ∀ w ∈ gcode α β ((a, b) :: post) e, Out (ρ w) := by
    intro e he h1 h2 w hw
    obtain ⟨f, -, hc⟩ := gcode_cid _ _ _ _ _ hw
    exact out_of w e f h1 h2 (hfR e he) (hfB e he) hc
  have out1 : ∀ w ∈ A1 ++ C1, Out (ρ w) := by
    intro w hw
    obtain ⟨g, hg, hg2, hc⟩ := h1c w hw
    have hwX : w ∈ gevs α β ((a, b) :: post) := hX e1 cfg.he1 w (by
      rw [g1o]; rcases List.mem_append.1 hw with h | h <;> simp [h])
    have hne := gevs_cid_ne _ _ _ w hwX
    have hg1 : g ≠ e1 := by
      intro h; subst h; rcases hc with hc | hc <;> rw [hc] at hne <;> exact hne rfl
    exact out_of w g e1 hg1 hg2 (hfR g hg) (hfB g hg) hc.symm
  have out2 : ∀ w ∈ A2 ++ C2, Out (ρ w) := by
    intro w hw
    obtain ⟨g, hg, hg1, hc⟩ := h2c w hw
    have hwX : w ∈ gevs α β ((a, b) :: post) := hX e2 cfg.he2 w (by
      rw [g2o]; rcases List.mem_append.1 hw with h | h <;> simp [h])
    have hne := gevs_cid_ne _ _ _ w hwX
    have hg2 : g ≠ e2 := by
      intro h; subst h; rcases hc with hc | hc <;> rw [hc] at hne <;> exact hne rfl
    exact out_of w g e2 hg1 hg2 (hfR g hg) (hfB g hg) hc.symm
  have hnotXYZ : ∀ w : GEv CName, Out w → w.cid ≠ x ∧ w.cid ≠ y ∧ w.cid ≠ z := by
    rintro w ⟨u, hu1, hu2, hu3, hw⟩
    exact ⟨name_out e1 e2 (c, b) w.cid u hu1 hu2 hu3 hw x.1 x.2 hx3.1 hx3.2,
      name_out e1 e2 (c, b) w.cid u hu1 hu2 hu3 hw y.1 y.2 hy3.1 hy3.2,
      name_out e1 e2 (c, b) w.cid u hu1 hu2 hu3 hw z.1 z.2 hz3.1 hz3.2⟩
  -- the strands other than the crossing ones
  have hstr0 : ∀ e ∈ post, e ≠ e1 → e ≠ e2 →
      gcode α β ((a, c) :: (c, b) :: post) e = (gcode α β ((a, b) :: post) e).map ρ := by
    intro e he h1 h2
    obtain ⟨hL, hcase⟩ := cfg.hstr e he h1 h2
    exact a0_strand cfg.hO [] post cfg.hnd cfg.hRn cfg.hpd cfg.hpd' cfg.hpa cfg.hpb cfg.hpc cfg.hdr e he hL hcase
      (fun f hf hef => cfg.hNF e he f hf hef (fun h => h1 h.1) (fun h => h2 h.1))
  have hren : ColEq (gevs α β ((a, b) :: post)) ((gevs α β ((a, b) :: post)).map ρ) :=
    colEq_renameOn _ _ (names_inj_swap α β (a, b) (c, b) _ cfg.hRn)
  rw [← hρ] at garc g1n g2n
  rw [hxs2] at g2o g2n
  obtain ⟨P1, P2, P3, hord⟩ := split_two post e1 e2 cfg.he1 cfg.he2 cfg.h12
  have hmemP := fun f g hp => mem_split3 post P1 P2 P3 f g hpostnd hp
  rcases hord with hp | hp
  · -- `e1` comes first
    obtain ⟨hold, hnew⟩ := fx_codes ((a, b) :: post) ((a, c) :: (c, b) :: post) (a, b) (a, c) (c, b) e1 e2 P1 P2 P3 ρ
      (by rw [hp]) (by rw [hp]) A C A1 C1 A2 C2 _ _ _ _ _ _ gB garc g1o g1n g2o g2n
      (fun e he => hstr0 e (hmemP e1 e2 hp e he).1 (hmemP e1 e2 hp e he).2.1 (hmemP e1 e2 hp e he).2.2)
    rw [hnew]
    refine hren.trans ?_
    rw [hold]
    simp only [o2_map1, o2_map2, rE1, rE2, rEB1, rEB2, rX1, rX2]
    refine colEq_R3_any _ _ _ _ _ _ _ _ _ _ x y z ?_ hD
    intro w hw
    apply hnotXYZ
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hw
    rcases hw with ⟨v, hv, rfl⟩ | (⟨v, hv, rfl⟩ | ⟨v, ⟨e, he, hv⟩, rfl⟩ | ⟨v, hv, rfl⟩) |
      (⟨v, hv, rfl⟩ | ⟨v, ⟨e, he, hv⟩, rfl⟩ | ⟨v, hv, rfl⟩) | (⟨v, hv, rfl⟩ | ⟨v, ⟨e, he, hv⟩, rfl⟩)
    · exact outA v (List.mem_append_left _ hv)
    · exact outA v (List.mem_append_right _ hv)
    · obtain ⟨h1, h2, h3⟩ := hmemP e1 e2 hp e (by simp [he]); exact outS e h1 h2 h3 v hv
    · exact out1 v (List.mem_append_left _ hv)
    · exact out1 v (List.mem_append_right _ hv)
    · obtain ⟨h1, h2, h3⟩ := hmemP e1 e2 hp e (by simp [he]); exact outS e h1 h2 h3 v hv
    · exact out2 v (List.mem_append_left _ hv)
    · exact out2 v (List.mem_append_right _ hv)
    · obtain ⟨h1, h2, h3⟩ := hmemP e1 e2 hp e (by simp [he]); exact outS e h1 h2 h3 v hv
  · -- `e2` comes first
    obtain ⟨hold, hnew⟩ := fx_codes ((a, b) :: post) ((a, c) :: (c, b) :: post) (a, b) (a, c) (c, b) e2 e1 P1 P2 P3 ρ
      (by rw [hp]) (by rw [hp]) A C A2 C2 A1 C1 _ _ _ _ _ _ gB garc g2o g2n g1o g1n
      (fun e he => hstr0 e (hmemP e2 e1 hp e he).1 (hmemP e2 e1 hp e he).2.2 (hmemP e2 e1 hp e he).2.1)
    rw [hnew]
    refine hren.trans ?_
    rw [hold]
    simp only [o2_map1, o2_map2, rE1, rE2, rEB1, rEB2, rX1, rX2]
    refine colEq_R3_any _ _ _ _ _ _ _ _ _ _ x y z ?_ (disj6_swap _ _ _ _ _ _ _ _ _ hD)
    intro w hw
    apply hnotXYZ
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hw
    rcases hw with ⟨v, hv, rfl⟩ | (⟨v, hv, rfl⟩ | ⟨v, ⟨e, he, hv⟩, rfl⟩ | ⟨v, hv, rfl⟩) |
      (⟨v, hv, rfl⟩ | ⟨v, ⟨e, he, hv⟩, rfl⟩ | ⟨v, hv, rfl⟩) | (⟨v, hv, rfl⟩ | ⟨v, ⟨e, he, hv⟩, rfl⟩)
    · exact outA v (List.mem_append_left _ hv)
    · exact outA v (List.mem_append_right _ hv)
    · obtain ⟨h1, h2, h3⟩ := hmemP e2 e1 hp e (by simp [he]); exact outS e h1 h3 h2 v hv
    · exact out2 v (List.mem_append_left _ hv)
    · exact out2 v (List.mem_append_right _ hv)
    · obtain ⟨h1, h2, h3⟩ := hmemP e2 e1 hp e (by simp [he]); exact outS e h1 h3 h2 v hv
    · exact out1 v (List.mem_append_left _ hv)
    · exact out1 v (List.mem_append_right _ hv)
    · obtain ⟨h1, h2, h3⟩ := hmemP e2 e1 hp e (by simp [he]); exact outS e h1 h3 h2 v hv

end fxmain

end Lean42
