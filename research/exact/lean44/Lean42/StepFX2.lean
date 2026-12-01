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
