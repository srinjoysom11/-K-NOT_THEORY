/-
  Lean42.FanStep -- one step of the fan: the edges of the polygon relative to the fan triangle `(z, b*, z')`.

  `GStep` collects the data of a step with two finite slopes `θ > θ'`: the fan triangle has the chart form of
  `FanCd`, its ends `z`, `z'` are boundary points with admissible slopes.  This file shows:
  * a fan edge that crosses none of the three sides and has no interior point strictly inside is inert
    (`inert_of_nx`);
  * a point strictly inside the fan triangle is inside `T` with slope strictly between the rays (`inside_open`);
  * a vertex of `E` is strictly outside the fan triangle, or it is a critical point with slope strictly between the
    rays (`E_end`).
-/
import Lean42.FanLoc
import Lean42.FanState

set_option autoImplicit false

namespace Lean42

section helpers
variable {α β : ℚ}

/-- no crossing means no event -/
theorem xing_none_of_NX {e f : Edge} (h : NX α β e f) : xing α β e f = none := by
  cases hx : xing α β e f with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨-, -, x1, x2, x3, x4⟩ := xing_params α β e f x hx
    have hp : dpt α β e x.s = dpt α β f x.t := xing_point α β e f x hx
    rcases h x.s x.t x1.le x2.le x3.le x4.le hp with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact x2.ne h1
    · exact x1.ne' h1

theorem ev1_none_of_NX {e f : Edge} (h : NX α β e f) : ev1 α β e f = none := by
  unfold ev1
  split
  · simp [evFrom, xing_none_of_NX h]
  · rfl

end helpers

/-- a point strictly inside a fan triangle with finite slopes is inside `T` -/
theorem inside_open {s : ℚ} {onAC : Bool} {θ θ' : ℚ} (hsh : FanShape s onAC (some θ) (some θ')) (Y : ℚ × ℚ)
    (h : 0 < fL onAC Y ∧ 0 < fB s (some θ) Y ∧ 0 < fR s (some θ') Y) : OpenT Y := by
  obtain ⟨y1, y2⟩ := Y
  obtain ⟨hL, hB, hR⟩ := h
  simp only [fB, fR, gs] at hB hR
  cases onAC with
  | true =>
    simp only [FanShape] at hsh
    obtain ⟨hs0, hs1, hts, htt⟩ := hsh
    simp only [fL, if_true] at hL
    have hy2 : 0 < y2 := by nlinarith
    have hy2' : y2 < 1 := by nlinarith
    refine ⟨hL, hy2, ?_⟩
    simp only
    nlinarith
  | false =>
    simp only [FanShape] at hsh
    obtain ⟨hs0, hs1, hts, htt⟩ := hsh
    simp only [fL, Bool.false_eq_true, if_false] at hL
    have hy2 : 0 < y2 := by nlinarith
    refine ⟨?_, hy2, by simp only; linarith⟩
    simp only
    rcases le_or_gt θ 0 with h0 | h0
    · nlinarith
    · nlinarith

section step
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

/-- the data of a fan step with finite slopes `θ > θ'` -/
structure GStep (F : FanCtx α β a b c R s) (z z' : Pt) (onAC : Bool) (θ θ' : ℚ) : Prop where
  hsh : FanShape s onAC (some θ) (some θ')
  hcd : FanCd α β a b c z (lerp3 a b s) z' s onAC (some θ) (some θ')
  hz : RayOK α β a b c R s z
  hz' : RayOK α β a b c R s z'
  hzb : OnBd (ch α β a b c z)
  hzb' : OnBd (ch α β a b c z')
  hτ : tau s (ch α β a b c z) = θ
  hτ' : tau s (ch α β a b c z') = θ'

variable {F : FanCtx α β a b c R s} {z z' : Pt} {onAC : Bool} {θ θ' : ℚ}

/-- strictly inside the fan triangle, read in the chart -/
theorem GStep.inside_iff (St : GStep F z z' onAC θ θ') (X : Pt) :
    (∀ k : Fin 3, 0 < cd α β z (lerp3 a b s) z' k X) ↔
      0 < fL onAC (ch α β a b c X) ∧ 0 < fB s (some θ) (ch α β a b c X) ∧
        0 < fR s (some θ') (ch α β a b c X) :=
  fanCd_inside St.hcd X

theorem GStep.outside_iff (St : GStep F z z' onAC θ θ') (X : Pt) :
    (∃ k : Fin 3, cd α β z (lerp3 a b s) z' k X < 0) ↔
      fL onAC (ch α β a b c X) < 0 ∨ fB s (some θ) (ch α β a b c X) < 0 ∨
        fR s (some θ') (ch α β a b c X) < 0 :=
  fanCd_outside St.hcd X

/-- strictly inside means: in the open triangle, with slope strictly between the rays -/
theorem GStep.inside_btw (St : GStep F z z' onAC θ θ') {X : Pt}
    (h : ∀ k : Fin 3, 0 < cd α β z (lerp3 a b s) z' k X) :
    OpenT (ch α β a b c X) ∧ θ' < tau s (ch α β a b c X) ∧ tau s (ch α β a b c X) < θ := by
  have h' := (St.inside_iff X).1 h
  have ho := inside_open St.hsh _ h'
  have hb := (inside_iff_btw s onAC (some θ) (some θ') _ ho).1 h'
  exact ⟨ho, hb.2 θ' rfl, hb.1 θ rfl⟩

/-- **Fan edges.**  A fan edge crossing none of the sides, with no interior point strictly inside, is inert. -/
theorem GStep.inert_of_nx (_St : GStep F z z' onAC θ θ') {f : Edge}
    (hL : NX α β f (z, z')) (hB : NX α β f (z, lerp3 a b s)) (hR : NX α β f (z', lerp3 a b s))
    (hin : ∀ r : ℚ, 0 < r → r < 1 → ¬ ∀ k : Fin 3, 0 < cd α β z (lerp3 a b s) z' k (lerp3 f.1 f.2 r)) :
    Inert α β z (lerp3 a b s) z' f :=
  ⟨ev1_none_of_NX hL, ev1_none_of_NX hB, ev1_none_of_NX hR, hin⟩

/-- **Vertices of `E`.**  An end of an edge of `E` is strictly outside the fan triangle, or a critical point with
    slope strictly between the rays (strictly inside, or on the side `L`). -/
theorem GStep.E_end (St : GStep F z z' onAC θ θ') {e : Edge} (he : e ∈ Ech a b R) {r : ℚ} (hr : r = 0 ∨ r = 1) :
    (fL onAC (cp α β a b c e r) < 0 ∨ fB s (some θ) (cp α β a b c e r) < 0 ∨
        fR s (some θ') (cp α β a b c e r) < 0) ∨
      (Crit α β a b c R (cp α β a b c e r) ∧ θ' < tau s (cp α β a b c e r) ∧ tau s (cp α β a b c e r) < θ) := by
  have hr0 : 0 ≤ r := by rcases hr with rfl | rfl <;> norm_num
  have hr1 : r ≤ 1 := by rcases hr with rfl | rfl <;> norm_num
  have hcritO : OpenT (cp α β a b c e r) → Crit α β a b c R (cp α β a b c e r) := by
    intro ho
    rcases hr with rfl | rfl
    · exact F.crit_vtx0 he ho
    · exact F.crit_vtx1 he ho
  rcases fan_loc St.hsh (cp α β a b c e r) with h | h | ⟨ho, h⟩ | ⟨hb, h1, h2⟩ | h
  · exact Or.inl h
  · have ho := inside_open St.hsh _ h
    have hb := (inside_iff_btw s onAC (some θ) (some θ') _ ho).1 h
    exact Or.inr ⟨hcritO ho, hb.2 θ' rfl, hb.1 θ rfl⟩
  · exfalso
    rcases h with h | h
    · exact F.no_crit_on St.hz (hcritO ho) ho (by rw [h, St.hτ])
    · exact F.no_crit_on St.hz' (hcritO ho) ho (by rw [h, St.hτ'])
  · have hc : Crit α β a b c R (cp α β a b c e r) := Or.inr (Or.inr ⟨hb, e, he, r, hr0, hr1, rfl⟩)
    rcases eq_or_lt_of_le h1 with h1 | h1
    · exfalso
      have := onBd_slope_inj F.hs0 F.hs1 hb St.hzb' (by rw [← h1, St.hτ'])
      exact F.noE_z St.hz' St.hzb' he r hr0 hr1 this
    rcases eq_or_lt_of_le h2 with h2 | h2
    · exfalso
      have := onBd_slope_inj F.hs0 F.hs1 hb St.hzb (by rw [h2, St.hτ])
      exact F.noE_z St.hz St.hzb he r hr0 hr1 this
    exact Or.inr ⟨hc, h1, h2⟩
  · exfalso
    rcases F.hab e he r s hr0 hr1 h with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]

end step

end Lean42
