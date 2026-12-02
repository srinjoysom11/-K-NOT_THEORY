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
  hzT : z ∈ tri a b c
  hz'T : z' ∈ tri a b c
  /-- both ends on the same side of `T`: `ac` (first coordinate `0`) or `cb` (coordinates summing to `1`) -/
  hside : ((ch α β a b c z).1 = 0 ∧ (ch α β a b c z').1 = 0) ∨
    ((ch α β a b c z).1 + (ch α β a b c z).2 = 1 ∧ (ch α β a b c z').1 + (ch α β a b c z').2 = 1)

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

/-! ### Edges of `E` in a step -/

/-- a point at which two barycentric coordinates of a triangle vanish is drawn at a corner -/
theorem corner_of_two {tA tB tC : Pt} (hO : Odet α β tA tB tC ≠ 0) (X : Pt) {j k : Fin 3} (hjk : j ≠ k)
    (hj : cd α β tA tB tC j X = 0) (hk : cd α β tA tB tC k X = 0) :
    prj α β X = prj α β tA ∨ prj α β X = prj α β tB ∨ prj α β X = prj α β tC := by
  have hr := recon hO X
  have key : (lb α β tA tB tC X = 0 ∧ lc α β tA tB tC X = 0) ∨ (lb α β tA tB tC X = 1 ∧ lc α β tA tB tC X = 0) ∨
      (lb α β tA tB tC X = 0 ∧ lc α β tA tB tC X = 1) := by
    simp only [cd, la] at hj hk
    fin_cases j <;> fin_cases k <;> simp at hjk hj hk ⊢
    all_goals first
      | (left; constructor <;> linarith)
      | (right; left; constructor <;> linarith)
      | (right; right; constructor <;> linarith)
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [hr, h1, h2]; ext <;> simp
  · right; left; rw [hr, h1, h2]; ext <;> simp
  · right; right; rw [hr, h1, h2]; ext <;> simp

variable {F : FanCtx α β a b c R s} {z z' : Pt} {onAC : Bool} {θ θ' : ℚ}

theorem GStep.hOt (St : GStep F z z' onAC θ θ') : Odet α β z (lerp3 a b s) z' ≠ 0 := St.hcd.1

/-- an edge of `E` passes through no corner of the fan triangle -/
theorem GStep.noCorner (St : GStep F z z' onAC θ θ') {e : Edge} (he : e ∈ Ech a b R) :
    NoCorner α β z (lerp3 a b s) z' e.1 e.2 := by
  intro t ht0 ht1 j k hjk hj hk
  have hcp : ∀ x : Pt, prj α β (lerp3 e.1 e.2 t) = prj α β x → cp α β a b c e t = ch α β a b c x :=
    fun x h => ch_of_prj h
  rcases corner_of_two St.hOt _ hjk hj hk with h | h | h
  · exact F.noE_z St.hz St.hzb he t ht0.le ht1.le (hcp _ h)
  · have := hcp _ h
    rw [ch_bs F.hO] at this
    rcases F.hab e he t s ht0.le ht1.le this with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  · exact F.noE_z St.hz' St.hzb' he t ht0.le ht1.le (hcp _ h)

/-- a crossing of `E` with the side `L = (z, z')` is a critical point with slope strictly between the rays -/
theorem GStep.xingL (St : GStep F z z' onAC θ θ') {e : Edge} (he : e ∈ Ech a b R) {x : Xing}
    (hx : xing α β e (z, z') = some x) :
    OnBd (cp α β a b c e x.s) ∧ Crit α β a b c R (cp α β a b c e x.s) ∧
      θ' < tau s (cp α β a b c e x.s) ∧ tau s (cp α β a b c e x.s) < θ := by
  obtain ⟨-, -, x1, x2, x3, x4⟩ := xing_params α β e (z, z') x hx
  have hp : dpt α β e x.s = dpt α β (z, z') x.t := xing_point α β e (z, z') x hx
  rw [dpt_iff_cp F.hO, cp_eq (e := (z, z'))] at hp
  simp only [cp_zero, cp_one] at hp
  obtain ⟨z1, z2, hZ⟩ : ∃ z1 z2 : ℚ, ch α β a b c z = (z1, z2) := ⟨_, _, rfl⟩
  obtain ⟨w1, w2, hW⟩ : ∃ w1 w2 : ℚ, ch α β a b c z' = (w1, w2) := ⟨_, _, rfl⟩
  have hzb := St.hzb; have hzb' := St.hzb'; have hτ := St.hτ; have hτ' := St.hτ'; have hside := St.hside
  rw [hZ] at hzb hτ hside; rw [hW] at hzb' hτ' hside
  rw [hZ, hW] at hp
  simp only at hp hside
  obtain ⟨hz2, ⟨a1, a2, a3⟩, -⟩ := hzb
  obtain ⟨hw2, ⟨b1, b2, b3⟩, -⟩ := hzb'
  simp only at hz2 hw2 a1 a2 a3 b1 b2 b3
  have hθθ : θ' < θ := by
    have := St.hsh; cases onAC <;> simp only [FanShape] at this <;> exact this.2.2.2
  set Y := cp α β a b c e x.s with hY
  have y1 : Y.1 = z1 + x.t * (w1 - z1) := by rw [hp]
  have y2 : Y.2 = z2 + x.t * (w2 - z2) := by rw [hp]
  have hY2 : 0 < Y.2 := by rw [y2]; nlinarith
  -- `gs` is affine along the side; it vanishes at the end on its own ray
  have gz : s - z1 = θ * z2 := by simp only [tau] at hτ; rw [div_eq_iff hz2.ne'] at hτ; linarith
  have gw : s - w1 = θ' * w2 := by simp only [tau] at hτ'; rw [div_eq_iff hw2.ne'] at hτ'; linarith
  have hlt : tau s Y < θ := by
    rw [tau, div_lt_iff₀ hY2, y1, y2]
    nlinarith [mul_pos (sub_pos.2 hθθ) (mul_pos x3 hw2)]
  have hgt : θ' < tau s Y := by
    rw [tau, lt_div_iff₀ hY2, y1, y2]
    nlinarith [mul_pos (sub_pos.2 hθθ) (mul_pos (sub_pos.2 x4) hz2)]
  have hbd : OnBd Y := by
    refine ⟨hY2, ⟨?_, hY2.le, ?_⟩, ?_⟩
    · rw [y1]; nlinarith
    · rw [y1, y2]; nlinarith
    · rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [y1, h1, h2]; ring
      · right; rw [y1, y2]; linear_combination (1 - x.t) * h1 + x.t * h2
  exact ⟨hbd, Or.inr (Or.inr ⟨hbd, e, he, x.s, x1.le, x2.le, rfl⟩), hgt, hlt⟩

/-- `a` and `b` are drawn strictly outside the fan triangle -/
theorem GStep.a_out (St : GStep F z z' onAC θ θ') : ∃ k : Fin 3, cd α β z (lerp3 a b s) z' k a < 0 := by
  rw [St.outside_iff, ch_a]
  right; left
  simp [fB, gs, F.hs0]

theorem GStep.b_out (St : GStep F z z' onAC θ θ') : ∃ k : Fin 3, cd α β z (lerp3 a b s) z' k b < 0 := by
  rw [St.outside_iff, ch_b F.hO]
  right; right
  simp [fR, gs]; linarith [F.hs1]

/-- an edge of `E` is free for the fan triangle -/
theorem GStep.free (St : GStep F z z' onAC θ θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    {e : Edge} (he : e ∈ Ech a b R) : Free α β z (lerp3 a b s) z' e.1 e.2 :=
  free_of_corners e.1 e.2 St.hOt (tri_sub St.hzT (lerp3_mem_tri_ab s F.hs0.le F.hs1.le) St.hz'T)
    (hF3 e he) St.a_out St.b_out

theorem GStep.nonAdjB (St : GStep F z z' onAC θ θ') {e : Edge} (he : e ∈ Ech a b R) :
    nonAdj e (z, lerp3 a b s) = true := by
  have h1 : e.2 ≠ z := by
    intro h; apply F.noE_z St.hz St.hzb he 1 zero_le_one le_rfl; rw [cp_one, h]
  have h2 : lerp3 a b s ≠ e.1 := by
    intro h
    rcases F.hab e he 0 s le_rfl zero_le_one (by rw [cp_zero, ← h, ch_bs F.hO]) with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  have h3 : e ≠ (z, lerp3 a b s) := by
    intro h
    rcases F.hab e he 1 s zero_le_one le_rfl (by rw [cp_one, h, ch_bs F.hO]) with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  simp [nonAdj, h1, h2, h3]

theorem GStep.nonAdjR (St : GStep F z z' onAC θ θ') {e : Edge} (he : e ∈ Ech a b R) :
    nonAdj e (z', lerp3 a b s) = true := by
  have h1 : e.2 ≠ z' := by
    intro h; apply F.noE_z St.hz' St.hzb' he 1 zero_le_one le_rfl; rw [cp_one, h]
  have h2 : lerp3 a b s ≠ e.1 := by
    intro h
    rcases F.hab e he 0 s le_rfl zero_le_one (by rw [cp_zero, ← h, ch_bs F.hO]) with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  have h3 : e ≠ (z', lerp3 a b s) := by
    intro h
    rcases F.hab e he 1 s zero_le_one le_rfl (by rw [cp_one, h, ch_bs F.hO]) with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  simp [nonAdj, h1, h2, h3]

theorem GStep.nonAdjL (St : GStep F z z' onAC θ θ') {e : Edge} (he : e ∈ Ech a b R) :
    nonAdj e (z, z') = true := by
  have h1 : e.2 ≠ z := by
    intro h; apply F.noE_z St.hz St.hzb he 1 zero_le_one le_rfl; rw [cp_one, h]
  have h2 : z' ≠ e.1 := by
    intro h; apply F.noE_z St.hz' St.hzb' he 0 le_rfl zero_le_one; rw [cp_zero, h]
  have h3 : e ≠ (z, z') := by
    intro h; apply F.noE_z St.hz' St.hzb' he 1 zero_le_one le_rfl; rw [cp_one, h]
  simp [nonAdj, h1, h2, h3]

/-- an end of an edge of `E` that is not a critical point with slope between the rays is strictly outside -/
theorem GStep.end_out (St : GStep F z z' onAC θ θ') {e : Edge} (he : e ∈ Ech a b R) {r : ℚ} (hr : r = 0 ∨ r = 1)
    (hnc : ¬ (Crit α β a b c R (cp α β a b c e r) ∧ θ' < tau s (cp α β a b c e r) ∧ tau s (cp α β a b c e r) < θ)) :
    ∃ k : Fin 3, cd α β z (lerp3 a b s) z' k (lerp3 e.1 e.2 r) < 0 := by
  rw [St.outside_iff]
  rcases St.E_end he hr with h | h
  · exact h
  · exact absurd h hnc

theorem lerp3_zero'' (x y : Pt) : lerp3 x y 0 = x := by simp [lerp3]
theorem lerp3_one'' (x y : Pt) : lerp3 x y 1 = y := by simp [lerp3]

/-- **Strands.**  An edge of `E` whose ends are not critical between the rays and which does not cross `L` is a
    passing strand of the fan triangle. -/
theorem GStep.outStrand (St : GStep F z z' onAC θ θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    {e : Edge} (he : e ∈ Ech a b R)
    (h0 : ¬ (Crit α β a b c R (cp α β a b c e 0) ∧ θ' < tau s (cp α β a b c e 0) ∧ tau s (cp α β a b c e 0) < θ))
    (h1 : ¬ (Crit α β a b c R (cp α β a b c e 1) ∧ θ' < tau s (cp α β a b c e 1) ∧ tau s (cp α β a b c e 1) < θ))
    (hL : (xing α β e (z, z')).isSome = false) :
    OutStrand α β z (lerp3 a b s) z' e := by
  have o0 := St.end_out he (Or.inl rfl) h0
  have o1 := St.end_out he (Or.inr rfl) h1
  rw [lerp3_zero''] at o0; rw [lerp3_one''] at o1
  exact ⟨St.free hF3 he, o0, o1, St.noCorner he, hL, St.nonAdjB he, St.nonAdjR he⟩

end step

end Lean42
