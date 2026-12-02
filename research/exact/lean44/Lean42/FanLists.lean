import Lean42.FanBd

set_option autoImplicit false

namespace Lean42

variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

/-- the fan edges along the boundary from `a` to `bp l` -/
def Tl (a b c : Pt) (l : ℚ) : List Edge :=
  if l ≤ 1 then [(bp a b c 0, bp a b c l)] else [(bp a b c 0, bp a b c 1), (bp a b c 1, bp a b c l)]

/-- an admissible fan point -/
def GoodPt (F : FanCtx α β a b c R s) (l : ℚ) : Prop :=
  0 < l ∧ l < 2 ∧ RayOK α β a b c R s (bp a b c l)

theorem goodPt_iff (F : FanCtx α β a b c R s) (l : ℚ) :
    GoodPt F l ↔ (0 < l ∧ l < 2 ∧ RayOK α β a b c R s (bp a b c l)) := Iff.rfl

/-! ### Helpers -/

theorem dpt_ac' {x : ℚ} (h : x ≤ 1) : dpt α β (a, c) x = prj α β (bp a b c x) := by
  rw [dpt_eq_prj, bp_ac h]

theorem dpt_cb' {x : ℚ} (h : 1 ≤ x) : dpt α β (c, b) (x - 1) = prj α β (bp a b c x) := by
  rw [dpt_eq_prj, bp_cb h]

theorem FanCtx.ne_bp (F : FanCtx α β a b c R s) {l : ℚ} (hl : GoodPt F l) {e : Edge} (he : e ∈ Ech a b R)
    {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : dpt α β e r ≠ prj α β (bp a b c l) := by
  obtain ⟨hl0, hl2, hz⟩ := hl
  intro h
  rw [dpt_eq_prj] at h
  have hc := ch_of_prj (a := a) (b := b) (c := c) h
  have hzb : OnBd (ch α β a b c (bp a b c l)) := by
    rw [ch_bp F.hO]; exact bpc_onBd hl0 hl2
  exact F.noE_z hz hzb he r hr0 hr1 hc

theorem FanCtx.ne_piv (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R) {r : ℚ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : dpt α β e r ≠ dpt α β (a, b) s := by
  intro h
  rw [dpt_iff_cp F.hO] at h
  have h2 : cp α β a b c e r = (s, 0) := by
    rw [h]; exact ch_bs F.hO
  rcases F.hab e he r s hr0 hr1 h2 with h3 | h3
  · exact lt_irrefl _ h3
  · linarith [F.hs1]

/-! ### Kinds of boundary edges -/

theorem FanCtx.fk_bedge (F : FanCtx α β a b c R s) {x y : ℚ} (hb : BEdge x y)
    (hx : x = 0 ∨ x = 1 ∨ GoodPt F x) (hy : y = 1 ∨ y = 2 ∨ GoodPt F y) :
    FK α β a b c R s (bp a b c x, bp a b c y) := by
  obtain ⟨hx0, hxy, hy2, hs⟩ := hb
  by_cases h1 : y ≤ 1
  · have hx1 : x ≤ 1 := by linarith
    refine Or.inl ⟨x, y, hx0, hxy, h1, ?_, ?_, ?_⟩
    · show (bp a b c x, bp a b c y) = (lerp3 a c x, lerp3 a c y)
      rw [bp_ac hx1, bp_ac h1]
    · intro hne e he r h0 h1'
      have hG : GoodPt F x := by
        rcases hx with h | h | h
        · exact absurd h hne
        · exfalso; linarith
        · exact h
      rw [dpt_ac' hx1]
      exact F.ne_bp hG he h0 h1'
    · intro hne e he r h0 h1'
      have hG : GoodPt F y := by
        rcases hy with h | h | h
        · exfalso; exact hne h
        · exfalso; linarith
        · exact h
      rw [dpt_ac' h1]
      exact F.ne_bp hG he h0 h1'
  · have hx1 : 1 ≤ x := hs.resolve_right h1
    have hy1 : 1 ≤ y := by linarith
    refine Or.inr (Or.inl ⟨x - 1, y - 1, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩)
    · show (bp a b c x, bp a b c y) = (lerp3 c b (x - 1), lerp3 c b (y - 1))
      rw [bp_cb hx1, bp_cb hy1]
    · intro hne e he r h0 h1'
      have hG : GoodPt F x := by
        rcases hx with h | h | h
        · exfalso; linarith
        · exfalso; exact hne (by linarith)
        · exact h
      rw [dpt_cb' hx1]
      exact F.ne_bp hG he h0 h1'
    · intro hne e he r h0 h1'
      have hG : GoodPt F y := by
        rcases hy with h | h | h
        · exfalso; linarith
        · exfalso; exact hne (by linarith)
        · exact h
      rw [dpt_cb' hy1]
      exact F.ne_bp hG he h0 h1'

theorem FanCtx.fk_ray (F : FanCtx α β a b c R s) {l : ℚ} (hl : GoodPt F l) :
    FK α β a b c R s (bp a b c l, lerp3 a b s) := by
  obtain ⟨hl0, hl2, hz⟩ := hl
  refine Or.inr (Or.inr (Or.inr ⟨bp a b c l, hz, ?_, rfl⟩))
  rw [ch_bp F.hO]; exact bpc_onBd hl0 hl2

theorem FanCtx.fk_bsb (F : FanCtx α β a b c R s) : FK α β a b c R s (lerp3 a b s, b) := by
  refine Or.inr (Or.inr (Or.inl ⟨s, 1, F.hs0.le, F.hs1, le_rfl, ?_, ?_, fun h => absurd rfl h⟩))
  · show (lerp3 a b s, b) = (lerp3 a b s, lerp3 a b 1)
    rw [lerp3_one']
  · intro _ e he r h0 h1
    exact F.ne_piv he h0 h1

theorem FanCtx.fk_abs (F : FanCtx α β a b c R s) : FK α β a b c R s (a, lerp3 a b s) := by
  refine Or.inr (Or.inr (Or.inl ⟨0, s, le_rfl, F.hs0, F.hs1.le, ?_, fun h => absurd rfl h, ?_⟩))
  · show (a, lerp3 a b s) = (lerp3 a b 0, lerp3 a b s)
    rw [lerp3_zero']
  · intro hne e he r h0 h1
    exact F.ne_piv he h0 h1

/-! ### The boundary edges of `Tl` -/

theorem Tl_mem {l : ℚ} (hl0 : 0 < l) (hl2 : l ≤ 2) : ∀ f ∈ Tl a b c l, ∃ x y : ℚ,
    BEdge x y ∧ y ≤ l ∧ (x = 0 ∨ x = 1) ∧ (y = 1 ∨ y = l) ∧ f = (bp a b c x, bp a b c y) := by
  intro f hf
  unfold Tl at hf
  split_ifs at hf with h
  · rw [List.mem_singleton] at hf
    exact ⟨0, l, ⟨le_rfl, hl0, hl2, Or.inr (by linarith)⟩, le_rfl, Or.inl rfl, Or.inr rfl, hf⟩
  · rw [List.mem_cons, List.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨0, 1, ⟨le_rfl, zero_lt_one, by norm_num, Or.inr le_rfl⟩, (not_le.1 h).le, Or.inl rfl,
        Or.inl rfl, rfl⟩
    · exact ⟨1, l, ⟨zero_le_one, not_le.1 h, hl2, Or.inl le_rfl⟩, le_rfl, Or.inr rfl, Or.inr rfl, rfl⟩

theorem FanCtx.Tl_pw (F : FanCtx α β a b c R s) {l : ℚ} (hl2 : l ≤ 2) :
    (Tl a b c l).Pairwise (NX α β) := by
  unfold Tl
  split_ifs with h
  · exact List.pairwise_singleton _ _
  · refine List.pairwise_pair.2 (gm_bb F.hO ⟨le_rfl, zero_lt_one, by norm_num, Or.inr le_rfl⟩
      ⟨zero_le_one, not_le.1 h, hl2, Or.inl le_rfl⟩ le_rfl)

theorem FanCtx.Tl_fk (F : FanCtx α β a b c R s) {l : ℚ} (hl : GoodPt F l) :
    ∀ f ∈ Tl a b c l, FK α β a b c R s f := by
  have hl' := hl
  obtain ⟨hl0, hl2, -⟩ := hl'
  intro f hf
  obtain ⟨x, y, hb, -, hx, hy, rfl⟩ := Tl_mem hl0 hl2.le f hf
  refine F.fk_bedge hb (Or.elim hx (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))) ?_
  rcases hy with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (by rw [h]; exact hl))


/-! ### Meetings of `Tl` with the later fan edges -/

theorem FanCtx.Tl_bb (F : FanCtx α β a b c R s) {l m : ℚ} (hl0 : 0 < l) (hl2 : l ≤ 2) (hm : BEdge l m)
    {f : Edge} (hf : f ∈ Tl a b c l) : NX α β f (bp a b c l, bp a b c m) := by
  obtain ⟨x, y, hb, hyl, -, -, rfl⟩ := Tl_mem hl0 hl2 f hf
  exact gm_bb F.hO hb hm hyl

theorem FanCtx.Tl_br (F : FanCtx α β a b c R s) {l m : ℚ} (hl0 : 0 < l) (hl2 : l ≤ 2) {f : Edge}
    (hf : f ∈ Tl a b c l) (hlm : l ≤ m) (hm0 : 0 < m) (hm2 : m < 2) :
    NX α β f (bp a b c m, lerp3 a b s) := by
  obtain ⟨x, y, hb, hyl, -, -, rfl⟩ := Tl_mem hl0 hl2 f hf
  exact gm_br F.hO F.hs0 F.hs1 hb hm0 hm2 (le_trans hyl hlm)

theorem FanCtx.Tl_bh (F : FanCtx α β a b c R s) {l : ℚ} (hl0 : 0 < l) (hl2 : l < 2) {f : Edge}
    (hf : f ∈ Tl a b c l) : NX α β f (lerp3 a b s, b) := by
  obtain ⟨x, y, hb, hyl, -, -, rfl⟩ := Tl_mem hl0 hl2.le f hf
  exact gm_bh F.hO F.hs0 F.hs1 hb (lt_of_le_of_lt hyl hl2)

/-! ### The four fan shapes -/

/-- **fan B**: the fan edges of a ray from `bp l` to `b*`, and the edge `(b*, b)`. -/
theorem FanCtx.fan_B (F : FanCtx α β a b c R s) {l : ℚ} (hl : GoodPt F l) :
    (Tl a b c l ++ [(bp a b c l, lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β) ∧
      ∀ h ∈ Tl a b c l ++ [(bp a b c l, lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h := by
  have hc := hl
  obtain ⟨hl0, hl2, -⟩ := hc
  constructor
  · rw [List.pairwise_append]
    refine ⟨F.Tl_pw hl2.le, List.pairwise_pair.2 (gm_rh F.hO F.hs0 F.hs1 hl0 hl2), ?_⟩
    intro f hf g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact F.Tl_br hl0 hl2.le hf le_rfl hl0 hl2
    · rw [List.mem_singleton] at hg
      subst hg
      exact F.Tl_bh hl0 hl2 hf
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · exact F.Tl_fk hl h hh
    · rcases List.mem_cons.1 hh with rfl | hh
      · exact F.fk_ray hl
      · rw [List.mem_singleton] at hh
        subst hh
        exact F.fk_bsb

/-- **fan A**: the fan edges of a boundary edge `(bp l, bp l')`, then a ray from `bp l'`, and `(b*, b)`. -/
theorem FanCtx.fan_A (F : FanCtx α β a b c R s) {l l' : ℚ} (hl : GoodPt F l) (hl' : GoodPt F l')
    (hll : l < l') (hside : l' ≤ 1 ∨ 1 ≤ l) :
    (Tl a b c l ++ [(bp a b c l, bp a b c l'), (bp a b c l', lerp3 a b s), (lerp3 a b s, b)]).Pairwise
        (NX α β) ∧
      ∀ h ∈ Tl a b c l ++ [(bp a b c l, bp a b c l'), (bp a b c l', lerp3 a b s), (lerp3 a b s, b)],
        FK α β a b c R s h := by
  have hc := hl
  have hc' := hl'
  obtain ⟨hl0, hl2, -⟩ := hc
  obtain ⟨hm0, hm2, -⟩ := hc'
  have hb : BEdge l l' := ⟨hl0.le, hll, hm2.le, hside.symm⟩
  constructor
  · rw [List.pairwise_append]
    refine ⟨F.Tl_pw hl2.le, ?_, ?_⟩
    · refine List.pairwise_cons.2 ⟨fun g hg => ?_, List.pairwise_pair.2 (gm_rh F.hO F.hs0 F.hs1 hm0 hm2)⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact gm_br F.hO F.hs0 F.hs1 hb hm0 hm2 le_rfl
      · rw [List.mem_singleton] at hg
        subst hg
        exact gm_bh F.hO F.hs0 F.hs1 hb hm2
    · intro f hf g hg
      obtain ⟨x, y, hb0, hyl, -, -, rfl⟩ := Tl_mem hl0 hl2.le f hf
      rcases List.mem_cons.1 hg with rfl | hg
      · exact gm_bb F.hO hb0 hb hyl
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact gm_br F.hO F.hs0 F.hs1 hb0 hm0 hm2 (le_trans hyl hll.le)
        · rw [List.mem_singleton] at hg
          subst hg
          exact gm_bh F.hO F.hs0 F.hs1 hb0 (lt_of_le_of_lt hyl hl2)
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · exact F.Tl_fk hl h hh
    · rcases List.mem_cons.1 hh with rfl | hh
      · exact F.fk_bedge hb (Or.inr (Or.inr hl)) (Or.inr (Or.inr hl'))
      · rcases List.mem_cons.1 hh with rfl | hh
        · exact F.fk_ray hl'
        · rw [List.mem_singleton] at hh
          subst hh
          exact F.fk_bsb

/-- **fan first, pivot case**: the edges `(a, b*)` and `(b*, b)`. -/
theorem FanCtx.fan_first (F : FanCtx α β a b c R s) :
    [(a, lerp3 a b s), (lerp3 a b s, b)].Pairwise (NX α β) ∧
      ∀ h ∈ [(a, lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h := by
  constructor
  · exact List.pairwise_pair.2 (gm_ah F.hO F.hs0 F.hs1)
  · intro h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · exact F.fk_abs
    · rw [List.mem_singleton] at hh
      subst hh
      exact F.fk_bsb

/-- **fan first, boundary case**: the edges `(a, bp l')`, `(bp l', b*)` and `(b*, b)`, with `l' ≤ 1`. -/
theorem FanCtx.fan_first_bp (F : FanCtx α β a b c R s) {l' : ℚ} (hl' : GoodPt F l') (hle : l' ≤ 1) :
    [(a, bp a b c l'), (bp a b c l', lerp3 a b s), (lerp3 a b s, b)].Pairwise (NX α β) ∧
      ∀ h ∈ [(a, bp a b c l'), (bp a b c l', lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h := by
  have hc := hl'
  obtain ⟨hl0, hl2, -⟩ := hc
  have hb : BEdge 0 l' := ⟨le_rfl, hl0, hl2.le, Or.inr hle⟩
  constructor
  · refine List.pairwise_cons.2 ⟨fun g hg => ?_, List.pairwise_pair.2 (gm_rh F.hO F.hs0 F.hs1 hl0 hl2)⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · have hk := gm_br F.hO F.hs0 F.hs1 hb hl0 hl2 le_rfl
      rw [bp_zero] at hk
      exact hk
    · rw [List.mem_singleton] at hg
      subst hg
      have hk := gm_bh F.hO F.hs0 F.hs1 hb hl2
      rw [bp_zero] at hk
      exact hk
  · intro h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · have hk := F.fk_bedge hb (Or.inl rfl) (Or.inr (Or.inr hl'))
      rw [bp_zero] at hk
      exact hk
    · rcases List.mem_cons.1 hh with rfl | hh
      · exact F.fk_ray hl'
      · rw [List.mem_singleton] at hh
        subst hh
        exact F.fk_bsb

/-- **fan last**: the fan edges of `bp l` to `b`, for `1 ≤ l`. -/
theorem FanCtx.fan_last (F : FanCtx α β a b c R s) {l : ℚ} (hl : GoodPt F l) (h1 : 1 ≤ l) :
    (Tl a b c l ++ [(bp a b c l, b)]).Pairwise (NX α β) ∧
      ∀ h ∈ Tl a b c l ++ [(bp a b c l, b)], FK α β a b c R s h := by
  have hc := hl
  obtain ⟨hl0, hl2, -⟩ := hc
  have hb : BEdge l 2 := ⟨hl0.le, hl2, le_rfl, Or.inl h1⟩
  constructor
  · rw [List.pairwise_append]
    refine ⟨F.Tl_pw hl2.le, List.pairwise_singleton _ _, ?_⟩
    intro f hf g hg
    rw [List.mem_singleton] at hg
    subst hg
    have hk := F.Tl_bb hl0 hl2.le hb hf
    rw [bp_two] at hk
    exact hk
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · exact F.Tl_fk hl h hh
    · rw [List.mem_singleton] at hh
      subst hh
      have hk := F.fk_bedge hb (Or.inr (Or.inr hl)) (Or.inr (Or.inl rfl))
      rw [bp_two] at hk
      exact hk

/-! ### The boundary chart of the open triangle -/

theorem FanCtx.cp_piv_b (F : FanCtx α β a b c R s) (r : ℚ) :
    (cp α β a b c (lerp3 a b s, b) r).2 = 0 := by
  rw [cp_eq]
  simp only [cp_zero, cp_one, ch_bs F.hO, ch_b F.hO]
  simp

/-- the charts of `(b*, b)` and of the boundary edges of `Tl` never enter the open triangle -/
theorem FanCtx.tl_open (F : FanCtx α β a b c R s) {l : ℚ} (hl : 0 < l) (hl2 : l < 2) :
    ∀ f ∈ (lerp3 a b s, b) :: Tl a b c l, ∀ r : ℚ, 0 < r → r < 1 → ¬ OpenT (cp α β a b c f r) := by
  intro f hf r hr0 hr1 hO'
  rcases List.mem_cons.1 hf with rfl | hf
  · have h0 := F.cp_piv_b r
    obtain ⟨-, h2, -⟩ := hO'
    rw [h0] at h2
    exact lt_irrefl _ h2
  · obtain ⟨x, y, hb, -, -, -, rfl⟩ := Tl_mem hl hl2.le f hf
    rw [cp_bedge F.hO hb r hr0.le hr1.le] at hO'
    exact bpc_not_open _ hO'

end Lean42
