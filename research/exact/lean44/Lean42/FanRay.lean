/-
  Lean42.FanRay -- the context of the fan and the meetings of the polygon with a fan ray.

  Setting.  `P = a b R` and `P' = a c b R` are the polygons before and after the Delta-move; `E` is their common
  chain `b R a`.  In the chart of `T = abc`, the pivot `b* = lerp3 a b s` is drawn at `(s, 0)`.

  Critical points (`Crit`) are the chart points that a fan ray must avoid: the corner `c`, the meetings of two
  different edges of `E` inside the open triangle (these include the vertices of `E` there), and the points of `E`
  on the sides `ac`, `cb` (away from `ab`).  The context `FanCtx` asks that `s` separates their slopes: two different
  critical points never lie on one line through `(s, 0)`.

  Main result `gm_ray`: an edge of `E` meets the ray from a boundary point `z` to `b*` only in a transversal
  crossing interior to both, provided the slope of `z` is not critical (or `z = c`).
-/
import Lean42.FanGen

set_option autoImplicit false

namespace Lean42

/-! ### Chains -/

theorem chain_ne {L : List Pt} (hnd : L.Nodup) {e : Edge} (he : e ∈ chain L) : e.1 ≠ e.2 := by
  induction L with
  | nil => simp [chain] at he
  | cons x l ih =>
    cases l with
    | nil => simp [chain] at he
    | cons y l' =>
      rw [chain_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · simp only
        intro h; subst h; simp at hnd
      · exact ih (List.nodup_cons.1 hnd).2 he

theorem chain_next {L : List Pt} {e : Edge} (he : e ∈ chain L) (hne : L ≠ []) (hl : e.2 ≠ L.getLast hne) :
    ∃ f ∈ chain L, f.1 = e.2 := by
  have h2 : e.2 ∈ L := (chain_mem L he).2
  have hd : e.2 ∈ L.dropLast := by
    have := List.dropLast_append_getLast hne
    rw [← this, List.mem_append] at h2
    rcases h2 with h | h
    · exact h
    · simp at h; exact absurd h hl
  rw [← chain_fst, List.mem_map] at hd
  exact hd

theorem chain_prev {x : Pt} {l : List Pt} {e : Edge} (he : e ∈ chain (x :: l)) (hx : e.1 ≠ x) :
    ∃ f ∈ chain (x :: l), f.2 = e.1 := by
  have h1 : e.1 ∈ (x :: l).dropLast := by
    rw [← chain_fst]; exact List.mem_map_of_mem he
  have h1' : e.1 ∈ x :: l := List.dropLast_subset _ h1
  have ht : e.1 ∈ (x :: l).tail := by
    rcases List.mem_cons.1 h1' with h | h
    · exact absurd h hx
    · exact h
  rw [← chain_snd, List.mem_map] at ht
  exact ht

/-! ### The context -/

section ctx
variable (α β : ℚ) (a b c : Pt) (R : List Pt)

/-- the common chain `b R a` of `P` and `P'` -/
def Ech (a b : Pt) (R : List Pt) : List Edge := chain (b :: (R ++ [a]))

/-- a chart point on the sides `ac` or `cb`, away from `ab` -/
def OnBd (Y : ℚ × ℚ) : Prop := 0 < Y.2 ∧ ClosedT Y ∧ (Y.1 = 0 ∨ Y.1 + Y.2 = 1)

/-- the critical chart points -/
def Crit (Y : ℚ × ℚ) : Prop :=
  Y = (0, 1) ∨
  (OpenT Y ∧ ∃ e ∈ Ech a b R, ∃ f ∈ Ech a b R, e ≠ f ∧ ∃ r t : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      cp α β a b c e r = Y ∧ cp α β a b c f t = Y) ∨
  (OnBd Y ∧ ∃ e ∈ Ech a b R, ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ cp α β a b c e r = Y)

theorem crit_pos {Y : ℚ × ℚ} (h : Crit α β a b c R Y) : 0 < Y.2 := by
  rcases h with rfl | ⟨⟨-, h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩
  · norm_num
  · exact h
  · exact h

/-- the data of the fan for the Delta-move `a b R → a c b R` with pivot parameter `s` -/
structure FanCtx (s : ℚ) : Prop where
  hO : Odet α β a b c ≠ 0
  hs0 : 0 < s
  hs1 : s < 1
  hnd : (a :: c :: b :: R).Nodup
  hR : R ≠ []
  hG : Gen α β (edges (a :: b :: R))
  hG' : Gen α β (edges (a :: c :: b :: R))
  /-- `E` does not meet the drawn segment from `b*` to `b`, except at `b` -/
  hab : ∀ e ∈ Ech a b R, ∀ r t : ℚ, 0 ≤ r → r ≤ 1 → cp α β a b c e r = (t, 0) → t < s ∨ 1 ≤ t
  /-- `s` separates the slopes of the critical points -/
  hcrit : ∀ Y Y', Crit α β a b c R Y → Crit α β a b c R Y' → (s - Y.1) * Y'.2 = (s - Y'.1) * Y.2 → Y = Y'

/-- a slope carrying no critical point -/
def NonCrit (s θ : ℚ) : Prop := ∀ Y, Crit α β a b c R Y → tau s Y ≠ θ

end ctx

section facts
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

theorem edges_P (a b : Pt) (R : List Pt) : edges (a :: b :: R) = (a, b) :: Ech a b R := by
  rw [edges_cons_cons]; rfl

theorem edges_P' (a b c : Pt) (R : List Pt) : edges (a :: c :: b :: R) = (a, c) :: (c, b) :: Ech a b R := by
  rw [edges_cons_cons]; simp [Ech, chain]

theorem FanCtx.ndE (F : FanCtx α β a b c R s) : (b :: (R ++ [a])).Nodup := by
  have hs : (a :: b :: R).Sublist (a :: c :: b :: R) := List.Sublist.cons₂ a (List.sublist_cons_self c (b :: R))
  have h1 : (a :: b :: R).Nodup := F.hnd.sublist hs
  have hp : ((b :: R) ++ [a]).Perm (a :: b :: R) := List.perm_append_singleton a (b :: R)
  exact hp.nodup_iff.2 h1

theorem FanCtx.c_notin (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R) : e.1 ≠ c ∧ e.2 ≠ c := by
  have h := F.hnd
  have h1 : c ∉ b :: R := (List.nodup_cons.1 (List.nodup_cons.1 h).2).1
  have h2 : a ≠ c := fun h' => (List.nodup_cons.1 h).1 (by simp [h'])
  have hc : c ∉ b :: (R ++ [a]) := by
    intro hm
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    rcases hm with h3 | h3 | h3
    · exact h1 (by simp [h3])
    · exact h1 (by simp [h3])
    · exact h2 h3.symm
  have hm := chain_mem _ he
  exact ⟨fun h' => hc (h' ▸ hm.1), fun h' => hc (h' ▸ hm.2)⟩

/-- an edge of `E` never passes through the drawing of `c` -/
theorem FanCtx.noE_c (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R) (r : ℚ) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : cp α β a b c e r ≠ (0, 1) := by
  intro h
  have heL : e ∈ edges (a :: c :: b :: R) := by rw [edges_P']; simp [he]
  have hσL : (a, c) ∈ edges (a :: c :: b :: R) := by rw [edges_P']; simp
  have hne : e ≠ (a, c) := by intro h'; rw [h'] at he; exact (F.c_notin he).2 rfl
  have hm : dpt α β e r = dpt α β (a, c) 1 := by
    rw [dpt_iff_cp F.hO, h, cp_one, ch_c F.hO]
  rcases gm_of_gen F.hG' heL hσL hne r 1 hr0 hr1 zero_le_one le_rfl hm with ⟨-, -, -, -, h1, -⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩
  · exact lt_irrefl _ h1
  · exact one_ne_zero h1
  · exact (F.c_notin he).1 h1.symm

theorem ch_bs (hO : Odet α β a b c ≠ 0) : ch α β a b c (lerp3 a b s) = (s, 0) := ch_ab hO s

/-- a vertex of `E` drawn in the open triangle is critical -/
theorem FanCtx.crit_vtx1 (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R)
    (hY : OpenT (cp α β a b c e 1)) : Crit α β a b c R (cp α β a b c e 1) := by
  have hl : e.2 ≠ (b :: (R ++ [a])).getLast (by simp) := by
    have hg : (b :: (R ++ [a])).getLast (by simp) = a := by simp
    rw [hg]
    intro h; rw [cp_one, h, ch_a] at hY; exact lt_irrefl _ hY.1
  obtain ⟨f, hf, hf1⟩ := chain_next he (by simp) hl
  have hef : e ≠ f := by
    intro h; subst h; exact chain_ne F.ndE he hf1
  refine Or.inr (Or.inl ⟨hY, e, he, f, hf, hef, 1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, rfl, ?_⟩)
  rw [cp_zero, cp_one, hf1]

theorem FanCtx.crit_vtx0 (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R)
    (hY : OpenT (cp α β a b c e 0)) : Crit α β a b c R (cp α β a b c e 0) := by
  have hx : e.1 ≠ b := by
    intro h; rw [cp_zero, h, ch_b F.hO] at hY; obtain ⟨-, -, h3⟩ := hY; norm_num at h3
  obtain ⟨f, hf, hf2⟩ := chain_prev he hx
  have hef : e ≠ f := by
    intro h; subst h; exact chain_ne F.ndE he hf2.symm
  refine Or.inr (Or.inl ⟨hY, e, he, f, hf, hef, 0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, rfl, ?_⟩)
  rw [cp_zero, cp_one, hf2]

/-- slope `s` carries only the critical point `c` -/
theorem FanCtx.crit_s (F : FanCtx α β a b c R s) {Y : ℚ × ℚ} (hY : Crit α β a b c R Y) (hτ : tau s Y = s) :
    Y = (0, 1) := by
  have hc : Crit α β a b c R (0, 1) := Or.inl rfl
  apply F.hcrit Y (0, 1) hY hc
  have hp := crit_pos α β a b c R hY
  unfold tau at hτ
  rw [div_eq_iff hp.ne'] at hτ
  simp only; linarith

/-- the condition on the slope of a ray from `z` -/
def RayOK (α β : ℚ) (a b c : Pt) (R : List Pt) (s : ℚ) (z : Pt) : Prop :=
  NonCrit α β a b c R s (tau s (ch α β a b c z)) ∨ z = c

/-- no critical point inside `T` on the ray -/
theorem FanCtx.no_crit_on (F : FanCtx α β a b c R s) {z : Pt} (hz : RayOK α β a b c R s z) {Y : ℚ × ℚ}
    (hY : Crit α β a b c R Y) (hO : OpenT Y) (hτ : tau s Y = tau s (ch α β a b c z)) : False := by
  rcases hz with h | h
  · exact h Y hY hτ
  · rw [h, ch_c F.hO] at hτ
    have : tau s ((0 : ℚ), (1 : ℚ)) = s := by simp [tau]
    rw [this] at hτ
    have := F.crit_s hY hτ
    rw [this] at hO; obtain ⟨-, -, h3⟩ := hO; norm_num at h3

/-- no point of `E` at the end `z` of a ray -/
theorem FanCtx.noE_z (F : FanCtx α β a b c R s) {z : Pt} (hz : RayOK α β a b c R s z)
    (hzb : OnBd (ch α β a b c z)) {e : Edge} (he : e ∈ Ech a b R) (r : ℚ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    cp α β a b c e r ≠ ch α β a b c z := by
  intro h
  rcases hz with hn | hc
  · exact hn _ (Or.inr (Or.inr ⟨hzb, e, he, r, hr0, hr1, h⟩)) rfl
  · rw [hc, ch_c F.hO] at h; exact F.noE_c he r hr0 hr1 h

end facts

/-! ### Meetings with a ray -/

section ray
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

/-- the interior points of a ray from a boundary point to `(s, 0)` lie in the open triangle, on one slope -/
theorem ray_pt {s : ℚ} (hs0 : 0 < s) (hs1 : s < 1) (z1 z2 : ℚ) (hZ : OnBd (z1, z2)) (ρ : ℚ) (h0 : 0 < ρ)
    (h1 : ρ < 1) : OpenT (z1 + ρ * (s - z1), z2 + ρ * (0 - z2)) ∧
      tau s (z1 + ρ * (s - z1), z2 + ρ * (0 - z2)) = tau s (z1, z2) := by
  obtain ⟨hp, ⟨c1, c2, c3⟩, -⟩ := hZ
  simp only at hp c1 c2 c3
  refine ⟨⟨by simp only; nlinarith, by simp only; nlinarith, by simp only; nlinarith⟩, ?_⟩
  simp only [tau]
  have : (1 - ρ) * z2 ≠ 0 := mul_ne_zero (by linarith) hp.ne'
  rw [div_eq_div_iff (by intro h; apply this; linarith) hp.ne']
  ring

theorem FanCtx.gm_ray (F : FanCtx α β a b c R s) {z : Pt} (hz : RayOK α β a b c R s z)
    (hzb : OnBd (ch α β a b c z)) {e : Edge} (he : e ∈ Ech a b R) : GM α β e (z, lerp3 a b s) := by
  intro r ρ hr0 hr1 hρ0 hρ1 hm
  rw [dpt_iff_cp F.hO] at hm
  set f : Edge := (z, lerp3 a b s) with hfdef
  obtain ⟨z1, z2, hZd⟩ : ∃ z1 z2 : ℚ, ch α β a b c z = (z1, z2) := ⟨_, _, rfl⟩
  rw [hZd] at hzb
  obtain ⟨p1, p2, hP0⟩ : ∃ p1 p2 : ℚ, cp α β a b c e 0 = (p1, p2) := ⟨_, _, rfl⟩
  obtain ⟨q1, q2, hP1⟩ : ∃ q1 q2 : ℚ, cp α β a b c e 1 = (q1, q2) := ⟨_, _, rfl⟩
  have hf : ∀ μ, cp α β a b c f μ = (z1 + μ * (s - z1), z2 + μ * (0 - z2)) := by
    intro μ; rw [cp_eq, cp_zero, cp_one]; simp only [hfdef]; rw [hZd, ch_bs F.hO]
  have he' : ∀ μ, cp α β a b c e μ = (p1 + μ * (q1 - p1), p2 + μ * (q2 - p2)) := by
    intro μ; rw [cp_eq, hP0, hP1]
  have hzE : ∀ μ, 0 ≤ μ → μ ≤ 1 → cp α β a b c e μ ≠ (z1, z2) := by
    intro μ h0 h1; rw [← hZd]; exact F.noE_z hz (by rw [hZd]; exact hzb) he μ h0 h1
  have hbE : ∀ μ, 0 ≤ μ → μ ≤ 1 → cp α β a b c e μ ≠ (s, 0) := by
    intro μ h0 h1 h
    rcases F.hab e he μ s h0 h1 h with h' | h'
    · exact lt_irrefl _ h'
    · linarith [F.hs1]
  have hτZ : tau s (ch α β a b c z) = tau s (z1, z2) := by rw [hZd]
  -- an interior point of the ray is never a point of `E` that is critical
  have hnc : ∀ μ, 0 < μ → μ < 1 → ∀ Y, Y = (z1 + μ * (s - z1), z2 + μ * (0 - z2)) →
      Crit α β a b c R Y → False := by
    intro μ h0 h1 Y hY hc
    obtain ⟨ho, ht⟩ := ray_pt F.hs0 F.hs1 z1 z2 hzb μ h0 h1
    rw [← hY] at ho ht
    exact F.no_crit_on hz hc ho (by rw [ht, hτZ])
  rcases eq_or_lt_of_le hρ1 with hρ | hρ
  · exfalso; subst hρ; rw [hf] at hm; exact hbE r hr0 hr1 (by rw [hm]; ext <;> simp)
  rcases eq_or_lt_of_le hρ0 with hρ' | hρ'
  · exfalso; subst hρ'; rw [hf] at hm; exact hzE r hr0 hr1 (by rw [hm]; ext <;> simp)
  obtain ⟨hYo, -⟩ := ray_pt F.hs0 F.hs1 z1 z2 hzb ρ hρ' hρ
  rcases eq_or_lt_of_le hr0 with hr | hr
  · exfalso; subst hr
    have h0 : cp α β a b c e 0 = (z1 + ρ * (s - z1), z2 + ρ * (0 - z2)) := by rw [hm, hf]
    exact hnc ρ hρ' hρ _ h0 (F.crit_vtx0 he (by rw [h0]; exact hYo))
  rcases eq_or_lt_of_le hr1 with hr' | hr'
  · exfalso; subst hr'
    have h0 : cp α β a b c e 1 = (z1 + ρ * (s - z1), z2 + ρ * (0 - z2)) := by rw [hm, hf]
    exact hnc ρ hρ' hρ _ h0 (F.crit_vtx1 he (by rw [h0]; exact hYo))
  left
  have hn1 : e.2 ≠ f.1 := by
    intro h; apply hzE 1 zero_le_one le_rfl; rw [cp_one, h, ← hZd]
  have hn2 : f.2 ≠ e.1 := by
    intro h; apply hbE 0 le_rfl zero_le_one; rw [cp_zero, ← h]; exact ch_bs F.hO
  have hn3 : e ≠ f := by
    intro h; apply hbE 1 zero_le_one le_rfl; rw [cp_one, h]; exact ch_bs F.hO
  refine ⟨by simp [nonAdj, hn1, hn2, hn3], hr, hr', hρ', hρ, ?_⟩
  rw [den_ne_iff F.hO]
  intro hdet
  have hcf : cdir α β a b c f = (s - z1, 0 - z2) := by
    simp only [cdir, hfdef]; rw [hZd, ch_bs F.hO]
  have hce : cdir α β a b c e = (q1 - p1, q2 - p2) := by
    simp only [cdir]; rw [← cp_zero, ← cp_one, hP0, hP1]
  rw [hcf, hce] at hdet
  simp only [det2] at hdet
  rw [he', hf] at hm
  simp only [Prod.mk.injEq] at hm
  obtain ⟨m1, m2⟩ := hm
  have hz2 : 0 < z2 := hzb.1
  set κ := -(q2 - p2) / z2 with hκ
  have k2 : q2 - p2 = -κ * z2 := by rw [hκ]; field_simp
  have k1 : q1 - p1 = κ * (s - z1) := by
    rw [hκ]; field_simp; linarith
  -- the end points of `e` on the line of the ray
  have e0 : ∀ μ, (p1 + μ * (q1 - p1), p2 + μ * (q2 - p2)) =
      (z1 + (ρ - r * κ + μ * κ) * (s - z1), z2 + (ρ - r * κ + μ * κ) * (0 - z2)) := by
    intro μ; ext
    · simp only; linear_combination m1 + (μ - r) * k1
    · simp only; linear_combination m2 + (μ - r) * k2
  have h0out : ¬ (0 < ρ - r * κ + 0 * κ ∧ ρ - r * κ + 0 * κ < 1) := by
    rintro ⟨h0, h1⟩
    have hq : cp α β a b c e 0 = _ := (he' 0).trans (e0 0)
    exact hnc _ h0 h1 _ hq (F.crit_vtx0 he (by rw [hq]; exact (ray_pt F.hs0 F.hs1 z1 z2 hzb _ h0 h1).1))
  have h1out : ¬ (0 < ρ - r * κ + 1 * κ ∧ ρ - r * κ + 1 * κ < 1) := by
    rintro ⟨h0, h1⟩
    have hq : cp α β a b c e 1 = _ := (he' 1).trans (e0 1)
    exact hnc _ h0 h1 _ hq (F.crit_vtx1 he (by rw [hq]; exact (ray_pt F.hs0 F.hs1 z1 z2 hzb _ h0 h1).1))
  have hκ0 : κ ≠ 0 := by
    intro h; rw [h] at h0out; simp at h0out; exact absurd hρ (not_lt.2 (h0out hρ'))
  -- the parameter of `e` at the end `z` of the ray
  have key : ∀ r', 0 ≤ r' → r' ≤ 1 → ρ - r * κ + r' * κ = 0 → False := by
    intro r' h0 h1 hz0
    apply hzE r' h0 h1
    rw [he', e0 r', hz0]; ext <;> simp
  rcases lt_or_gt_of_ne hκ0 with hneg | hpos
  · -- κ < 0: the end `μ = 1` is at or below `0`
    have hμ1 : ρ - r * κ + 1 * κ ≤ 0 := by
      by_contra h; push_neg at h; exact h1out ⟨h, by nlinarith⟩
    apply key (r - ρ / κ)
    · have : ρ / κ < 0 := div_neg_of_pos_of_neg hρ' hneg
      linarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff_of_neg hneg]; nlinarith
    · field_simp; ring
  · have hμ0 : ρ - r * κ + 0 * κ ≤ 0 := by
      by_contra h; push_neg at h; exact h0out ⟨h, by nlinarith⟩
    apply key (r - ρ / κ)
    · rw [sub_nonneg, div_le_iff₀ hpos]; nlinarith
    · have : 0 < ρ / κ := div_pos hρ' hpos
      linarith
    · field_simp; ring

end ray

end Lean42
