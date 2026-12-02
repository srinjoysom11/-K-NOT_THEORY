/-
  Lean42.FanPath -- the fan edges along the boundary of the Delta-triangle, and their mutual meetings.

  The boundary path `a → c → b` is parametrised by `λ ∈ [0, 2]`: `bp λ = lerp3 a c λ` for `λ ≤ 1` and
  `bp λ = lerp3 c b (λ - 1)` for `λ ≥ 1`.  Its chart is `bpc λ = (0, λ)`, resp. `(λ - 1, 2 - λ)`, an injective map.

  Every polygon of the fan consists of `E` and a path of fan edges:
  * boundary edges `(bp x, bp y)` with `x < y` on one side (`x ≥ 1` or `y ≤ 1`: the edge does not cut the corner);
  * possibly a ray `(bp l, b*)` and the edge `(b*, b)` on `ab`.
  Two boundary edges with `y ≤ x'` meet only when `y = x'`, at that common vertex; a ray meets the boundary only at
  its end `bp l`; `(b*, b)` meets the boundary path only at `b`, and the ray only at `b*`.
-/
import Lean42.FanRay

set_option autoImplicit false

namespace Lean42

section path
variable {α β : ℚ} {a b c : Pt}

/-- the point of the boundary path `a → c → b` at parameter `λ ∈ [0, 2]` -/
def bp (a b c : Pt) (l : ℚ) : Pt := if l ≤ 1 then lerp3 a c l else lerp3 c b (l - 1)

/-- its chart -/
def bpc (l : ℚ) : ℚ × ℚ := if l ≤ 1 then (0, l) else (l - 1, 2 - l)

theorem bp_ac {l : ℚ} (h : l ≤ 1) : bp a b c l = lerp3 a c l := by simp [bp, h]

theorem bp_cb {l : ℚ} (h : 1 ≤ l) : bp a b c l = lerp3 c b (l - 1) := by
  rcases eq_or_lt_of_le h with h' | h'
  · subst h'; simp [bp, lerp3]
  · simp [bp, not_le.2 h']

theorem bp_zero : bp a b c 0 = a := by simp [bp, lerp3]
theorem bp_two : bp a b c 2 = b := by rw [bp_cb (by norm_num)]; norm_num; simp [lerp3]

theorem bpc_ac {l : ℚ} (h : l ≤ 1) : bpc l = (0, l) := by simp [bpc, h]
theorem bpc_cb {l : ℚ} (h : 1 ≤ l) : bpc l = (l - 1, 2 - l) := by
  rcases eq_or_lt_of_le h with h' | h'
  · subst h'; simp [bpc]; norm_num
  · simp [bpc, not_le.2 h']

theorem ch_bp (hO : Odet α β a b c ≠ 0) (l : ℚ) : ch α β a b c (bp a b c l) = bpc l := by
  by_cases h : l ≤ 1
  · rw [bp_ac h, ch_ac hO, bpc_ac h]
  · rw [bp_cb (le_of_lt (not_le.1 h)), ch_cb hO, bpc_cb (le_of_lt (not_le.1 h))]; ext <;> simp <;> ring

theorem bpc_inj {l m : ℚ} (hl0 : 0 ≤ l) (hl2 : l ≤ 2) (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (h : bpc l = bpc m) :
    l = m := by
  by_cases h1 : l ≤ 1 <;> by_cases h2 : m ≤ 1
  · rw [bpc_ac h1, bpc_ac h2] at h; simpa using h
  · rw [bpc_ac h1, bpc_cb (le_of_lt (not_le.1 h2))] at h
    simp only [Prod.mk.injEq] at h; linarith
  · rw [bpc_cb (le_of_lt (not_le.1 h1)), bpc_ac h2] at h
    simp only [Prod.mk.injEq] at h; linarith
  · rw [bpc_cb (le_of_lt (not_le.1 h1)), bpc_cb (le_of_lt (not_le.1 h2))] at h
    simp only [Prod.mk.injEq] at h; linarith

/-- the boundary path points are never in the open triangle -/
theorem bpc_not_open (l : ℚ) : ¬ OpenT (bpc l) := by
  intro ⟨h1, h2, h3⟩
  by_cases h : l ≤ 1
  · rw [bpc_ac h] at h1; exact lt_irrefl _ h1
  · rw [bpc_cb (le_of_lt (not_le.1 h))] at h3; simp at h3; linarith

/-- a boundary point strictly between `a` and `b` is on `ac` or `cb`, away from `ab` -/
theorem bpc_onBd {l : ℚ} (h0 : 0 < l) (h2 : l < 2) : OnBd (bpc l) := by
  by_cases h : l ≤ 1
  · rw [bpc_ac h]; exact ⟨h0, ⟨le_rfl, h0.le, by simp; linarith⟩, Or.inl rfl⟩
  · have h' := le_of_lt (not_le.1 h)
    rw [bpc_cb h']
    exact ⟨by simp only; linarith, ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩,
      Or.inr (by simp only; ring)⟩

/-- the boundary point with second chart coordinate `0` is `a` or `b` -/
theorem bpc_snd_zero {l : ℚ} (h0 : 0 ≤ l) (h2 : l ≤ 2) (h : (bpc l).2 = 0) : l = 0 ∨ l = 2 := by
  by_cases h1 : l ≤ 1
  · rw [bpc_ac h1] at h; exact Or.inl h
  · rw [bpc_cb (le_of_lt (not_le.1 h1))] at h; simp at h; right; linarith

/-- an edge of the boundary path: `x < y` on one side -/
def BEdge (x y : ℚ) : Prop := 0 ≤ x ∧ x < y ∧ y ≤ 2 ∧ (1 ≤ x ∨ y ≤ 1)

/-- the chart of a boundary edge is the boundary path itself -/
theorem cp_bedge (hO : Odet α β a b c ≠ 0) {x y : ℚ} (h : BEdge x y) (ρ : ℚ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    cp α β a b c (bp a b c x, bp a b c y) ρ = bpc (x + ρ * (y - x)) := by
  obtain ⟨hx0, hxy, hy2, hs⟩ := h
  rw [cp_eq, cp_zero, cp_one]
  simp only
  rw [ch_bp hO, ch_bp hO]
  rcases hs with hs | hs
  · rw [bpc_cb hs, bpc_cb (by linarith), bpc_cb (by nlinarith)]; ext <;> simp <;> ring
  · rw [bpc_ac (by linarith), bpc_ac hs, bpc_ac (by nlinarith)]; ext <;> simp <;> ring

/-- (i) two boundary edges, the first before the second -/
theorem gm_bb (hO : Odet α β a b c ≠ 0) {x y x' y' : ℚ} (h : BEdge x y) (h' : BEdge x' y') (hle : y ≤ x') :
    NX α β (bp a b c x, bp a b c y) (bp a b c x', bp a b c y') := by
  intro ρ ρ' h0 h1 h0' h1' hm
  rw [dpt_iff_cp hO, cp_bedge hO h ρ h0 h1, cp_bedge hO h' ρ' h0' h1'] at hm
  obtain ⟨hx0, hxy, hy2, -⟩ := h
  obtain ⟨hx0', hxy', hy2', -⟩ := h'
  have he := bpc_inj (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hm
  have hρ : ρ = 1 := by nlinarith
  have hρ' : ρ' = 0 := by nlinarith
  have hyx : y = x' := by subst hρ hρ'; linarith
  left
  exact ⟨by simp [hyx], hρ, hρ'⟩

/-- the chart of the ray from `bp l` to `b*` -/
theorem cp_ray (hO : Odet α β a b c ≠ 0) (s l ρ : ℚ) :
    cp α β a b c (bp a b c l, lerp3 a b s) ρ =
      ((bpc l).1 + ρ * (s - (bpc l).1), (bpc l).2 + ρ * (0 - (bpc l).2)) := by
  rw [cp_eq, cp_zero, cp_one]; simp only; rw [ch_bp hO, ch_ab hO]

/-- (ii) a boundary edge before the end of a ray meets the ray only at that end -/
theorem gm_br (hO : Odet α β a b c ≠ 0) {s : ℚ} (hs0 : 0 < s) (hs1 : s < 1) {x y l : ℚ} (h : BEdge x y)
    (hl0 : 0 < l) (hl2 : l < 2) (hyl : y ≤ l) :
    NX α β (bp a b c x, bp a b c y) (bp a b c l, lerp3 a b s) := by
  intro ρ ρ' h0 h1 h0' h1' hm
  rw [dpt_iff_cp hO, cp_bedge hO h ρ h0 h1, cp_ray hO] at hm
  obtain ⟨hx0, hxy, hy2, -⟩ := h
  have hμ0 : 0 ≤ x + ρ * (y - x) := by nlinarith
  have hμ2 : x + ρ * (y - x) ≤ 2 := by nlinarith
  obtain ⟨z1, z2, hZ⟩ : ∃ z1 z2 : ℚ, bpc l = (z1, z2) := ⟨_, _, rfl⟩
  have hzb : OnBd (z1, z2) := hZ ▸ bpc_onBd hl0 hl2
  rw [hZ] at hm
  simp only at hm
  rcases eq_or_lt_of_le h1' with hr | hr
  · exfalso; subst hr
    have h2 := congrArg Prod.snd hm; simp at h2
    rcases bpc_snd_zero hμ0 hμ2 h2 with h3 | h3
    · rw [h3, bpc_ac zero_le_one] at hm; have := congrArg Prod.fst hm; simp at this; linarith
    · rw [h3, bpc_cb one_le_two] at hm; have := congrArg Prod.fst hm; simp at this; norm_num at this; linarith
  rcases eq_or_lt_of_le h0' with hr' | hr'
  · subst hr'
    simp only [zero_mul, add_zero] at hm
    rw [← hZ] at hm
    have he := bpc_inj hμ0 hμ2 hl0.le hl2.le hm
    have hρ : ρ = 1 := by nlinarith
    have hyl' : y = l := by subst hρ; linarith
    left
    exact ⟨by simp [hyl'], hρ, rfl⟩
  · exfalso
    have := (ray_pt hs0 hs1 z1 z2 hzb ρ' hr' hr).1
    rw [← hm] at this
    exact bpc_not_open _ this

/-- (iii) the edge `(b*, b)` misses every boundary edge ending before `b` -/
theorem gm_bh (hO : Odet α β a b c ≠ 0) {s : ℚ} (hs0 : 0 < s) (hs1 : s < 1) {x y : ℚ} (h : BEdge x y)
    (hy : y < 2) : NX α β (bp a b c x, bp a b c y) (lerp3 a b s, b) := by
  intro ρ ρ' h0 h1 h0' h1' hm
  exfalso
  rw [dpt_iff_cp hO, cp_bedge hO h ρ h0 h1, cp_eq, cp_zero, cp_one] at hm
  simp only at hm
  rw [ch_ab hO, ch_b hO] at hm
  obtain ⟨hx0, hxy, hy2, -⟩ := h
  have hμ0 : 0 ≤ x + ρ * (y - x) := by nlinarith
  have hμ2 : x + ρ * (y - x) < 2 := by nlinarith
  have h2 := congrArg Prod.snd hm; simp at h2
  rcases bpc_snd_zero hμ0 hμ2.le h2 with h3 | h3
  · rw [h3, bpc_ac zero_le_one] at hm; have := congrArg Prod.fst hm; simp at this; nlinarith
  · linarith

/-- (iv) the ray meets `(b*, b)` only at `b*` -/
theorem gm_rh (hO : Odet α β a b c ≠ 0) {s : ℚ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℚ} (hl0 : 0 < l) (hl2 : l < 2) :
    NX α β (bp a b c l, lerp3 a b s) (lerp3 a b s, b) := by
  intro ρ ρ' h0 h1 h0' h1' hm
  rw [dpt_iff_cp hO, cp_ray hO, cp_eq, cp_zero, cp_one] at hm
  simp only at hm
  rw [ch_ab hO, ch_b hO] at hm
  have hzb := bpc_onBd hl0 hl2
  have h2 := congrArg Prod.snd hm; simp at h2
  have hρ : ρ = 1 := by
    have hp := hzb.1
    have : (1 - ρ) * (bpc l).2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  subst hρ
  have h1e := congrArg Prod.fst hm; simp at h1e
  have hρ' : ρ' = 0 := by
    rcases h1e with h | h
    · exact h
    · linarith
  left
  exact ⟨rfl, rfl, hρ'⟩

/-- (v) the two halves of `ab` meet only at `b*` -/
theorem gm_ah (hO : Odet α β a b c ≠ 0) {s : ℚ} (hs0 : 0 < s) (hs1 : s < 1) :
    NX α β (a, lerp3 a b s) (lerp3 a b s, b) := by
  intro ρ ρ' h0 h1 h0' h1' hm
  rw [dpt_iff_cp hO, cp_eq, cp_zero, cp_one, cp_eq, cp_zero, cp_one] at hm
  simp only at hm
  rw [ch_a, ch_ab hO, ch_b hO] at hm
  have h1e := congrArg Prod.fst hm; simp at h1e
  have hρ : ρ = 1 := by nlinarith
  have hρ' : ρ' = 0 := by subst hρ; nlinarith
  left
  exact ⟨rfl, hρ, hρ'⟩

end path

end Lean42
