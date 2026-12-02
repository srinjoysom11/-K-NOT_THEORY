/-
  Lean42.FanTrans -- the fan triangles in boundary-path coordinates, and the transitions between fan states.

  The fan state at a boundary point `bp l` is the closed polygon
    `St l = (bp l, b*) :: (b*, b) :: (E ++ Tl l)`,
  where `Tl l` runs along the boundary of `T` from `a` to `bp l`.  The ray from `b*` to `bp l` has slope
  `tau s (bpc l)`; it decreases as `l` increases.  Here we build the step structures `GStep`, `GFirst`, `GLast`
  from boundary parameters, and chain one step with the rotations and the merge that bring the new state back to
  the shape `St l'`.
-/
import Lean42.FanMergeFan
import Lean42.FanFirst
import Lean42.FanLast

set_option autoImplicit false

namespace Lean42

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

/-- the slope of the ray from `b*` to `bp l` -/
theorem tau_bpc_ac {l : ℚ} (h : l ≤ 1) : tau s (bpc l) = s / l := by
  rw [bpc_ac h]; simp [tau]

theorem tau_bpc_cb {l : ℚ} (h : 1 ≤ l) : tau s (bpc l) = (s - (l - 1)) / (2 - l) := by
  rw [bpc_cb h]; simp [tau]

/-- the interior fan triangle `(bp l, b*, bp l')`, both points on `ac` or both on `cb` -/
theorem FanCtx.gstep (F : FanCtx α β a b c R s) {l l' : ℚ} (hl0 : 0 < l) (hll : l < l') (hl2 : l' < 2)
    (hside : l' ≤ 1 ∨ 1 ≤ l) (hz : RayOK α β a b c R s (bp a b c l)) (hz' : RayOK α β a b c R s (bp a b c l')) :
    GStep F (bp a b c l) (bp a b c l') (decide (l' ≤ 1)) (tau s (bpc l)) (tau s (bpc l')) := by
  have hs0 := F.hs0
  have hs1 := F.hs1
  have hT : ∀ m, 0 ≤ m → m ≤ 2 → bp a b c m ∈ tri a b c := fun m h0 h2 => bp_mem_tri h0 h2
  rcases hside with h1 | h1
  · have hl1 : l ≤ 1 := by linarith
    have hl'0 : 0 < l' := by linarith
    have hd : decide (l' ≤ 1) = true := decide_eq_true h1
    rw [hd, tau_bpc_ac hl1, tau_bpc_ac h1]
    have hθ' : s ≤ s / l' := by rw [le_div_iff₀ hl'0]; nlinarith
    have hθθ : s / l' < s / l := div_lt_div_of_pos_left hs0 hl0 hll
    have hsl : ∀ m, 0 < m → s / (s / m) = m := fun m hm => by field_simp
    refine
      { hsh := ⟨hs0, hs1, hθ', hθθ⟩
        hcd := fanCd_ac F.hO _ _ _ s _ _ hs0 hθ' hθθ (by rw [ch_bp F.hO, bpc_ac hl1, hsl l hl0])
          (ch_bs F.hO) (by rw [ch_bp F.hO, bpc_ac h1, hsl l' hl'0])
        hz := hz, hz' := hz'
        hzb := by rw [ch_bp F.hO]; exact bpc_onBd hl0 (by linarith)
        hzb' := by rw [ch_bp F.hO]; exact bpc_onBd hl'0 hl2
        hτ := by rw [ch_bp F.hO, tau_bpc_ac hl1]
        hτ' := by rw [ch_bp F.hO, tau_bpc_ac h1]
        hzT := hT l hl0.le (by linarith)
        hz'T := hT l' hl'0.le hl2.le
        hside := Or.inl ⟨by rw [ch_bp F.hO, bpc_ac hl1], by rw [ch_bp F.hO, bpc_ac h1]⟩ }
  · have hd : decide (l' ≤ 1) = false := decide_eq_false (by linarith)
    have h1' : 1 ≤ l' := by linarith
    rw [hd, tau_bpc_cb h1, tau_bpc_cb h1']
    have e2 : 0 < 2 - l := by linarith
    have e2' : 0 < 2 - l' := by linarith
    have hθ : (s - (l - 1)) / (2 - l) ≤ s := by rw [div_le_iff₀ e2]; nlinarith
    have hθθ : (s - (l' - 1)) / (2 - l') < (s - (l - 1)) / (2 - l) := by
      rw [div_lt_div_iff₀ e2' e2]; nlinarith
    have hq : ∀ m, 1 ≤ m → m < 2 →
        (s - (s - (m - 1)) / (2 - m)) / (1 - (s - (m - 1)) / (2 - m)) = m - 1 := by
      intro m hm hm2
      have e : (2 : ℚ) - m ≠ 0 := by linarith
      have e' : (1 : ℚ) - s ≠ 0 := by linarith
      have hX : 1 - (s - (m - 1)) / (2 - m) = (1 - s) / (2 - m) := by field_simp; ring
      have hY : s - (s - (m - 1)) / (2 - m) = (m - 1) * (1 - s) / (2 - m) := by field_simp; ring
      rw [hX, hY]; field_simp
    have hch : ∀ m, 1 ≤ m → m < 2 → ch α β a b c (bp a b c m) =
        ((s - (s - (m - 1)) / (2 - m)) / (1 - (s - (m - 1)) / (2 - m)),
          1 - (s - (s - (m - 1)) / (2 - m)) / (1 - (s - (m - 1)) / (2 - m))) := by
      intro m hm hm2
      rw [ch_bp F.hO, bpc_cb hm, hq m hm hm2]; ext <;> simp; ring
    refine
      { hsh := ⟨hs0, hs1, hθ, hθθ⟩
        hcd := fanCd_cb F.hO _ _ _ s _ _ hs1 hθ hθθ (hch l h1 (by linarith)) (ch_bs F.hO) (hch l' h1' hl2)
        hz := hz, hz' := hz'
        hzb := by rw [ch_bp F.hO]; exact bpc_onBd hl0 (by linarith)
        hzb' := by rw [ch_bp F.hO]; exact bpc_onBd (by linarith) hl2
        hτ := by rw [ch_bp F.hO, tau_bpc_cb h1]
        hτ' := by rw [ch_bp F.hO, tau_bpc_cb h1']
        hzT := hT l hl0.le (by linarith)
        hz'T := hT l' (by linarith) hl2.le
        hside := Or.inr ⟨by rw [ch_bp F.hO, bpc_cb h1]; simp; ring, by rw [ch_bp F.hO, bpc_cb h1']; simp; ring⟩ }

theorem ch_bp_cb (F : FanCtx α β a b c R s) {m : ℚ} (hm : 1 ≤ m) (hm2 : m < 2) : ch α β a b c (bp a b c m) =
    ((s - tau s (bpc m)) / (1 - tau s (bpc m)), 1 - (s - tau s (bpc m)) / (1 - tau s (bpc m))) := by
  have hs1 := F.hs1
  rw [tau_bpc_cb hm]
  have e : (2 : ℚ) - m ≠ 0 := by linarith
  have e' : (1 : ℚ) - s ≠ 0 := by linarith
  have hX : 1 - (s - (m - 1)) / (2 - m) = (1 - s) / (2 - m) := by field_simp; ring
  have hY : s - (s - (m - 1)) / (2 - m) = (m - 1) * (1 - s) / (2 - m) := by field_simp; ring
  have hq : (s - (s - (m - 1)) / (2 - m)) / (1 - (s - (m - 1)) / (2 - m)) = m - 1 := by
    rw [hX, hY]; field_simp
  rw [ch_bp F.hO, bpc_cb hm, hq]; ext <;> simp; ring

theorem tau_cb_le (F : FanCtx α β a b c R s) {m : ℚ} (hm : 1 ≤ m) (hm2 : m < 2) : tau s (bpc m) ≤ s := by
  have hs1 := F.hs1
  rw [tau_bpc_cb hm, div_le_iff₀ (by linarith)]; nlinarith

/-- the first fan triangle `(a, b*, bp l')`, `l' ≤ 1` -/
theorem FanCtx.gfirst (F : FanCtx α β a b c R s) {l' : ℚ} (hl0 : 0 < l') (hl1 : l' ≤ 1)
    (hz' : RayOK α β a b c R s (bp a b c l')) : GFirst F (bp a b c l') (tau s (bpc l')) := by
  have hs0 := F.hs0
  have hs1 := F.hs1
  rw [tau_bpc_ac hl1]
  have hθ' : s ≤ s / l' := by rw [le_div_iff₀ hl0]; nlinarith
  exact
    { hsh := ⟨hs0, hs1, hθ'⟩
      hcd := fanCd_first F.hO _ _ s _ hs0 hθ' (ch_bs F.hO) (by rw [ch_bp F.hO, bpc_ac hl1]; congr 1; field_simp)
      hz' := hz'
      hzb' := by rw [ch_bp F.hO]; exact bpc_onBd hl0 (by linarith)
      hτ' := by rw [ch_bp F.hO, tau_bpc_ac hl1]
      hz'T := bp_mem_tri hl0.le (by linarith)
      hside := by rw [ch_bp F.hO, bpc_ac hl1] }

/-- the last fan triangle `(bp l, b*, b)`, `1 ≤ l` -/
theorem FanCtx.glast (F : FanCtx α β a b c R s) {l : ℚ} (hl1 : 1 ≤ l) (hl2 : l < 2)
    (hz : RayOK α β a b c R s (bp a b c l)) : GLast F (bp a b c l) (tau s (bpc l)) :=
  { hsh := ⟨F.hs0, F.hs1, tau_cb_le F hl1 hl2⟩
    hcd := fanCd_last F.hO _ _ s _ F.hs1 (tau_cb_le F hl1 hl2) (ch_bp_cb F hl1 hl2) (ch_bs F.hO)
    hz := hz
    hzb := by rw [ch_bp F.hO]; exact bpc_onBd (by linarith) hl2
    hτ := by rw [ch_bp F.hO]
    hzT := bp_mem_tri (by linarith) hl2.le
    hside := by rw [ch_bp F.hO, bpc_cb hl1]; simp; ring }

/-- **Closing a step by a merge.** After the step from `bp l` to `bp l'` the boundary part ends with
`(bp x, bp l), (bp l, bp l')`; rotating, merging these two edges and rotating back gives the state at `l'`. -/
theorem FanCtx.trans_merge (F : FanCtx α β a b c R s)
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    {x l l' : ℚ} (hb : BEdge x l') (hxl : x < l) (hll : l < l') (Tpre : List Edge)
    (gA : Gen α β ((bp a b c x, bp a b c l) :: (bp a b c l, bp a b c l') ::
      ((bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ Tpre))))
    (nA : ((bp a b c x, bp a b c l) :: (bp a b c l, bp a b c l') ::
      ((bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ Tpre))).Nodup)
    (gB : Gen α β ((bp a b c x, bp a b c l') :: ((bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ Tpre))))
    (nB : ((bp a b c x, bp a b c l') :: ((bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ Tpre))).Nodup)
    (hpost : ∀ e ∈ (bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ Tpre),
      e ∈ Ech a b R ∨ NX α β e (bp a b c x, bp a b c l')) :
    ColEq (gevs α β ((bp a b c l, bp a b c l') :: (bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) ::
        (Ech a b R ++ (Tpre ++ [(bp a b c x, bp a b c l)]))))
      (gevs α β ((bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ (Tpre ++ [(bp a b c x, bp a b c l')])))) := by
  set post := (bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ Tpre) with hpost'
  have s1 := colEq_gevs_swap [(bp a b c x, bp a b c l)] ((bp a b c l, bp a b c l') :: post) gA.pdist
  have s2 := F.merge_fan hF3 hb hxl hll post gA nA gB nB hpost
  have s3 := colEq_gevs_swap [(bp a b c x, bp a b c l')] post gB.pdist
  have e1 : (bp a b c l, bp a b c l') :: (bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) ::
      (Ech a b R ++ (Tpre ++ [(bp a b c x, bp a b c l)])) =
      ((bp a b c l, bp a b c l') :: post) ++ [(bp a b c x, bp a b c l)] := by simp [hpost']
  have e3 : (bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ (Tpre ++ [(bp a b c x, bp a b c l')])) =
      post ++ [(bp a b c x, bp a b c l')] := by simp [hpost']
  rw [e1, e3]
  exact s1.symm.trans (s2.trans s3)

end fan

end Lean42
