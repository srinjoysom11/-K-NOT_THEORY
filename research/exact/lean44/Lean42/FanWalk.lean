/-
  Lean42.FanWalk -- one step of the fan walk: the state at `bp l` becomes the state at `bp l'`.

  The state at `l` is the closed polygon `FSt l = (bp l, b*) :: (b*, b) :: (E ++ Tl l)`.  One step adds the fan
  triangle `(bp l, b*, bp l')` (`GStep.step'`), then closes the boundary part: it merges `(bp x, bp l)` and
  `(bp l, bp l')` (`FanCtx.trans_merge`), or, at the corner `l = 1`, only rotates.
-/
import Lean42.FanTrans
import Lean42.FanLists

set_option autoImplicit false

namespace Lean42

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

/-- the fan state at the boundary point `bp l` -/
def FSt (a b c : Pt) (R : List Pt) (s l : ℚ) : List Edge :=
  (bp a b c l, lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ Tl a b c l)

/-- `trans_merge` with its hypotheses read off the fan lists -/
theorem FanCtx.trans_merge' (F : FanCtx α β a b c R s)
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    {x l l' : ℚ} (hb : BEdge x l') (hxl : x < l) (hll : l < l') (Tpre : List Edge)
    (pwA : (Tpre ++ [(bp a b c x, bp a b c l)] ++ [(bp a b c l, bp a b c l'), (bp a b c l', lerp3 a b s),
      (lerp3 a b s, b)]).Pairwise (NX α β))
    (kA : ∀ h ∈ Tpre ++ [(bp a b c x, bp a b c l)] ++ [(bp a b c l, bp a b c l'), (bp a b c l', lerp3 a b s),
      (lerp3 a b s, b)], FK α β a b c R s h)
    (pwB : (Tpre ++ [(bp a b c x, bp a b c l')] ++ [(bp a b c l', lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (kB : ∀ h ∈ Tpre ++ [(bp a b c x, bp a b c l')] ++ [(bp a b c l', lerp3 a b s), (lerp3 a b s, b)],
      FK α β a b c R s h) :
    ColEq (gevs α β ((bp a b c l, bp a b c l') :: (bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) ::
        (Ech a b R ++ (Tpre ++ [(bp a b c x, bp a b c l)]))))
      (gevs α β ((bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) ::
        (Ech a b R ++ (Tpre ++ [(bp a b c x, bp a b c l')])))) := by
  have gA0 := F.gen_fan _ pwA kA
  have nA0 := F.nodup_fan _ pwA kA
  have gB0 := F.gen_fan _ pwB kB
  have nB0 := F.nodup_fan _ pwB kB
  have pA : (Tpre ++ [(bp a b c x, bp a b c l)] ++ [(bp a b c l, bp a b c l'), (bp a b c l', lerp3 a b s),
      (lerp3 a b s, b)] ++ Ech a b R).Perm ((bp a b c x, bp a b c l) :: (bp a b c l, bp a b c l') ::
      ((bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ Tpre))) := by
    have := List.perm_append_comm (l₁ := Tpre) (l₂ := (bp a b c x, bp a b c l) :: (bp a b c l, bp a b c l') ::
      (bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: Ech a b R)
    simpa using this
  have pB : (Tpre ++ [(bp a b c x, bp a b c l')] ++ [(bp a b c l', lerp3 a b s), (lerp3 a b s, b)] ++
      Ech a b R).Perm ((bp a b c x, bp a b c l') ::
      ((bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ Tpre))) := by
    have := List.perm_append_comm (l₁ := Tpre) (l₂ := (bp a b c x, bp a b c l') ::
      (bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: Ech a b R)
    simpa using this
  refine F.trans_merge hF3 hb hxl hll Tpre (gen_perm pA gA0) (pA.nodup_iff.1 nA0) (gen_perm pB gB0)
    (pB.nodup_iff.1 nB0) ?_
  intro e he
  have hpw := List.pairwise_append.1 pwB
  have hmid : (bp a b c x, bp a b c l') ∈ Tpre ++ [(bp a b c x, bp a b c l')] := by simp
  simp only [List.mem_cons, List.mem_append] at he
  rcases he with rfl | rfl | he | he
  · exact Or.inr (hpw.2.2 _ hmid _ (by simp)).symm
  · exact Or.inr (hpw.2.2 _ hmid _ (by simp)).symm
  · exact Or.inl he
  · have h2 := List.pairwise_append.1 hpw.1
    exact Or.inr (h2.2.2 _ he _ (by simp))

/-- **One step of the fan walk.** If no two critical points lie strictly between the rays to `bp l` and
`bp l'`, the colouring counts of the states at `l` and `l'` agree. -/
theorem FanCtx.walk_step (F : FanCtx α β a b c R s)
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (hH : ∀ e ∈ Ech a b R, ∀ f ∈ Ech a b R, ∀ x : Xing, xing α β e f = some x →
      e.1 2 + x.s * (e.2 2 - e.1 2) ≠ f.1 2 + x.t * (f.2 2 - f.1 2))
    {l l' : ℚ} (hl : GoodPt F l) (hl' : GoodPt F l') (hll : l < l') (hside : l' ≤ 1 ∨ 1 ≤ l)
    (hU : ∀ Y Y', Crit α β a b c R Y → Crit α β a b c R Y' → tau s (bpc l') < tau s Y → tau s Y < tau s (bpc l) →
      tau s (bpc l') < tau s Y' → tau s Y' < tau s (bpc l) → Y = Y') :
    ColEq (gevs α β (FSt a b c R s l)) (gevs α β (FSt a b c R s l')) := by
  obtain ⟨hl0, hl2, hz⟩ := hl
  obtain ⟨hl0', hl2', hz'⟩ := hl'
  have St := F.gstep hl0 hll hl2' hside hz hz'
  obtain ⟨pwB, kB⟩ := F.fan_B ⟨hl0, hl2, hz⟩
  obtain ⟨pwA, kA⟩ := F.fan_A ⟨hl0, hl2, hz⟩ ⟨hl0', hl2', hz'⟩ hll hside
  obtain ⟨pwB', kB'⟩ := F.fan_B ⟨hl0', hl2', hz'⟩
  have c1 := St.step' hF3 hH (Tl a b c l) pwB kB pwA kA (F.tl_open hl0 hl2) hU
  unfold FSt
  refine c1.trans ?_
  rcases hside with h1 | h1
  · -- both on `ac`: merge `(a, bp l)` and `(bp l, bp l')`
    have hT : Tl a b c l = [] ++ [(bp a b c 0, bp a b c l)] := by simp [Tl, show l ≤ 1 by linarith]
    have hT' : Tl a b c l' = [] ++ [(bp a b c 0, bp a b c l')] := by simp [Tl, h1]
    rw [hT] at pwA kA ⊢
    rw [hT'] at pwB' kB' ⊢
    exact F.trans_merge' hF3 ⟨le_rfl, hl0', by linarith, Or.inr h1⟩ hl0 hll [] pwA kA pwB' kB'
  rcases eq_or_lt_of_le h1 with h1 | h1
  · -- the corner `c`: only a rotation
    subst h1
    have hT : Tl a b c 1 = [(bp a b c 0, bp a b c 1)] := by simp [Tl]
    have hT' : Tl a b c l' = [(bp a b c 0, bp a b c 1), (bp a b c 1, bp a b c l')] := by
      simp [Tl, show ¬ l' ≤ 1 by linarith]
    rw [hT, hT']
    have gA := F.gen_fan _ pwA kA
    rw [hT] at gA
    have hp : ([(bp a b c 0, bp a b c 1)] ++ [(bp a b c 1, bp a b c l'), (bp a b c l', lerp3 a b s),
        (lerp3 a b s, b)] ++ Ech a b R).Perm ([(bp a b c 1, bp a b c l')] ++ ((bp a b c l', lerp3 a b s) ::
        (lerp3 a b s, b) :: (Ech a b R ++ [(bp a b c 0, bp a b c 1)]))) := by
      have := List.perm_append_comm (l₁ := [(bp a b c 0, bp a b c 1)]) (l₂ := (bp a b c 1, bp a b c l') ::
        (bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: Ech a b R)
      simpa using this
    have sw := colEq_gevs_swap _ _ (gen_perm hp gA).pdist
    have e2 : ((bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ [(bp a b c 0, bp a b c 1)])) ++
        [(bp a b c 1, bp a b c l')] = (bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) ::
        (Ech a b R ++ [(bp a b c 0, bp a b c 1), (bp a b c 1, bp a b c l')]) := by simp
    rw [e2] at sw
    exact sw
  · -- both on `cb`, past the corner: merge `(c, bp l)` and `(bp l, bp l')`
    have hT : Tl a b c l = [(bp a b c 0, bp a b c 1)] ++ [(bp a b c 1, bp a b c l)] := by
      simp [Tl, show ¬ l ≤ 1 by linarith]
    have hT' : Tl a b c l' = [(bp a b c 0, bp a b c 1)] ++ [(bp a b c 1, bp a b c l')] := by
      simp [Tl, show ¬ l' ≤ 1 by linarith]
    rw [hT] at pwA kA ⊢
    rw [hT'] at pwB' kB' ⊢
    exact F.trans_merge' hF3 ⟨zero_le_one, by linarith, by linarith, Or.inl le_rfl⟩ h1 hll [(bp a b c 0, bp a b c 1)] pwA kA pwB' kB'

end fan

end Lean42
