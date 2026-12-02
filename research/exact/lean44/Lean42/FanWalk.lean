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

theorem bp_one : bp a b c 1 = c := by rw [bp_ac le_rfl]; funext i; simp [lerp3_apply]

/-- **The first step.** From the bisected polygon `(a, b*), (b*, b), E` to the state at `l'`. -/
theorem FanCtx.walk_first (F : FanCtx α β a b c R s)
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    {l' : ℚ} (hl' : GoodPt F l') (hle : l' ≤ 1)
    (hA : ∀ Y, Crit α β a b c R Y → ¬ tau s (bpc l') < tau s Y) :
    ColEq (gevs α β ((a, lerp3 a b s) :: (lerp3 a b s, b) :: Ech a b R)) (gevs α β (FSt a b c R s l')) := by
  obtain ⟨hl0, hl2, hz'⟩ := hl'
  have Sf := F.gfirst hl0 hle hz'
  obtain ⟨pwB, kB⟩ := F.fan_first
  obtain ⟨pwA, kA⟩ := F.fan_first_bp ⟨hl0, hl2, hz'⟩ hle
  have c1 := Sf.stepFirst hF3 pwB kB pwA kA
    (fun r => F.tl_open hl0 hl2 _ List.mem_cons_self r) hA
  refine c1.trans ?_
  have gA := F.gen_fan _ pwA kA
  have sw := colEq_gevs_swap [(a, bp a b c l')] ((bp a b c l', lerp3 a b s) :: (lerp3 a b s, b) :: Ech a b R)
    (by simpa using gA.pdist)
  have hT : Tl a b c l' = [(a, bp a b c l')] := by simp [Tl, hle, bp_zero]
  unfold FSt
  rw [hT]
  simpa using sw

/-- **The last step.** From the state at `l` (on `cb`) to the polygon `a c b R`. -/
theorem FanCtx.walk_last (F : FanCtx α β a b c R s)
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    {l : ℚ} (hl : GoodPt F l) (h1 : 1 ≤ l)
    (hA : ∀ Y, Crit α β a b c R Y → ¬ tau s Y < tau s (bpc l)) :
    ColEq (gevs α β (FSt a b c R s l)) (gevs α β (edges (a :: c :: b :: R))) := by
  obtain ⟨hl0, hl2, hz⟩ := hl
  have Sl := F.glast h1 hl2 hz
  obtain ⟨pwB, kB⟩ := F.fan_B ⟨hl0, hl2, hz⟩
  obtain ⟨pwA, kA⟩ := F.fan_last ⟨hl0, hl2, hz⟩ h1
  have c1 := Sl.stepLast hF3 (Tl a b c l) pwB kB pwA kA
    (fun f hf r => F.tl_open hl0 hl2 f (List.mem_cons_of_mem _ hf) r) hA
  unfold FSt
  refine c1.trans ?_
  rw [edges_P']
  have ha0 : bp a b c 0 = a := bp_zero
  have hc1 : bp a b c 1 = c := bp_one
  have hb2 : bp a b c 2 = b := bp_two
  -- the edges `(a, c)`, `(c, b)` as fan edges
  have bAC : BEdge 0 1 := ⟨le_rfl, zero_lt_one, by norm_num, Or.inr le_rfl⟩
  have bCB : BEdge 1 2 := ⟨zero_le_one, by norm_num, le_rfl, Or.inl le_rfl⟩
  have pwP : [(bp a b c 0, bp a b c 1), (bp a b c 1, bp a b c 2)].Pairwise (NX α β) :=
    List.pairwise_pair.2 (gm_bb F.hO bAC bCB le_rfl)
  have kP : ∀ h ∈ [(bp a b c 0, bp a b c 1), (bp a b c 1, bp a b c 2)], FK α β a b c R s h := by
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact F.fk_bedge bAC (Or.inl rfl) (Or.inl rfl)
    · exact F.fk_bedge bCB (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have gP := F.gen_fan _ pwP kP
  rcases eq_or_lt_of_le h1 with h1 | h1
  · -- `bp l = c`: one rotation
    subst h1
    have hT : Tl a b c 1 = [(a, c)] := by simp [Tl, ha0, hc1]
    rw [hT, hc1]
    have sw := colEq_gevs_swap ((c, b) :: Ech a b R) [(a, c)] (by
      have hp : ([(bp a b c 0, bp a b c 1), (bp a b c 1, bp a b c 2)] ++ Ech a b R).Perm
          (((bp a b c 1, bp a b c 2) :: Ech a b R) ++ [(bp a b c 0, bp a b c 1)]) := by
        have := List.perm_append_comm (l₁ := [(bp a b c 0, bp a b c 1)])
          (l₂ := (bp a b c 1, bp a b c 2) :: Ech a b R)
        simpa using this
      have := (gen_perm hp gP).pdist
      rw [ha0, hc1, hb2] at this
      exact this)
    simpa using sw
  · -- `1 < l`: merge `(c, bp l)` and `(bp l, b)` into `(c, b)`
    have hT : Tl a b c l = [(bp a b c 0, bp a b c 1), (bp a b c 1, bp a b c l)] := by
      simp [Tl, show ¬ l ≤ 1 by linarith]
    rw [hT]
    set post := Ech a b R ++ [(bp a b c 0, bp a b c 1)] with hpost
    have gL := F.gen_fan _ pwA kA
    have nL := F.nodup_fan _ pwA kA
    rw [hT] at gL nL
    have pL : ([(bp a b c 0, bp a b c 1), (bp a b c 1, bp a b c l)] ++ [(bp a b c l, b)] ++ Ech a b R).Perm
        ((bp a b c 1, bp a b c l) :: (bp a b c l, b) :: post) := by
      have := List.perm_append_comm (l₁ := [(bp a b c 0, bp a b c 1)])
        (l₂ := (bp a b c 1, bp a b c l) :: (bp a b c l, b) :: Ech a b R)
      simpa [hpost] using this
    have pP : ([(bp a b c 0, bp a b c 1), (bp a b c 1, bp a b c 2)] ++ Ech a b R).Perm
        ((bp a b c 1, bp a b c 2) :: post) := by
      have := List.perm_append_comm (l₁ := [(bp a b c 0, bp a b c 1)])
        (l₂ := (bp a b c 1, bp a b c 2) :: Ech a b R)
      simpa [hpost] using this
    have gA : Gen α β ((bp a b c 1, bp a b c l) :: (bp a b c l, bp a b c 2) :: post) := by
      rw [hb2]; exact gen_perm pL gL
    have nA : ((bp a b c 1, bp a b c l) :: (bp a b c l, bp a b c 2) :: post).Nodup := by
      rw [hb2]; exact pL.nodup_iff.1 nL
    have gB : Gen α β ((bp a b c 1, bp a b c 2) :: post) := gen_perm pP gP
    have nB : ((bp a b c 1, bp a b c 2) :: post).Nodup := pP.nodup_iff.1 (F.nodup_fan _ pwP kP)
    have hpo : ∀ e ∈ post, e ∈ Ech a b R ∨ NX α β e (bp a b c 1, bp a b c 2) := by
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact Or.inl he
      · rw [List.mem_singleton] at he; subst he; exact Or.inr (gm_bb F.hO bAC bCB le_rfl)
    have m := F.merge_fan hF3 bCB h1 hl2 post gA nA gB nB hpo
    rw [hb2] at m
    have s1 := colEq_gevs_swap [(bp a b c 1, bp a b c l)] ((bp a b c l, b) :: post) (gen_perm pL gL).pdist
    have s3 := colEq_gevs_swap ((bp a b c 1, bp a b c 2) :: Ech a b R) [(bp a b c 0, bp a b c 1)]
      (by simpa [hpost] using gB.pdist)
    rw [ha0, hc1, hb2] at s3
    simp only [hpost, ha0, hc1] at m s1 s3
    rw [ha0, hc1]
    have e1 : (bp a b c l, b) :: (Ech a b R ++ [(a, c), (c, bp a b c l)]) =
        ((bp a b c l, b) :: (Ech a b R ++ [(a, c)])) ++ [(c, bp a b c l)] := by simp
    rw [e1]
    refine s1.symm.trans (m.trans ?_)
    simpa using s3

/-- **The bisection.** Splitting `(a, b)` at the pivot `b*` keeps the colouring counts. -/
theorem FanCtx.walk_bisect (F : FanCtx α β a b c R s)
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b) :
    ColEq (gevs α β (edges (a :: b :: R))) (gevs α β ((a, lerp3 a b s) :: (lerp3 a b s, b) :: Ech a b R)) := by
  have hs0 := F.hs0
  have hs1 := F.hs1
  obtain ⟨pw, k⟩ := F.fan_first
  have gA := F.gen_fan _ pw k
  have nA := F.nodup_fan _ pw k
  simp only [List.cons_append, List.nil_append] at gA nA
  have hba : lerp3 a b s ≠ a := fun h => by
    have := congrArg (fun X => (ch α β a b c X).1) h
    simp only [ch_bs F.hO, ch_a] at this; linarith
  have hbb : lerp3 a b s ≠ b := fun h => by
    have := congrArg (fun X => (ch α β a b c X).1) h
    simp only [ch_bs F.hO, ch_b F.hO] at this; linarith
  have hab : a ≠ b := fun h => by
    have := congrArg (fun X => (ch α β a b c X).1) h
    simp only [ch_a, ch_b F.hO] at this; norm_num at this
  rw [edges_P]
  refine (merge_bis hs0 hs1 hab (Ech a b R) (List.nodup_cons.2 ⟨F.ab_notin, chain_nodup F.ndE⟩) ?_ ?_
    (by have := F.hG.pdist; rwa [edges_P] at this) gA.pdist ?_ ?_ ?_).symm
  · intro h
    rcases List.mem_cons.1 h with h | h
    · exact hba (congrArg Prod.fst h)
    · exact (List.nodup_cons.1 (List.nodup_cons.1 nA).2).1 h
  · intro h
    rcases List.mem_cons.1 h with h | h
    · exact hbb (congrArg Prod.snd h)
    · exact (List.nodup_cons.1 nA).1 (List.mem_cons_of_mem _ h)
  · intro e he
    exact gm_of_gen F.hG (F.memE he) F.ab_mem (fun h => F.ab_notin (h ▸ he))
  · intro e he r h0 h1 hm
    have hc := (dpt_iff_cp F.hO e (a, b) r s).1 hm
    rw [F.cp_ab s] at hc
    rcases F.hab e he r s h0 h1 hc with h | h <;> linarith
  · intro e he y hy heq
    obtain ⟨-, -, y1, y2, y3, y4⟩ := xing_params α β e _ y hy
    have hp : dpt α β e y.s = dpt α β (a, b) y.t := xing_point α β e _ y hy
    rw [dpt_eq_prj, dpt_eq_prj] at hp
    have hPQ : lerp3 e.1 e.2 y.s = lerp3 a b y.t :=
      pt_eq_of_prj hp (by rw [lerp3_apply, lerp3_apply]; simpa using heq)
    have hT : lerp3 e.1 e.2 y.s ∈ tri a b c := by rw [hPQ]; exact lerp3_mem_tri_ab _ y3.le y4.le
    have hc : (ch α β a b c (lerp3 e.1 e.2 y.s)).1 = 0 ∨ (ch α β a b c (lerp3 e.1 e.2 y.s)).1 = 1 := by
      rcases hF3 e he y.s y1.le y2.le hT with h | h
      · left; rw [h, ch_a]
      · right; rw [h, ch_b F.hO]
    rw [hPQ, ch_ab F.hO] at hc
    rcases hc with h | h <;> simp at h <;> linarith

end fan

end Lean42
