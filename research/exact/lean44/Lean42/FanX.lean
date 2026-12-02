/-
  Lean42.FanX -- a fan step whose only critical point between the rays is a crossing of two edges of `E` drawn
  strictly inside the fan triangle (case X).

  The crossing is that of `e1` over `e2`.  Both are passing strands; no other edge of `E` passes through the crossing
  (three edges would meet in one drawn point); the fan edges are inert; so `localX` applies.
-/
import Lean42.FanV

set_option autoImplicit false

namespace Lean42

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}
variable {F : FanCtx α β a b c R s} {z z' : Pt} {onAC : Bool} {θ θ' : ℚ}

/-- **Case X.** -/
theorem GStep.stepX (St : GStep F z z' onAC θ θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (T : List Edge)
    (hpwB : (T ++ [(z, lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkB : ∀ h ∈ T ++ [(z, lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hpwA : (T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkA : ∀ h ∈ T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hTo : ∀ f ∈ (lerp3 a b s, b) :: T, ∀ r : ℚ, 0 < r → r < 1 → ¬ OpenT (cp α β a b c f r))
    {e1 e2 : Edge} (he1 : e1 ∈ Ech a b R) (he2 : e2 ∈ Ech a b R) {x0 : Xing} (hx : xing α β e1 e2 = some x0)
    (hov : x0.eOver = true)
    (hin : ∀ k : Fin 3, 0 < cd α β z (lerp3 a b s) z' k (lerp3 e1.1 e1.2 x0.s))
    (hAX : ∀ Y, Crit α β a b c R Y → θ' < tau s Y → tau s Y < θ → Y = cp α β a b c e1 x0.s) :
    ColEq (gevs α β ((z, lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ T)))
      (gevs α β ((z, z') :: (z', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ T))) := by
  set bs := lerp3 a b s with hbs
  set post := (bs, b) :: (Ech a b R ++ T) with hpost
  have pB : (T ++ [(z, bs), (bs, b)] ++ Ech a b R).Perm ((z, bs) :: post) := by
    rw [List.append_assoc]; refine List.perm_append_comm.trans ?_
    simp only [hpost, List.cons_append, List.nil_append]; exact List.Perm.refl _
  have pA : (T ++ [(z, z'), (z', bs), (bs, b)] ++ Ech a b R).Perm ((z, z') :: (z', bs) :: post) := by
    rw [List.append_assoc]; refine List.perm_append_comm.trans ?_
    simp only [hpost, List.cons_append, List.nil_append]; exact List.Perm.refl _
  have gB := gen_perm pB (F.gen_fan _ hpwB hkB)
  have gA := gen_perm pA (F.gen_fan _ hpwA hkA)
  have nB := pB.nodup_iff.1 (F.nodup_fan _ hpwB hkB)
  have nA := pA.nodup_iff.1 (F.nodup_fan _ hpwA hkA)
  have nxA := nx_all hpwA
  have nxB := nx_all hpwB
  have nA1 : (z, z') ∉ (z', bs) :: post := (List.nodup_cons.1 nA).1
  have nA2 : (z', bs) ∉ post := (List.nodup_cons.1 (List.nodup_cons.1 nA).2).1
  have nB1 : (z, bs) ∉ post := (List.nodup_cons.1 nB).1
  have hOt := St.hOt
  obtain ⟨hY0o, -, -⟩ := St.inside_btw hin
  obtain ⟨-, -, xs0, xs1, xt0, xt1⟩ := xing_params α β e1 e2 x0 hx
  have hpt : dpt α β e1 x0.s = dpt α β e2 x0.t := xing_point α β e1 e2 x0 hx
  have hmem : ∀ e ∈ Ech a b R, e ∈ post := fun e he => by simp [hpost, he]
  have h12 : e1 ≠ e2 := by
    intro h; subst h
    apply (den_ne_iff F.hO e1 e1).1 (xing_den_ne α β e1 e1 x0 hx)
    simp only [det2]; ring
  -- the nonadjacency of `e1` with an edge of `E` meeting it at an interior point of `e1`
  have nadj : ∀ g ∈ Ech a b R, g ≠ e1 → ∀ r : ℚ, 0 ≤ r → r ≤ 1 →
      dpt α β e1 x0.s = dpt α β g r → nonAdj e1 g = true ∧ 0 < r ∧ r < 1 := by
    intro g hg hne r h0 h1 hm
    rcases gm_of_gen F.hG' (F.memE' he1) (F.memE' hg) (Ne.symm hne) x0.s r xs0.le xs1.le h0 h1 hm with
      ⟨hn, -, -, hr0, hr1, -⟩ | ⟨-, h5, -⟩ | ⟨-, h5, -⟩
    · exact ⟨hn, hr0, hr1⟩
    · linarith
    · linarith
  have n12 := (nadj e2 he2 (Ne.symm h12) x0.t xt0.le xt1.le hpt).1
  -- no edge of `E` other than `e1`, `e2` passes through the crossing
  have hNT := noTriple_of_pd F.hG'.pdist F.hG'.nonadj
  have noMeet : ∀ g ∈ Ech a b R, g ≠ e1 → g ≠ e2 → ∀ r : ℚ, 0 ≤ r → r ≤ 1 →
      cp α β a b c g r ≠ cp α β a b c e1 x0.s := by
    intro g hg h1 h2 r h0 h1' hY
    have hm := (dpt_iff_cp F.hO e1 g x0.s r).2 hY.symm
    obtain ⟨n1g, hr0, hr1⟩ := nadj g hg h1 r h0 h1' hm
    exact hNT e1 (F.memE' he1) e2 (F.memE' he2) g (F.memE' hg) (Ne.symm h2) n12 n1g x0.s x0.t r xs0 xs1 xt0 xt1
      hr0 hr1 hpt hm
  -- the ends of the edges of `E` are not drawn at the crossing
  have endMeet : ∀ g ∈ Ech a b R, ∀ r : ℚ, (r = 0 ∨ r = 1) → cp α β a b c g r ≠ cp α β a b c e1 x0.s := by
    intro g hg r hr hY
    have hr0 : 0 ≤ r := by rcases hr with rfl | rfl <;> norm_num
    have hr1 : r ≤ 1 := by rcases hr with rfl | rfl <;> norm_num
    by_cases hg1 : g = e1
    · subst hg1
      exact F.cp_ne hg (by rcases hr with rfl | rfl <;> intro h <;> linarith) hY
    · have hm := (dpt_iff_cp F.hO e1 g x0.s r).2 hY.symm
      obtain ⟨-, h3, h4⟩ := nadj g hg hg1 r hr0 hr1 hm
      rcases hr with rfl | rfl <;> linarith
  have hend : ∀ e ∈ Ech a b R, ∀ r : ℚ, (r = 0 ∨ r = 1) →
      ¬ (Crit α β a b c R (cp α β a b c e r) ∧ θ' < tau s (cp α β a b c e r) ∧ tau s (cp α β a b c e r) < θ) :=
    fun e he r hr ⟨hc, b1, b2⟩ => endMeet e he r hr (hAX _ hc b1 b2)
  -- no edge of `E` crosses `L`
  have hxL : ∀ e ∈ Ech a b R, (xing α β e (z, z')).isSome = false := by
    intro e he
    cases hx' : xing α β e (z, z') with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨hbd, hc, h1, h2⟩ := St.xingL he hx'
      exact onBd_not_open hbd (hAX _ hc h1 h2 ▸ hY0o)
  have hOut : ∀ e ∈ Ech a b R, OutStrand α β z bs z' e := fun e he =>
    St.outStrand hF3 he (hend e he 0 (Or.inl rfl)) (hend e he 1 (Or.inr rfl)) (hxL e he)
  -- the fan edges of `post` are inert
  have fanInert : ∀ f ∈ (bs, b) :: T, Inert α β z bs z' f := by
    intro f hf
    have hfp : f ∈ post := by
      rcases List.mem_cons.1 hf with rfl | hf
      · simp [hpost]
      · simp [hpost, hf]
    have hfA : f ∈ T ++ [(z, z'), (z', bs), (bs, b)] := by
      rcases List.mem_cons.1 hf with rfl | hf
      · simp
      · simp [hf]
    have hfB : f ∈ T ++ [(z, bs), (bs, b)] := by
      rcases List.mem_cons.1 hf with rfl | hf
      · simp
      · simp [hf]
    refine St.inert_of_nx (nxA f hfA _ (by simp [hbs]) (fun h => nA1 (h ▸ List.mem_cons_of_mem _ hfp)))
      (nxB f hfB _ (by simp [hbs]) (fun h => nB1 (h ▸ hfp)))
      (nxA f hfA _ (by simp [hbs]) (fun h => nA2 (h ▸ hfp))) ?_
    intro r h0 h1 hin
    exact hTo f hf r h0 h1 (St.inside_btw hin).1
  have fan_or : ∀ g ∈ post, g ∈ (bs, b) :: T ∨ g ∈ Ech a b R := by
    intro g hg
    simp only [hpost, List.mem_cons, List.mem_append] at hg
    rcases hg with h | h | h
    · left; simp [h]
    · right; exact h
    · left; simp [h]
  -- two edges of `post`, other than the pair `e1`, `e2`, share no interior point inside the fan triangle
  have hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → ¬ (e = e1 ∧ f = e2) → ¬ (e = e2 ∧ f = e1) →
      NoShared α β z bs z' e.1 e.2 f.1 f.2 := by
    intro e he f hf hef n1 n2 r r' h0 h1 h0' h1' hm hin
    have hin' : ∀ k : Fin 3, 0 < cd α β z bs z' k (lerp3 e.1 e.2 r) := by
      intro k; fin_cases k
      · exact hin.1
      · exact hin.2.1
      · exact hin.2.2
    have hinf : ∀ k : Fin 3, 0 < cd α β z bs z' k (lerp3 f.1 f.2 r') := by
      intro k
      have := hin' k
      fin_cases k <;> simpa [cd, la, lb, lc, hm] using this
    rcases fan_or e he with he' | he'
    · exact hTo e he' r h0 h1 (St.inside_btw hin').1
    rcases fan_or f hf with hf' | hf'
    · exact hTo f hf' r' h0' h1' (St.inside_btw hinf).1
    obtain ⟨ho, hb1, hb2⟩ := St.inside_btw hin'
    have hef' : cp α β a b c e r = cp α β a b c f r' := ch_of_prj hm
    have hc : Crit α β a b c R (cp α β a b c e r) :=
      Or.inr (Or.inl ⟨ho, e, he', f, hf', hef, r, r', h0.le, h1.le, h0'.le, h1'.le, rfl, hef'.symm⟩)
    have hY := hAX _ hc hb1 hb2
    by_cases ha : e = e1 ∨ e = e2
    · by_cases hb : f = e1 ∨ f = e2
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hef rfl
        · exact n1 ⟨rfl, rfl⟩
        · exact n2 ⟨rfl, rfl⟩
        · exact hef rfl
      · push_neg at hb
        exact noMeet f hf' hb.1 hb.2 r' h0'.le h1'.le (hef'.symm.trans hY)
    · push_neg at ha
      exact noMeet e he' ha.1 ha.2 r h0.le h1.le hY
  have hzb : z' ≠ bs := by
    intro h
    have := St.hzb'.1
    rw [h, hbs, ch_bs F.hO] at this
    exact lt_irrefl _ this
  refine localX hOt post e1 e2 x0 (hmem e1 he1) (hmem e2 he2) h12 nB (fun h => by
      rcases List.mem_cons.1 h with h | h
      · exact St.z_ne (congrArg Prod.fst h).symm
      · exact nA2 h) (fun h => nA1 (List.mem_cons_of_mem _ h)) gB.pdist gA.pdist (hOut e1 he1) (hOut e2 he2)
    n12 hx hov hin ?_ hNF ?_
  · intro e he _ _
    rcases fan_or e he with he' | he'
    · exact Or.inl (fanInert _ he')
    · exact Or.inr (hOut e he')
  · intro e he h1 h2 r h0 h1' hp
    have hY : cp α β a b c e r = cp α β a b c e1 x0.s := ch_of_prj hp
    rcases fan_or e he with he' | he'
    · exact hTo e he' r h0 h1' (hY ▸ hY0o)
    · exact noMeet e he' h1 h2 r h0.le h1'.le hY

end fan

end Lean42
