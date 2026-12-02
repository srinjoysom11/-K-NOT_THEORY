/-
  Lean42.FanA1 -- a fan step whose only critical point between the rays is a crossing of `E` with the side `L`
  (case A1).

  The polygons before and after the step are as in `Lean42.FanA0`.  One edge `e0` of `E` crosses the new side
  `L = (z, z')`, at the point `Y0`, and `Y0` is the only critical point with slope strictly between the rays.  Then
  `e0` is a strand crossing `L` (`LStrand`); every other edge of `E` is a passing strand, because its ends and its
  crossing with `L` would be critical points different from `Y0`; the fan edges are inert; so `localA1` applies.
-/
import Lean42.FanA0

set_option autoImplicit false

namespace Lean42

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}
variable {F : FanCtx α β a b c R s} {z z' : Pt} {onAC : Bool} {θ θ' : ℚ}

theorem onBd_not_open {Y : ℚ × ℚ} (h : OnBd Y) : ¬ OpenT Y := by
  obtain ⟨-, -, h | h⟩ := h <;> intro ⟨h1, h2, h3⟩ <;> linarith

/-- a crossing has a drawn edge that is not a point, so its chart is injective along the edge -/
theorem cp_inj_of_xing (hO : Odet α β a b c ≠ 0) {e f : Edge} {x : Xing} (hx : xing α β e f = some x)
    {r r' : ℚ} (h : cp α β a b c e r = cp α β a b c e r') : r = r' := by
  have hd := (den_ne_iff hO e f).1 (xing_den_ne α β e f x hx)
  by_contra hne
  apply hd
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rw [cp_eq (e := e) r, cp_eq (e := e) r'] at h1 h2
  simp only [cp_zero, cp_one] at h1 h2
  have hsub : r - r' ≠ 0 := sub_ne_zero.2 hne
  have e1 : (ch α β a b c e.2).1 - (ch α β a b c e.1).1 = 0 := by
    have : (r - r') * ((ch α β a b c e.2).1 - (ch α β a b c e.1).1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hsub
  have e2 : (ch α β a b c e.2).2 - (ch α β a b c e.1).2 = 0 := by
    have : (r - r') * ((ch α β a b c e.2).2 - (ch α β a b c e.1).2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hsub
  simp only [det2, cdir, e1, e2]; ring

/-- **Case A1.** -/
theorem GStep.stepA1 (St : GStep F z z' onAC θ θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (T : List Edge)
    (hpwB : (T ++ [(z, lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkB : ∀ h ∈ T ++ [(z, lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hpwA : (T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkA : ∀ h ∈ T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hTo : ∀ f ∈ (lerp3 a b s, b) :: T, ∀ r : ℚ, 0 < r → r < 1 → ¬ OpenT (cp α β a b c f r))
    {e0 : Edge} (he0 : e0 ∈ Ech a b R) {x0 : Xing} (hx0 : xing α β e0 (z, z') = some x0)
    (hA1 : ∀ Y, Crit α β a b c R Y → θ' < tau s Y → tau s Y < θ → Y = cp α β a b c e0 x0.s) :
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
  obtain ⟨hY0bd, -, -, -⟩ := St.xingL he0 hx0
  have hY0o := onBd_not_open hY0bd
  obtain ⟨-, -, x01, x02, x03, x04⟩ := xing_params α β e0 (z, z') x0 hx0
  have hmem : ∀ e ∈ Ech a b R, e ∈ post := fun e he => by simp [hpost, he]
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
  -- two different edges of `post` share no point inside the fan triangle
  have hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → NoShared α β z bs z' e.1 e.2 f.1 f.2 := by
    intro e he f hf hef r r' h0 h1 h0' h1' hm hin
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
    have hc : Crit α β a b c R (cp α β a b c e r) :=
      Or.inr (Or.inl ⟨ho, e, he', f, hf', hef, r, r', h0.le, h1.le, h0'.le, h1'.le, rfl,
        (ch_of_prj hm).symm⟩)
    exact hY0o (hA1 _ hc hb1 hb2 ▸ ho)
  -- the ends of an edge of `E` are not critical between the rays
  have hend : ∀ e ∈ Ech a b R, ∀ r : ℚ, (r = 0 ∨ r = 1) →
      ¬ (Crit α β a b c R (cp α β a b c e r) ∧ θ' < tau s (cp α β a b c e r) ∧ tau s (cp α β a b c e r) < θ) := by
    intro e he r hr ⟨hc, h1, h2⟩
    have hY := hA1 _ hc h1 h2
    by_cases he' : e = e0
    · subst he'
      have := cp_inj_of_xing F.hO hx0 hY
      rcases hr with rfl | rfl <;> linarith
    · have hm := (dpt_iff_cp F.hO e e0 r x0.s).2 hY
      have hr0 : 0 ≤ r := by rcases hr with rfl | rfl <;> norm_num
      have hr1 : r ≤ 1 := by rcases hr with rfl | rfl <;> norm_num
      rcases gm_of_gen F.hG' (F.memE' he) (F.memE' he0) he' r x0.s hr0 hr1 x01.le x02.le hm with
        ⟨-, h3, h4, -⟩ | ⟨-, -, h5⟩ | ⟨-, -, h5⟩
      · rcases hr with rfl | rfl <;> linarith
      · linarith
      · linarith
  -- no other edge of `E` crosses `L`
  have hNT := noTriple_of_pd gA.pdist gA.nonadj
  have hLmem : (z, z') ∈ (z, z') :: (z', bs) :: post := List.mem_cons_self
  have hcross : ∀ e ∈ Ech a b R, e ≠ e0 → (xing α β e (z, z')).isSome = false := by
    intro e he hne
    cases hx : xing α β e (z, z') with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨-, hc, h1, h2⟩ := St.xingL he hx
      have hY := hA1 _ hc h1 h2
      obtain ⟨-, -, y1, y2, y3, y4⟩ := xing_params α β e (z, z') x hx
      have hme : dpt α β e x.s = dpt α β e0 x0.s := (dpt_iff_cp F.hO e e0 x.s x0.s).2 hY
      have p0 : dpt α β e0 x0.s = dpt α β (z, z') x0.t := xing_point α β e0 (z, z') x0 hx0
      have n0 : nonAdj (z, z') e0 = true := by rw [nonAdj_comm]; exact St.nonAdjL he0
      have n1 : nonAdj (z, z') e = true := by rw [nonAdj_comm]; exact St.nonAdjL he
      exact hNT _ hLmem e0 (by simp [hmem e0 he0]) e (by simp [hmem e he]) (Ne.symm hne) n0 n1
        x0.t x0.s x.s x03 x04 x01 x02 y1 y2 p0.symm (p0.symm.trans hme.symm)
  -- `e0` is a strand crossing `L`
  have hL0 : LStrand α β z bs z' e0 := by
    have o0 := St.end_out he0 (Or.inl rfl) (hend e0 he0 0 (Or.inl rfl))
    have o1 := St.end_out he0 (Or.inr rfl) (hend e0 he0 1 (Or.inr rfl))
    rw [lerp3_zero''] at o0; rw [lerp3_one''] at o1
    exact ⟨St.free hF3 he0, o0, o1, St.noCorner he0, by simp [hx0], St.nonAdjB he0, St.nonAdjR he0,
      St.nonAdjL he0⟩
  have hzb : z' ≠ bs := by
    intro h
    have := St.hzb'.1
    rw [h, hbs, ch_bs F.hO] at this
    exact lt_irrefl _ this
  refine localA1 hOt post e0 (hmem e0 he0) nB (fun h => by
      rcases List.mem_cons.1 h with h | h
      · exact St.z_ne (congrArg Prod.fst h).symm
      · exact nA2 h) (fun h => nA1 (List.mem_cons_of_mem _ h))
    (fun h => hzb (congrArg Prod.snd h)) gB.pdist gA.pdist hL0 ?_ hNF
  intro e he hne
  rcases fan_or e he with he' | he'
  · exact Or.inl (fanInert _ he')
  · exact Or.inr (St.outStrand hF3 he' (hend e he' 0 (Or.inl rfl)) (hend e he' 1 (Or.inr rfl))
      (hcross e he' hne))

end fan

end Lean42
