/-
  Lean42.FanV -- a fan step whose only critical point between the rays is a vertex of `E` drawn strictly inside the
  fan triangle (case V).

  The vertex `v` is the end of an edge `em` of `E` and the start of the next edge `ep`.  Both are arms of `v` (each
  crosses one of the sides `B`, `R` of the fan triangle and not `L`); every other edge of `E` is a passing strand that
  avoids `v`; the fan edges are inert; so `localV` applies.
-/
import Lean42.FanA1

set_option autoImplicit false

namespace Lean42

/-- an edge of a chain is followed by the next edge of the chain, unless it ends at the last vertex -/
theorem chain_split : ∀ (l : List Pt) {e : Edge}, e ∈ chain l →
    (∃ A B : List Edge, ∃ f : Edge, chain l = A ++ e :: f :: B ∧ f.1 = e.2) ∨
      (∀ h : l ≠ [], e.2 = l.getLast h)
  | [], _, he => by simp [chain] at he
  | [_], _, he => by simp [chain] at he
  | x :: y :: l, e, he => by
    simp only [chain, List.mem_cons] at he
    rcases he with rfl | he
    · cases l with
      | nil => right; intro _; simp
      | cons w l' =>
        left
        exact ⟨[], chain (w :: l'), (y, w), by simp [chain], rfl⟩
    · rcases chain_split (y :: l) he with ⟨A, B, f, hc, hf⟩ | h
      · left
        exact ⟨(x, y) :: A, B, f, by simp [chain, hc], hf⟩
      · right
        intro _
        rw [h (by simp)]
        simp

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

/-- an edge whose chart takes one value at two parameters is drawn as a point -/
theorem cp_const (e : Edge) {r r' : ℚ} (hne : r ≠ r') (h : cp α β a b c e r = cp α β a b c e r') :
    ch α β a b c e.1 = ch α β a b c e.2 := by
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
  exact Prod.ext (by linarith) (by linarith)

variable {F : FanCtx α β a b c R s} {z z' : Pt} {onAC : Bool} {θ θ' : ℚ}

/-- an edge of `E` is not drawn as a point -/
theorem FanCtx.cp_ne (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R) {r r' : ℚ} (hne : r ≠ r')
    (h : cp α β a b c e r = cp α β a b c e r') : False :=
  (prj_ne_iff F.hO e.1 e.2).1 (F.hG'.vert e (F.memE' he)) (cp_const e hne h)

/-- **Case V.** -/
theorem GStep.stepV (St : GStep F z z' onAC θ θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (T : List Edge)
    (hpwB : (T ++ [(z, lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkB : ∀ h ∈ T ++ [(z, lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hpwA : (T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkA : ∀ h ∈ T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hTo : ∀ f ∈ (lerp3 a b s, b) :: T, ∀ r : ℚ, 0 < r → r < 1 → ¬ OpenT (cp α β a b c f r))
    {em : Edge} (hem : em ∈ Ech a b R) (hin : ∀ k : Fin 3, 0 < cd α β z (lerp3 a b s) z' k em.2)
    (hAV : ∀ Y, Crit α β a b c R Y → θ' < tau s Y → tau s Y < θ → Y = ch α β a b c em.2) :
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
  -- the next edge `ep` of `E`
  obtain ⟨E1, E2, ep, hE, hV⟩ : ∃ E1 E2 : List Edge, ∃ ep : Edge,
      Ech a b R = E1 ++ em :: ep :: E2 ∧ ep.1 = em.2 := by
    rcases chain_split (b :: (R ++ [a])) hem with h | h
    · exact h
    · exfalso
      have ha : em.2 = a := by rw [h (by simp)]; simp
      obtain ⟨k, hk⟩ := St.a_out
      have := hin k
      rw [ha] at this
      linarith
  have hep : ep ∈ Ech a b R := by rw [hE]; simp
  have hmp : em ≠ ep := by
    intro h; subst h; exact chain_ne F.ndE hem hV
  have hmem : ∀ e ∈ Ech a b R, e ∈ post := fun e he => by simp [hpost, he]
  have hcm1 : cp α β a b c em 1 = ch α β a b c em.2 := cp_one _
  have hcp0 : cp α β a b c ep 0 = ch α β a b c em.2 := by rw [cp_zero, hV]
  -- no point of an edge of `E` other than `em`, `ep`, and no interior point of `em`, `ep`, is drawn at `v`
  have noMeet : ∀ g ∈ Ech a b R, ∀ r : ℚ, 0 < r → r < 1 → cp α β a b c g r ≠ ch α β a b c em.2 := by
    intro g hg r h0 h1 hY
    by_cases hgm : g = em
    · subst hgm
      exact F.cp_ne hg (ne_of_lt h1) (hY.trans hcm1.symm)
    · have hm := (dpt_iff_cp F.hO g em r 1).2 (hY.trans hcm1.symm)
      rcases gm_of_gen F.hG' (F.memE' hg) (F.memE' hem) hgm r 1 h0.le h1.le zero_le_one le_rfl hm with
        ⟨-, -, -, -, h4, -⟩ | ⟨-, h5, -⟩ | ⟨-, h5, -⟩
      · exact lt_irrefl _ h4
      · linarith
      · linarith
  have endMeet : ∀ g ∈ Ech a b R, g ≠ em → g ≠ ep → ∀ r : ℚ, (r = 0 ∨ r = 1) →
      cp α β a b c g r ≠ ch α β a b c em.2 := by
    intro g hg h1 h2 r hr hY
    have hr0 : 0 ≤ r := by rcases hr with rfl | rfl <;> norm_num
    have hr1 : r ≤ 1 := by rcases hr with rfl | rfl <;> norm_num
    have hm1 := (dpt_iff_cp F.hO g em r 1).2 (hY.trans hcm1.symm)
    have hm2 := (dpt_iff_cp F.hO g ep r 0).2 (hY.trans hcp0.symm)
    have r0 : r = 0 := by
      rcases gm_of_gen F.hG' (F.memE' hg) (F.memE' hem) h1 r 1 hr0 hr1 zero_le_one le_rfl hm1 with
        ⟨-, -, -, -, h4, -⟩ | ⟨-, -, h5⟩ | ⟨-, h5, -⟩
      · exact absurd h4 (lt_irrefl _)
      · norm_num at h5
      · exact h5
    have r1 : r = 1 := by
      rcases gm_of_gen F.hG' (F.memE' hg) (F.memE' hep) h2 r 0 hr0 hr1 le_rfl zero_le_one hm2 with
        ⟨-, -, -, h4, -⟩ | ⟨-, h5, -⟩ | ⟨-, -, h5⟩
      · exact absurd h4 (lt_irrefl _)
      · exact h5
      · norm_num at h5
    rw [r0] at r1; norm_num at r1
  -- no edge of `E` crosses `L`
  have hxL : ∀ e ∈ Ech a b R, (xing α β e (z, z')).isSome = false := by
    intro e he
    cases hx : xing α β e (z, z') with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨hbd, hc, h1, h2⟩ := St.xingL he hx
      exact onBd_not_open hbd (hAV _ hc h1 h2 ▸ hY0o)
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
  -- two different edges of `post` share no interior point inside the fan triangle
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
    have hef' : cp α β a b c e r = cp α β a b c f r' := ch_of_prj hm
    have hc : Crit α β a b c R (cp α β a b c e r) :=
      Or.inr (Or.inl ⟨ho, e, he', f, hf', hef, r, r', h0.le, h1.le, h0'.le, h1'.le, rfl, hef'.symm⟩)
    have hY := hAV _ hc hb1 hb2
    by_cases hem' : e = em
    · subst hem'
      exact noMeet f hf' r' h0' h1' (hef'.symm.trans hY)
    · exact noMeet e he' r h0 h1 hY
  have hend : ∀ e ∈ Ech a b R, e ≠ em → e ≠ ep → ∀ r : ℚ, (r = 0 ∨ r = 1) →
      ¬ (Crit α β a b c R (cp α β a b c e r) ∧ θ' < tau s (cp α β a b c e r) ∧ tau s (cp α β a b c e r) < θ) :=
    fun e he h1 h2 r hr ⟨hc, b1, b2⟩ => endMeet e he h1 h2 r hr (hAV _ hc b1 b2)
  -- the outer ends of the arms are outside
  have hmo : ∃ k : Fin 3, cd α β z bs z' k em.1 < 0 := by
    have := St.end_out hem (Or.inl rfl) (fun ⟨hc, b1, b2⟩ =>
      F.cp_ne hem (zero_ne_one) ((hAV _ hc b1 b2).trans hcm1.symm))
    rwa [lerp3_zero''] at this
  have hpo : ∃ k : Fin 3, cd α β z bs z' k ep.2 < 0 := by
    have := St.end_out hep (Or.inr rfl) (fun ⟨hc, b1, b2⟩ =>
      F.cp_ne hep (one_ne_zero) ((hAV _ hc b1 b2).trans hcp0.symm))
    rwa [lerp3_one''] at this
  have hzb : z' ≠ bs := by
    intro h
    have := St.hzb'.1
    rw [h, hbs, ch_bs F.hO] at this
    exact lt_irrefl _ this
  have hpost' : post = ((bs, b) :: E1) ++ em :: ep :: (E2 ++ T) := by
    simp [hpost, hE]
  refine localV hOt post ((bs, b) :: E1) (E2 ++ T) em ep hpost' hmp hV.symm nB (fun h => by
      rcases List.mem_cons.1 h with h | h
      · exact St.z_ne (congrArg Prod.fst h).symm
      · exact nA2 h) (fun h => nA1 (List.mem_cons_of_mem _ h)) gB.pdist gA.pdist hin hmo hpo
    ⟨St.free hF3 hem, St.noCorner hem, hxL em hem, St.nonAdjB hem, St.nonAdjR hem⟩
    ⟨St.free hF3 hep, St.noCorner hep, hxL ep hep, St.nonAdjB hep, St.nonAdjR hep⟩ ?_ hNF ?_
  · intro e he h1 h2
    rcases fan_or e he with he' | he'
    · exact Or.inl (fanInert _ he')
    · exact Or.inr (St.outStrand hF3 he' (hend e he' h1 h2 0 (Or.inl rfl)) (hend e he' h1 h2 1 (Or.inr rfl))
        (hxL e he'))
  · intro e he h1 h2 r h0 h1' hp
    have hY : cp α β a b c e r = ch α β a b c em.2 := ch_of_prj hp
    rcases fan_or e he with he' | he'
    · exact hTo e he' r h0 h1' (hY ▸ hY0o)
    · exact noMeet e he' r h0 h1' hY

end fan

end Lean42
