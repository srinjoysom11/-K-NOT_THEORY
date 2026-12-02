/-
  Lean42.FanChoice -- the choice of the pivot parameter `s` of the fan (see Lean42.FanRay).

  `crit_finite`: the critical chart points (`Crit`) lie in one explicit finite list `critPts`.
  `exists_fan`: a pivot `s` with `FanCtx` exists.

  The finite list is built from the meetings of two edges of `E` (by `gm_of_gen`, each meeting is a crossing,
  which `xing_of_meet` locates, or a common vertex) and from the meetings of `E` with the sides `ac` and `cb`.
-/
import Lean42.FanRay
import Mathlib.Order.Interval.Set.Infinite

set_option autoImplicit false

namespace Lean42

/-- the chart points `cp e x.s` of the crossings of the edges `e ∈ L` with the edges `f ∈ M` -/
def fcKx (α β : ℚ) (a b c : Pt) (L M : List Edge) : List (ℚ × ℚ) :=
  L.flatMap (fun e => M.filterMap (fun f => (xing α β e f).map (fun x => cp α β a b c e x.s)))

/-- the finite list of candidate critical points: `c`, the ends of the edges of `E`, the crossings of `E`,
and the points of `E` on the sides `ac` and `cb` -/
def critPts (α β : ℚ) (a b c : Pt) (R : List Pt) : List (ℚ × ℚ) :=
  [(0, 1)] ++ (Ech a b R).flatMap (fun e => [cp α β a b c e 0, cp α β a b c e 1]) ++
    fcKx α β a b c (Ech a b R) (Ech a b R) ++ fcKx α β a b c (Ech a b R) [(a, c)] ++
    fcKx α β a b c (Ech a b R) [(c, b)]

section fc
variable {α β : ℚ} {a b c : Pt} {R : List Pt}

theorem mem_fcKx {L M : List Edge} {e f : Edge} {x : Xing} (he : e ∈ L) (hf : f ∈ M)
    (hx : xing α β e f = some x) : cp α β a b c e x.s ∈ fcKx α β a b c L M := by
  unfold fcKx
  exact List.mem_flatMap.2 ⟨e, he, List.mem_filterMap.2 ⟨f, hf, by simp [hx]⟩⟩

theorem in_K2 {y : ℚ × ℚ} (h : y ∈ fcKx α β a b c (Ech a b R) (Ech a b R)) : y ∈ critPts α β a b c R := by
  unfold critPts
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem in_K3 {y : ℚ × ℚ} (h : y ∈ fcKx α β a b c (Ech a b R) [(a, c)]) : y ∈ critPts α β a b c R := by
  unfold critPts
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem in_K4 {y : ℚ × ℚ} (h : y ∈ fcKx α β a b c (Ech a b R) [(c, b)]) : y ∈ critPts α β a b c R := by
  unfold critPts
  exact List.mem_append_right _ h

/-- a point `cp e 0` or `cp e 1` of an edge of `E` -/
theorem mem_ends {e : Edge} (he : e ∈ Ech a b R) {y : ℚ × ℚ}
    (hy : y = cp α β a b c e 0 ∨ y = cp α β a b c e 1) : y ∈ critPts α β a b c R := by
  have h1 : y ∈ (Ech a b R).flatMap (fun e => [cp α β a b c e 0, cp α β a b c e 1]) := by
    refine List.mem_flatMap.2 ⟨e, he, ?_⟩
    rcases hy with rfl | rfl <;> simp
  unfold critPts
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1)))

/-- the drawn vertex `c` on the list of ends -/
theorem in_K0 {y : ℚ × ℚ} (h : y = (0, 1)) : y ∈ critPts α β a b c R := by
  unfold critPts
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  rw [h]; simp

/-- the meeting of two edges of `E`, or of an edge of `E` with a side, is a crossing or an end of the edge -/
theorem gm_pt (hO : Odet α β a b c ≠ 0) {e f : Edge} (hGM : GM α β e f) {r t : ℚ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hm : cp α β a b c e r = cp α β a b c f t) :
    (∃ x : Xing, xing α β e f = some x ∧ cp α β a b c e r = cp α β a b c e x.s) ∨
      cp α β a b c e r = cp α β a b c e 0 ∨ cp α β a b c e r = cp α β a b c e 1 := by
  rcases hGM r t hr0 hr1 ht0 ht1 ((dpt_iff_cp hO e f r t).2 hm) with
    ⟨-, h1, h2, h3, h4, hd⟩ | ⟨-, hr, -⟩ | ⟨-, hr, -⟩
  · obtain ⟨x, hx, hxs, -⟩ := xing_of_meet α β e f hd r t ⟨h1, h2⟩ ⟨h3, h4⟩ ((dpt_iff_cp hO e f r t).2 hm)
    exact Or.inl ⟨x, hx, by rw [hxs]⟩
  · exact Or.inr (Or.inr (by rw [hr]))
  · exact Or.inr (Or.inl (by rw [hr]))

/-- `c` is not a vertex of `E` -/
theorem ech_c_notin (hnd : (a :: c :: b :: R).Nodup) {e : Edge} (he : e ∈ Ech a b R) :
    e.1 ≠ c ∧ e.2 ≠ c := by
  have h1 : c ∉ b :: R := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
  have h2 : a ≠ c := fun h' => (List.nodup_cons.1 hnd).1 (by simp [h'])
  have hc : c ∉ b :: (R ++ [a]) := by
    intro hm
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    rcases hm with h3 | h3 | h3
    · exact h1 (by simp [h3])
    · exact h1 (by simp [h3])
    · exact h2 h3.symm
  have hm := chain_mem _ he
  exact ⟨fun h' => hc (h' ▸ hm.1), fun h' => hc (h' ▸ hm.2)⟩

theorem ndE_of (hnd : (a :: c :: b :: R).Nodup) : (b :: (R ++ [a])).Nodup := by
  have hs : (a :: b :: R).Sublist (a :: c :: b :: R) := List.Sublist.cons₂ a (List.sublist_cons_self c (b :: R))
  have h1 : (a :: b :: R).Nodup := hnd.sublist hs
  have hp : ((b :: R) ++ [a]).Perm (a :: b :: R) := List.perm_append_singleton a (b :: R)
  exact hp.nodup_iff.2 h1

/-- the edge `(a, b)` is not in `E` -/
theorem ab_notin_of (hnd : (a :: c :: b :: R).Nodup) : (a, b) ∉ Ech a b R := by
  intro h
  have hn := ndE_of hnd
  have h1 : a ∈ (b :: (R ++ [a])).dropLast := by
    rw [← chain_fst]; exact List.mem_map_of_mem (f := Prod.fst) h
  have hd : (b :: (R ++ [a])).dropLast = b :: R := by
    rw [show b :: (R ++ [a]) = (b :: R) ++ [a] from rfl, List.dropLast_concat]
  rw [hd] at h1
  rw [show b :: (R ++ [a]) = (b :: R) ++ [a] from rfl, List.nodup_append] at hn
  exact hn.2.2 a h1 a (by simp) rfl

/-- **Finiteness of the critical points.** Every critical point is in `critPts`. -/
theorem crit_mem (hO : Odet α β a b c ≠ 0) (hnd : (a :: c :: b :: R).Nodup)
    (hG' : Gen α β (edges (a :: c :: b :: R))) {Y : ℚ × ℚ} (hY : Crit α β a b c R Y) :
    Y ∈ critPts α β a b c R := by
  have hE : ∀ e ∈ Ech a b R, e ∈ edges (a :: c :: b :: R) := fun e he => by rw [edges_P']; simp [he]
  have hac : (a, c) ∈ edges (a :: c :: b :: R) := by rw [edges_P']; simp
  have hcb : (c, b) ∈ edges (a :: c :: b :: R) := by rw [edges_P']; simp
  rcases hY with rfl | ⟨-, e, he, f, hf, hef, r, t, hr0, hr1, ht0, ht1, hre, htf⟩ |
    ⟨hb, e, he, r, hr0, hr1, hre⟩
  · exact in_K0 rfl
  · -- two different edges of `E` meet at `Y`
    have hm : cp α β a b c e r = cp α β a b c f t := hre.trans htf.symm
    rcases gm_pt hO (gm_of_gen hG' (hE e he) (hE f hf) hef) hr0 hr1 ht0 ht1 hm with
      ⟨x, hx, hY'⟩ | h0 | h1
    · have hYx : Y = cp α β a b c e x.s := hre.symm.trans hY'
      rw [hYx]; exact in_K2 (mem_fcKx he hf hx)
    · exact mem_ends he (Or.inl (hre.symm.trans h0))
    · exact mem_ends he (Or.inr (hre.symm.trans h1))
  · -- `Y` lies on the side `ac` or `cb` of `P'`
    obtain ⟨-, ⟨hc1, hc2, hc3⟩, hside⟩ := hb
    have hne1 : e ≠ (a, c) := fun h => (ech_c_notin hnd he).2 (by simp [h])
    have hne2 : e ≠ (c, b) := fun h => (ech_c_notin hnd he).1 (by simp [h])
    rcases hside with h1 | h1
    · -- on `ac`: `Y = cp (a, c) Y.2`
      have hYac : cp α β a b c (a, c) Y.2 = Y := by
        show ch α β a b c (lerp3 a c Y.2) = Y
        rw [ch_ac hO]; ext <;> simp [h1]
      have hm : cp α β a b c e r = cp α β a b c (a, c) Y.2 := hre.trans hYac.symm
      rcases gm_pt hO (gm_of_gen hG' (hE e he) hac hne1) hr0 hr1 hc2 (by linarith) hm with
        ⟨x, hx, hY'⟩ | h0 | h1
      · have hYx : Y = cp α β a b c e x.s := hre.symm.trans hY'
        rw [hYx]; exact in_K3 (mem_fcKx he (List.mem_singleton_self _) hx)
      · exact mem_ends he (Or.inl (hre.symm.trans h0))
      · exact mem_ends he (Or.inr (hre.symm.trans h1))
    · -- on `cb`: `Y = cp (c, b) Y.1`
      have hYcb : cp α β a b c (c, b) Y.1 = Y := by
        show ch α β a b c (lerp3 c b Y.1) = Y
        rw [ch_cb hO]
        ext
        · simp
        · simp; linarith
      have hm : cp α β a b c e r = cp α β a b c (c, b) Y.1 := hre.trans hYcb.symm
      rcases gm_pt hO (gm_of_gen hG' (hE e he) hcb hne2) hr0 hr1 hc1 (by linarith) hm with
        ⟨x, hx, hY'⟩ | h0 | h1
      · have hYx : Y = cp α β a b c e x.s := hre.symm.trans hY'
        rw [hYx]; exact in_K4 (mem_fcKx he (List.mem_singleton_self _) hx)
      · exact mem_ends he (Or.inl (hre.symm.trans h0))
      · exact mem_ends he (Or.inr (hre.symm.trans h1))

theorem crit_finite (hO : Odet α β a b c ≠ 0) (hnd : (a :: c :: b :: R).Nodup)
    (hG' : Gen α β (edges (a :: c :: b :: R))) :
    ∃ Kp : List (ℚ × ℚ), ∀ Y, Crit α β a b c R Y → Y ∈ Kp :=
  ⟨critPts α β a b c R, fun _ hY => crit_mem hO hnd hG' hY⟩

end fc

/-! ### The pivot -/

/-- the values `t < 1` at which `E` may meet the drawn side `ab` (with `0` and the crossings with `ab`) -/
def abVals (α β : ℚ) (a b : Pt) (R : List Pt) : List ℚ :=
  (0 :: (Ech a b R).filterMap (fun e => (xing α β e (a, b)).map (fun x => x.t))).filter (fun t => decide (t < 1))

/-- the slopes `(s - Y.1) / Y'.2` pairs: `s` must avoid these values -/
def critSlopes (α β : ℚ) (a b c : Pt) (R : List Pt) : List ℚ :=
  (critPts α β a b c R).flatMap fun Y => (critPts α β a b c R).map fun Y' =>
    (Y.1 * Y'.2 - Y'.1 * Y.2) / (Y'.2 - Y.2)

theorem abVals_lt (α β : ℚ) (a b : Pt) (R : List Pt) : ∀ t ∈ abVals α β a b R, t < 1 :=
  fun _ ht => of_decide_eq_true (List.mem_filter.1 ht).2

theorem zero_mem_abVals (α β : ℚ) (a b : Pt) (R : List Pt) : (0 : ℚ) ∈ abVals α β a b R :=
  List.mem_filter.2 ⟨by simp, by norm_num⟩

theorem mem_abVals {α β : ℚ} {a b : Pt} {R : List Pt} {e : Edge} {x : Xing} (he : e ∈ Ech a b R)
    (hx : xing α β e (a, b) = some x) (ht : x.t < 1) : x.t ∈ abVals α β a b R :=
  List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨e, he, by simp [hx]⟩), by simpa using ht⟩

theorem mem_critSlopes {α β : ℚ} {a b c : Pt} {R : List Pt} {Y Y' : ℚ × ℚ} (hY : Y ∈ critPts α β a b c R)
    (hY' : Y' ∈ critPts α β a b c R) :
    (Y.1 * Y'.2 - Y'.1 * Y.2) / (Y'.2 - Y.2) ∈ critSlopes α β a b c R :=
  List.mem_flatMap.2 ⟨Y, hY, List.mem_map.2 ⟨Y', hY', rfl⟩⟩

/-- a finite list of rationals below `1` has an upper bound `u < 1` -/
theorem bound_lt_one : ∀ (L : List ℚ), (∀ t ∈ L, t < 1) → ∃ u : ℚ, u < 1 ∧ ∀ t ∈ L, t ≤ u
  | [], _ => ⟨0, by norm_num, by simp⟩
  | x :: L, h => by
    obtain ⟨u, hu, hL⟩ := bound_lt_one L (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨max u x, max_lt hu (h x (by simp)), ?_⟩
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact le_max_right _ _
    · exact (hL t ht).trans (le_max_left _ _)

/-- **Existence of the fan.** -/
theorem exists_fan {α β : ℚ} {a b c : Pt} {R : List Pt} (hO : Odet α β a b c ≠ 0)
    (hnd : (a :: c :: b :: R).Nodup) (hR : R ≠ []) (hG : Gen α β (edges (a :: b :: R)))
    (hG' : Gen α β (edges (a :: c :: b :: R))) : ∃ s, FanCtx α β a b c R s := by
  obtain ⟨u, hu1, hu⟩ := bound_lt_one (abVals α β a b R) (abVals_lt α β a b R)
  -- `s` lies in `(max u 0, 1)` and avoids the finitely many critical slopes
  obtain ⟨s, hs, hsn⟩ := Set.Infinite.exists_notMem_finset
    (Set.Ioo_infinite (max_lt hu1 one_pos : max u 0 < 1)) (critSlopes α β a b c R).toFinset
  have hsB : s ∉ critSlopes α β a b c R := fun h => hsn (List.mem_toFinset.2 h)
  have hs0 : 0 < s := lt_of_le_of_lt (le_max_right u 0) hs.1
  have hus : u < s := lt_of_le_of_lt (le_max_left u 0) hs.1
  have hab : ∀ e ∈ Ech a b R, ∀ r t : ℚ, 0 ≤ r → r ≤ 1 → cp α β a b c e r = (t, 0) → t < s ∨ 1 ≤ t := by
    intro e he r t hr0 hr1 hcp
    by_cases ht1 : 1 ≤ t
    · exact Or.inr ht1
    push_neg at ht1
    by_cases ht0 : t < 0
    · exact Or.inl (lt_trans ht0 hs0)
    push_neg at ht0
    left
    have hcab : cp α β a b c (a, b) t = (t, 0) := ch_ab hO t
    have hm : cp α β a b c e r = cp α β a b c (a, b) t := hcp.trans hcab.symm
    have hmd : dpt α β e r = dpt α β (a, b) t := (dpt_iff_cp hO e (a, b) r t).2 hm
    have hG1 : e ∈ edges (a :: b :: R) := by rw [edges_P]; simp [he]
    have hab1 : (a, b) ∈ edges (a :: b :: R) := by rw [edges_P]; simp
    have hne : e ≠ (a, b) := fun h => ab_notin_of hnd (by rw [← h]; exact he)
    rcases gm_of_gen hG hG1 hab1 hne r t hr0 hr1 ht0 ht1.le hmd with
      ⟨hn, h1, h2, h3, h4, hd⟩ | ⟨h1, hr, ht⟩ | ⟨h1, hr, ht⟩
    · obtain ⟨x, hx, -, hxt⟩ := xing_of_meet α β e (a, b) hd r t ⟨h1, h2⟩ ⟨h3, h4⟩ hmd
      have hmem : x.t ∈ abVals α β a b R := mem_abVals he hx (by rw [hxt]; exact ht1)
      have := hu x.t hmem
      rw [hxt] at this
      linarith
    · have := hu 0 (zero_mem_abVals α β a b R)
      linarith
    · linarith
  have hcrit : ∀ Y Y', Crit α β a b c R Y → Crit α β a b c R Y' →
      (s - Y.1) * Y'.2 = (s - Y'.1) * Y.2 → Y = Y' := by
    intro Y Y' hY hY' heq
    have hK := crit_mem hO hnd hG' hY
    have hK' := crit_mem hO hnd hG' hY'
    have hp := crit_pos α β a b c R hY
    by_cases h2 : Y.2 = Y'.2
    · rw [← h2] at heq
      have h3 : s - Y.1 = s - Y'.1 := mul_right_cancel₀ hp.ne' heq
      exact Prod.ext (by linarith) h2
    · exfalso
      have hne : Y'.2 - Y.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
      have hval : s = (Y.1 * Y'.2 - Y'.1 * Y.2) / (Y'.2 - Y.2) := by
        rw [eq_div_iff hne]; linear_combination heq
      exact hsB (by rw [hval]; exact mem_critSlopes hK hK')
  exact ⟨s, hO, hs0, hs.2, hnd, hR, hG, hG', hab, hcrit⟩

end Lean42
