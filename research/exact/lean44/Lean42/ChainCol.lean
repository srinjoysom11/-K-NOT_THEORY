/-
  Lean42.ChainCol -- the colouring count along a chain of moves.

  First the collinear Delta-move: if `c` lies on the line `ab`, the simple polygon `a c b R` forces `c` strictly
  between `a` and `b`, and the move is a bisection of the edge `(a, b)` (`merge_bis`, read backwards).
-/
import Lean42.FanDelta
import Lean42.TripleIII

set_option autoImplicit false

namespace Lean42

/-- the 3D points `a, b, c` are collinear: `(b - a) × (c - a) = 0` -/
def Coll (a b c : Pt) : Prop := cr0 (b - a) (c - a) = 0 ∧ cr1 (b - a) (c - a) = 0 ∧ cr2 (b - a) (c - a) = 0

/-- a point on the line through `a ≠ b` is `lerp3 a b μ` -/
theorem coll_lerp {a b c : Pt} (hab : a ≠ b) (h : Coll a b c) : ∃ μ : ℚ, c = lerp3 a b μ := by
  obtain ⟨i, hi⟩ := exists_coord_ne hab
  have hd : b i - a i ≠ 0 := sub_ne_zero.2 (Ne.symm hi)
  refine ⟨(c i - a i) / (b i - a i), ?_⟩
  obtain ⟨h0, h1, h2⟩ := h
  simp only [cr0, cr1, cr2, Pi.sub_apply] at h0 h1 h2
  funext j
  rw [lerp3_apply]
  field_simp
  fin_cases i <;> fin_cases j <;> simp at hd ⊢ <;> first
    | ring1 | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1
    | linear_combination h2 | linear_combination -h2

section coll
variable {α β : ℚ} {a b c : Pt} {R : List Pt}

/-- in a simple polygon `a c b R` with `c` on the line `ab`, the point `c` lies strictly between `a` and `b` -/
theorem coll_between (hQ : Simple (a :: c :: b :: R)) {μ : ℚ} (hc : c = lerp3 a b μ) : 0 < μ ∧ μ < 1 := by
  have hnd := hQ.2.1
  have hac : a ≠ c := fun h => by simp [h] at hnd
  have hcb : c ≠ b := fun h => by simp [h] at hnd
  have hab : a ≠ b := fun h => by simp [h] at hnd
  have m1 : (a, c) ∈ edges (a :: c :: b :: R) := by rw [edges_P']; simp
  have m2 : (c, b) ∈ edges (a :: c :: b :: R) := by rw [edges_P']; simp
  have hok := hQ.2.2 _ m1 _ m2 (fun h => hac (congrArg Prod.fst h))
  have hμ0 : μ ≠ 0 := fun h => hac (by rw [hc, h]; funext i; simp [lerp3_apply])
  have hμ1 : μ ≠ 1 := fun h => hcb (by rw [hc, h]; funext i; simp [lerp3_apply])
  refine ⟨?_, ?_⟩
  · by_contra h
    push_neg at h
    have hlt : μ < 0 := lt_of_le_of_ne h hμ0
    have hd : 0 < 1 - μ := by linarith
    -- `a` lies on the edge `(c, b)`
    have ha : a = lerp3 c b (-μ / (1 - μ)) := by
      rw [hc]; funext i; simp only [lerp3_apply]; field_simp; ring
    have hmem : a ∈ seg c b := by
      rw [ha]; exact lerp_mem _ _ _ (div_nonneg (by linarith) hd.le) ((div_le_one hd).2 (by linarith))
    rcases (hok a (lerp_mem a c 0 le_rfl zero_le_one |> fun h => by simpa [lerp3] using h) hmem).2 with h | h
    · exact hac h
    · exact hab h
  · by_contra h
    push_neg at h
    have hgt : 1 < μ := lt_of_le_of_ne h (Ne.symm hμ1)
    have hp : 0 < μ := by linarith
    -- `b` lies on the edge `(a, c)`
    have hb : b = lerp3 a c (1 / μ) := by
      rw [hc]; funext i; simp only [lerp3_apply]; field_simp; ring
    have hmem : b ∈ seg a c := by
      rw [hb]; exact lerp_mem _ _ _ (by positivity) ((div_le_one hp).2 hgt.le)
    rcases (hok b hmem (lerp_mem c b 1 zero_le_one le_rfl |> fun h => by simpa [lerp3] using h)).1 with h | h
    · exact hab h.symm
    · exact hcb h.symm

/-- **The collinear Delta-move** is a bisection of the edge `(a, b)`. -/
theorem delta_coll (hP : Simple (a :: b :: R)) (hQ : Simple (a :: c :: b :: R)) (hC : Coll a b c)
    (hG : Gen α β (edges (a :: b :: R))) (hG' : Gen α β (edges (a :: c :: b :: R))) :
    ColEq (gevs α β (edges (a :: b :: R))) (gevs α β (edges (a :: c :: b :: R))) := by
  have hnd := hQ.2.1
  have hab : a ≠ b := fun h => by simp [h] at hnd
  obtain ⟨μ, hc⟩ := coll_lerp hab hC
  obtain ⟨h0, h1⟩ := coll_between hQ hc
  have nP := edges_nodup' hP
  have nQ := edges_nodup' hQ
  rw [edges_P] at nP hG ⊢
  rw [edges_P'] at nQ hG' ⊢
  have hcE : ∀ e ∈ Ech a b R, e.2 ≠ c := by
    intro e he h
    have h2 := (chain_mem _ he).2
    rw [h] at h2
    have hnd' := (List.nodup_cons.1 hnd).2
    rcases List.mem_cons.1 h2 with h2 | h2
    · exact (List.nodup_cons.1 hnd').1 (by rw [h2]; exact List.mem_cons_self)
    · rcases List.mem_append.1 h2 with h2 | h2
      · exact (List.nodup_cons.1 hnd').1 (List.mem_cons_of_mem _ h2)
      · rw [List.mem_singleton] at h2
        exact (List.nodup_cons.1 hnd).1 (by rw [h2]; exact List.mem_cons_self)
  subst hc
  refine (merge_bis h0 h1 hab (Ech a b R) nP ?_ ?_ hG.pdist hG'.pdist ?_ ?_ ?_).symm
  · intro h
    rcases List.mem_cons.1 h with h | h
    · have := congrArg Prod.fst h
      simp only at this
      exact (List.nodup_cons.1 hnd).1 (by rw [this]; exact List.mem_cons_self)
    · exact (List.nodup_cons.1 (List.nodup_cons.1 nQ).2).1 h
  · intro h
    rcases List.mem_cons.1 h with h | h
    · have := congrArg Prod.snd h
      simp only at this
      exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 (by rw [this]; exact List.mem_cons_self)
    · exact (List.nodup_cons.1 nQ).1 (List.mem_cons_of_mem _ h)
  · intro e he
    exact gm_of_gen hG (List.mem_cons_of_mem _ he) List.mem_cons_self
      (fun h => (List.nodup_cons.1 nP).1 (h ▸ he))
  · intro e he r hr0 hr1 hm
    have hm' : dpt α β e r = dpt α β (lerp3 a b μ, b) 0 := by
      rw [hm, dpt_eq_prj, dpt_eq_prj, lerp3_zero'']
    have hne : e ≠ (lerp3 a b μ, b) := fun h => (List.nodup_cons.1 (List.nodup_cons.1 nQ).2).1 (h ▸ he)
    rcases gm_of_gen hG' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
        (List.mem_cons_of_mem _ List.mem_cons_self) hne r 0 hr0 hr1 le_rfl zero_le_one hm' with
      ⟨-, -, -, h4, -⟩ | ⟨h5, -, -⟩ | ⟨-, -, h5⟩
    · exact lt_irrefl _ h4
    · exact hcE e he h5
    · norm_num at h5
  · intro e he x hx heq
    obtain ⟨-, -, y1, y2, y3, y4⟩ := xing_params α β e _ x hx
    have hp : dpt α β e x.s = dpt α β (a, b) x.t := xing_point α β e _ x hx
    rw [dpt_eq_prj, dpt_eq_prj] at hp
    have hPQ : lerp3 e.1 e.2 x.s = lerp3 a b x.t :=
      pt_eq_of_prj hp (by rw [lerp3_apply, lerp3_apply]; exact heq)
    have hne : (a, b) ≠ e := fun h => (List.nodup_cons.1 nP).1 (h ▸ he)
    have hok := hP.2.2 (a, b) (by rw [edges_P]; exact List.mem_cons_self) e
      (by rw [edges_P]; exact List.mem_cons_of_mem _ he) hne _ (lerp_mem _ _ _ y3.le y4.le)
      (by rw [← hPQ]; exact lerp_mem _ _ _ y1.le y2.le)
    have hn := lerp_ne_ends hab y3 y4
    rcases hok.1 with h | h
    · exact hn.1 h
    · exact hn.2 h

end coll

end Lean42
