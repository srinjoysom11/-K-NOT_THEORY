/-
  Lean42.RegBridge -- a successful `Len52.diagram` gives the regularity of the polygon of the word.

  The fields of `Reg` (see `GenDef.lean`) are proved one at a time.  Each one uses a check that
  `Len52.diagram` makes before it returns `some`:
  * `GVert`: the loop over the edges `i` rejects a zero vector `r = p_{i+1} - p_i` (`adj_free`);
  * `GAdj`: the same loop rejects a fold back: `cross(r, q) = 0` with `dot(r, q) <= 0`, for consecutive edges.
-/
import Lean42.GenDef
import Lean42.Match

set_option autoImplicit false

namespace Lean42
open Len52

/-! ## Helpers -/

/-- an element of a list is an entry `getD` of the list -/
theorem exists_index_of_mem {α : Type} (l : List α) (d : α) {x : α} (hx : x ∈ l) :
    ∃ i, ∃ hi : i < l.length, l.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨i, hi, by rw [getD_of_lt _ _ _ hi]⟩

theorem edgeData_length (D : V3) (w : List ℕ) : (edgeData D w).length = (vset w).length := by
  unfold edgeData
  simp

/-- the data of edge `i` of `edgeData`, in terms of the vertices of the walk -/
theorem ed_getD (D : V3) (w : List ℕ) {i : ℕ} (hi : i < (vset w).length) :
    (edgeData D w).getD i d0 =
      (Len52.proj D ((vset w).getD i 0), Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0),
        Len52.height D ((vset w).getD i 0), Len52.height D ((vset w).getD ((i + 1) % (vset w).length) 0)) := by
  have hl : i < (edgeData D w).length := by rw [edgeData_length]; exact hi
  rw [getD_of_lt _ _ _ hl]
  unfold edgeData
  simp [getD_of_lt, hi]

/-- a successful diagram: no two consecutive edges fold back, and no edge is a point -/
theorem not_adjBad_of_diagram {D : V3} {w : List ℕ} {cs : List Crossing} (h : diagram D w = some cs)
    {i : ℕ} (hi : i < (edgeData D w).length) : ¬ adjBad (edgeData D w) i := by
  rw [diagram_eq] at h
  by_cases h1 : D.x = 0 ∨ D.y = 0 ∨ D.z = 0
  · rw [if_pos h1] at h; simp at h
  · rw [if_neg h1] at h
    by_cases h2 : ∃ a ∈ List.range (edgeData D w).length, adjBad (edgeData D w) a
    · rw [if_pos h2] at h; simp at h
    · intro hb; exact h2 ⟨i, List.mem_range.2 hi, hb⟩

/-- the two checks of the first loop of `Len52.diagram` at edge `i`, in terms of the vertices -/
theorem adj_free {D : V3} {w : List ℕ} {cs : List Crossing} (h : diagram D w = some cs) {i : ℕ}
    (hi : i < (vset w).length) :
    sub2 (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0)) (Len52.proj D ((vset w).getD i 0)) ≠ ⟨0, 0⟩ ∧
    ¬ (cross2 (sub2 (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0)) (Len52.proj D ((vset w).getD i 0)))
          (sub2 (Len52.proj D ((vset w).getD (((i + 1) % (vset w).length + 1) % (vset w).length) 0))
            (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0))) = 0 ∧
        dot2 (sub2 (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0)) (Len52.proj D ((vset w).getD i 0)))
          (sub2 (Len52.proj D ((vset w).getD (((i + 1) % (vset w).length + 1) % (vset w).length) 0))
            (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0))) ≤ 0) := by
  have hi' : i < (edgeData D w).length := by rw [edgeData_length]; exact hi
  have hk : (i + 1) % (vset w).length < (vset w).length := Nat.mod_lt _ (by omega)
  have hn := not_adjBad_of_diagram h hi'
  unfold adjBad at hn
  rw [edgeData_length, ed_getD D w hi, ed_getD D w hk] at hn
  exact ⟨fun h' => hn (Or.inl h'), fun h' => hn (Or.inr h')⟩

/-- the drawn point of the parameter `s` on the edge from `a` to `b`, for the direction of `D` -/
theorem dpt_ptOf (D : V3) (hz : 0 < D.z) (a b : V3) (s : ℚ) :
    dpt (dA D.x D.z) (dA D.y D.z) (ptOf a, ptOf b) s =
      ((((Len52.proj D a).a : ℚ) + s * (((Len52.proj D b).a : ℚ) - ((Len52.proj D a).a : ℚ))) / (D.z : ℚ),
       (((Len52.proj D a).b : ℚ) + s * (((Len52.proj D b).b : ℚ) - ((Len52.proj D a).b : ℚ))) / (D.z : ℚ)) := by
  have hd : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [dpt, dl]
  rw [prj_ptOf D a hz, prj_ptOf D b hz]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

/-- the algebra of two consecutive edges: `r` is the first edge, `q` the second, and the point
    `A + s r` (on the first edge) equals `X + t q` (on the second, which starts at `X`) -/
theorem core_adj (r q : P2) (s t : ℚ) (hr : r ≠ ⟨0, 0⟩) (hq : q ≠ ⟨0, 0⟩)
    (hf : ¬ (cross2 r q = 0 ∧ dot2 r q ≤ 0)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (e1 : (s - 1) * (r.a : ℚ) = t * (q.a : ℚ)) (e2 : (s - 1) * (r.b : ℚ) = t * (q.b : ℚ)) :
    s = 1 ∧ t = 0 := by
  rcases r with ⟨r1, r2⟩
  rcases q with ⟨q1, q2⟩
  have hr' : r1 ≠ 0 ∨ r2 ≠ 0 := by
    by_contra hc; push_neg at hc; exact hr (by rw [hc.1, hc.2])
  have hq' : q1 ≠ 0 ∨ q2 ≠ 0 := by
    by_contra hc; push_neg at hc; exact hq (by rw [hc.1, hc.2])
  simp only [cross2, dot2] at hf
  by_cases hc : r1 * q2 - r2 * q1 = 0
  · have hd : 0 < r1 * q1 + r2 * q2 := by
      by_contra hn; exact hf ⟨hc, not_lt.1 hn⟩
    have hdq : (0 : ℚ) < (r1 : ℚ) * q1 + (r2 : ℚ) * q2 := by exact_mod_cast hd
    have hR : (0 : ℚ) < (r1 : ℚ) * r1 + (r2 : ℚ) * r2 := by
      rcases hr' with h | h
      · have hx : (r1 : ℚ) ≠ 0 := by exact_mod_cast h
        nlinarith [mul_self_pos.2 hx, mul_self_nonneg (r2 : ℚ)]
      · have hx : (r2 : ℚ) ≠ 0 := by exact_mod_cast h
        nlinarith [mul_self_pos.2 hx, mul_self_nonneg (r1 : ℚ)]
    have key : (s - 1) * ((r1 : ℚ) * r1 + (r2 : ℚ) * r2) = t * ((r1 : ℚ) * q1 + (r2 : ℚ) * q2) := by
      simp only at e1 e2
      linear_combination (r1 : ℚ) * e1 + (r2 : ℚ) * e2
    have hL : (s - 1) * ((r1 : ℚ) * r1 + (r2 : ℚ) * r2) ≤ 0 := by nlinarith
    have hT : 0 ≤ t * ((r1 : ℚ) * q1 + (r2 : ℚ) * q2) := mul_nonneg ht0 hdq.le
    have h0 : (s - 1) * ((r1 : ℚ) * r1 + (r2 : ℚ) * r2) = 0 := by linarith
    have h1 : t * ((r1 : ℚ) * q1 + (r2 : ℚ) * q2) = 0 := by linarith
    have hs : s = 1 := by
      rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · linarith
    have ht : t = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · linarith
    exact ⟨hs, ht⟩
  · have hcq : (r1 : ℚ) * q2 - r2 * q1 ≠ 0 := by exact_mod_cast hc
    have hs : s = 1 := by
      have h0 : (s - 1) * ((r1 : ℚ) * q2 - r2 * q1) = 0 := by
        simp only at e1 e2
        linear_combination (q2 : ℚ) * e1 - (q1 : ℚ) * e2
      rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · exact absurd h hcq
    have ht : t = 0 := by
      simp only at e1 e2
      have hs' : s - 1 = 0 := by linarith
      have h1 : t * (q1 : ℚ) = 0 := by linear_combination -e1 + (r1 : ℚ) * hs'
      have h2 : t * (q2 : ℚ) = 0 := by linear_combination -e2 + (r2 : ℚ) * hs'
      rcases hq' with h | h
      · have hx : (q1 : ℚ) ≠ 0 := by exact_mod_cast h
        exact (mul_eq_zero.1 h1).resolve_right hx
      · have hx : (q2 : ℚ) ≠ 0 := by exact_mod_cast h
        exact (mul_eq_zero.1 h2).resolve_right hx
    exact ⟨hs, ht⟩

/-! ## The fields `GVert` and `GAdj` -/

/-- **`GVert`: no edge of the polygon of a successful diagram is drawn as a point.** -/
theorem gvert_of_diagram {D : V3} {w : List ℕ} {cs : List Crossing} (hz : 0 < D.z)
    (h : diagram D w = some cs) : GVert (dA D.x D.z) (dA D.y D.z) (edges (wpoly w)) := by
  rw [← vset_ptOf]
  unfold GVert
  intro e he
  obtain ⟨i, hi, rfl⟩ := exists_index_of_mem _ (0, 0) he
  have hi' : i < (vset w).length := by rw [← length_edges_map (vset w)]; exact hi
  rw [edges_getD _ i hi']
  have hf := (adj_free h hi').1
  have hd : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [prj_ptOf D _ hz]
  intro heq
  apply hf
  simp only [Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  have h1' := (div_left_inj' hd).1 h1
  have h2' := (div_left_inj' hd).1 h2
  have h1'' : ((Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0)).a : ℚ) = ((Len52.proj D ((vset w).getD i 0)).a : ℚ) := h1'.symm
  have h2'' : ((Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0)).b : ℚ) = ((Len52.proj D ((vset w).getD i 0)).b : ℚ) := h2'.symm
  have h1''' : (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0)).a = (Len52.proj D ((vset w).getD i 0)).a := by
    exact_mod_cast h1''
  have h2''' : (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0)).b = (Len52.proj D ((vset w).getD i 0)).b := by
    exact_mod_cast h2''
  show sub2 _ _ = ⟨0, 0⟩
  unfold sub2
  rw [h1''', h2''', sub_self, sub_self]

/-- **`GAdj`: two consecutive edges of a successful diagram meet, in the drawing, only at their common
    vertex.** -/
theorem gadj_of_diagram {D : V3} {w : List ℕ} {cs : List Crossing} (hz : 0 < D.z)
    (hnd : (vset w).Nodup) (h : diagram D w = some cs) :
    GAdj (dA D.x D.z) (dA D.y D.z) (edges (wpoly w)) := by
  rw [← vset_ptOf]
  unfold GAdj
  intro e he e' he' hee _hne s t hs0 hs1 ht0 ht1 hmeet
  obtain ⟨i, hi, rfl⟩ := exists_index_of_mem _ (0, 0) he
  obtain ⟨j, hj, rfl⟩ := exists_index_of_mem _ (0, 0) he'
  have hi' : i < (vset w).length := by rw [← length_edges_map (vset w)]; exact hi
  have hj' : j < (vset w).length := by rw [← length_edges_map (vset w)]; exact hj
  have hn : 0 < (vset w).length := by omega
  rw [edges_getD _ i hi', edges_getD _ j hj'] at hee hmeet
  simp only at hee
  have hij : (i + 1) % (vset w).length = j := by
    have hmod : (i + 1) % (vset w).length < (vset w).length := Nat.mod_lt _ hn
    exact (getD_inj_iff _ hnd hmod hj').1 (ptOf_inj hee)
  subst hij
  have hd : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [dpt_ptOf D hz, dpt_ptOf D hz] at hmeet
  simp only [Prod.mk.injEq] at hmeet
  obtain ⟨m1, m2⟩ := hmeet
  have m1' := (div_left_inj' hd).1 m1
  have m2' := (div_left_inj' hd).1 m2
  have hmod : (i + 1) % (vset w).length < (vset w).length := Nat.mod_lt _ hn
  have hA := adj_free h hi'
  have hB := adj_free h hmod
  have hfin := core_adj (sub2 (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0)) (Len52.proj D ((vset w).getD i 0)))
    (sub2 (Len52.proj D ((vset w).getD (((i + 1) % (vset w).length + 1) % (vset w).length) 0))
      (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0)))
    s t hA.1 hB.1 hA.2 hs0 hs1 ht0
    (by simp only [sub2]; push_cast; linear_combination m1')
    (by simp only [sub2]; push_cast; linear_combination m2')
  exact hfin

/-! ## Meeting of two drawn segments -/

/-- the drawn segments from `p1` to `p2` and from `q1` to `q2` (integer endpoints, the drawing is
    the plane `Z^2`) meet at parameter `s` on the first and `t` on the second -/
def Meet (p1 p2 q1 q2 : P2) (s t : ℚ) : Prop :=
  (p1.a : ℚ) + s * ((p2.a : ℚ) - p1.a) = (q1.a : ℚ) + t * ((q2.a : ℚ) - q1.a) ∧
  (p1.b : ℚ) + s * ((p2.b : ℚ) - p1.b) = (q1.b : ℚ) + t * ((q2.b : ℚ) - q1.b)

theorem meet_s_identity {p1 p2 q1 q2 : P2} {s t : ℚ} (hM : Meet p1 p2 q1 q2 s t) :
    s * (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) = (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) := by
  unfold Meet at hM
  obtain ⟨hx, hy⟩ := hM
  simp only [cross2, sub2]
  push_cast
  linear_combination ((q2.b : ℚ) - q1.b) * hx - ((q2.a : ℚ) - q1.a) * hy

theorem meet_t_identity {p1 p2 q1 q2 : P2} {s t : ℚ} (hM : Meet p1 p2 q1 q2 s t) :
    t * (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) = (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) := by
  unfold Meet at hM
  obtain ⟨hx, hy⟩ := hM
  simp only [cross2, sub2]
  push_cast
  linear_combination ((p2.b : ℚ) - p1.b) * hx - ((p2.a : ℚ) - p1.a) * hy

theorem meet_dot {p1 p2 q1 q2 : P2} {s t : ℚ} (hM : Meet p1 p2 q1 q2 s t) :
    s * (dot2 (sub2 p2 p1) (sub2 p2 p1) : ℚ) =
      (1 - t) * (dot2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) + t * (dot2 (sub2 q2 p1) (sub2 p2 p1) : ℚ) := by
  unfold Meet at hM
  obtain ⟨hx, hy⟩ := hM
  simp only [dot2, sub2]
  push_cast
  linear_combination ((p2.a : ℚ) - p1.a) * hx + ((p2.b : ℚ) - p1.b) * hy

/-- **Uniqueness of the meeting parameters** when the drawings are not parallel: the parameters are the
    ratios that `examine` computes. -/
theorem meet_unique {p1 p2 q1 q2 : P2} {s t : ℚ} (hM : Meet p1 p2 q1 q2 s t)
    (hC : cross2 (sub2 p2 p1) (sub2 q2 q1) ≠ 0) :
    s = (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1)) ∧
      t = (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1)) := by
  have hC' : (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) ≠ 0 := by exact_mod_cast hC
  exact ⟨(eq_div_iff hC').2 (meet_s_identity hM), (eq_div_iff hC').2 (meet_t_identity hM)⟩

/-- parallel drawings (`cross(r, s') = 0`) with `cross(q_1 - p_1, r) != 0` do not meet -/
theorem noMeet_A {p1 p2 q1 q2 : P2} {s t : ℚ} (hM : Meet p1 p2 q1 q2 s t)
    (h0 : cross2 (sub2 p2 p1) (sub2 q2 q1) = 0) (h1 : cross2 (sub2 q1 p1) (sub2 p2 p1) ≠ 0) : False := by
  apply h1
  have hz : (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) = 0 := by
    rw [← meet_t_identity hM, h0]; simp
  exact_mod_cast hz

/-- the real-number core of the collinear case: the projections of the two edges onto the first edge
    are the numbers `T0`, `T1`, and a meeting point at `s`, `t` has projection `(1-t) T0 + t T1` -/
theorem meet_dot_real (s t T0 T1 RR : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hRR : 0 ≤ RR) (hd : s * RR = (1 - t) * T0 + t * T1)
    (h : max T0 T1 < 0 ∨ min T0 T1 > RR) : False := by
  rcases h with h | h
  · have a1 : T0 ≤ max T0 T1 := le_max_left _ _
    have a2 : T1 ≤ max T0 T1 := le_max_right _ _
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 a1), mul_nonneg ht0 (sub_nonneg.2 a2),
      mul_nonneg hs0 hRR]
  · have m1 : min T0 T1 ≤ T0 := min_le_left _ _
    have m2 : min T0 T1 ≤ T1 := min_le_right _ _
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 m1), mul_nonneg ht0 (sub_nonneg.2 m2),
      mul_nonneg (sub_nonneg.2 hs1) hRR]

/-- collinear drawings: the meeting point lies in the projection interval of the two edges -/
theorem noMeet_B {p1 p2 q1 q2 : P2} {s t : ℚ} (hM : Meet p1 p2 q1 q2 s t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : max (dot2 (sub2 q1 p1) (sub2 p2 p1)) (dot2 (sub2 q2 p1) (sub2 p2 p1)) < 0 ∨
      min (dot2 (sub2 q1 p1) (sub2 p2 p1)) (dot2 (sub2 q2 p1) (sub2 p2 p1)) > dot2 (sub2 p2 p1) (sub2 p2 p1)) :
    False := by
  have hd := meet_dot hM
  have hRR : (0 : ℚ) ≤ (dot2 (sub2 p2 p1) (sub2 p2 p1) : ℚ) := by
    have : (0 : ℤ) ≤ dot2 (sub2 p2 p1) (sub2 p2 p1) := by
      simp only [dot2, sub2]
      nlinarith [mul_self_nonneg (p2.a - p1.a), mul_self_nonneg (p2.b - p1.b)]
    exact_mod_cast this
  exact meet_dot_real s t _ _ _ hs0 hs1 ht0 ht1 hRR hd (by exact_mod_cast h)

/-- the integer ratios: if `s D = X` and `t D = Y` with `s, t` in `[0, 1]`, then `X sg` and `Y sg` lie in
    `[0, D sg]` when `D sg > 0` -/
theorem range_of_meet (X D sg : ℤ) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hX : s * (D : ℚ) = (X : ℚ))
    (hpos : 0 < D * sg) : 0 ≤ X * sg ∧ X * sg ≤ D * sg := by
  have hp : (0 : ℚ) < ((D * sg : ℤ) : ℚ) := by exact_mod_cast hpos
  have h1 : ((X * sg : ℤ) : ℚ) = s * ((D * sg : ℤ) : ℚ) := by
    push_cast
    rw [← hX]
    ring
  constructor
  · have : (0 : ℚ) ≤ ((X * sg : ℤ) : ℚ) := by rw [h1]; exact mul_nonneg hs0 hp.le
    exact_mod_cast this
  · have : ((X * sg : ℤ) : ℚ) ≤ ((D * sg : ℤ) : ℚ) := by
      rw [h1]; nlinarith [mul_nonneg (sub_nonneg.2 hs1) hp.le]
    exact_mod_cast this

/-- a meeting of the two drawings with parameters in `[0, 1]` makes the `examine` numbers lie in range -/
theorem noMeet_range {p1 p2 q1 q2 : P2} {s t : ℚ} (hM : Meet p1 p2 q1 q2 s t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {X Y D sg : ℤ} (hX : s * (D : ℚ) = (X : ℚ)) (hY : t * (D : ℚ) = (Y : ℚ))
    (hout : X * sg < 0 ∨ X * sg > D * sg ∨ Y * sg < 0 ∨ Y * sg > D * sg) (hpos : 0 < D * sg) : False := by
  obtain ⟨a1, a2⟩ := range_of_meet X D sg s hs0 hs1 hX hpos
  obtain ⟨b1, b2⟩ := range_of_meet Y D sg t ht0 ht1 hY hpos
  omega

/-- **If `examine` returns `none`, the two drawn segments do not meet at parameters in `[0, 1]`.** -/
theorem examine_none_no_meet {i j : ℕ} {p1 p2 q1 q2 : P2} {h1 h2 g1 g2 : Int}
    (hn : examine i j p1 p2 q1 q2 h1 h2 g1 g2 = PairRes.none) {s t : ℚ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hM : Meet p1 p2 q1 q2 s t) : False := by
  unfold examine at hn
  simp only at hn
  split_ifs at hn with h0 h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | exact noMeet_A hM ‹_› ‹_›
    | exact noMeet_B hM hs0 hs1 ht0 ht1 ‹_›
    | exact noMeet_range hM hs0 hs1 ht0 ht1 (meet_s_identity hM) (meet_t_identity hM) ‹_› (by omega)
    | cases hn

/-- **If `examine` does not return `bad` and the drawings meet at parameters in `[0, 1]`, then they cross
    at the ratios `tn / den`, `un / den` of `examine`, with `0 < tn < den`, `0 < un < den`, the two heights
    at the crossing are different, and the determinant is non-zero.** -/
theorem examine_meet {i j : ℕ} {p1 p2 q1 q2 : P2} {h1 h2 g1 g2 : Int}
    (hne : examine i j p1 p2 q1 q2 h1 h2 g1 g2 ≠ PairRes.bad) {s t : ℚ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hM : Meet p1 p2 q1 q2 s t) :
    ∃ tn un den : ℤ, 0 < den ∧ 0 < tn ∧ tn < den ∧ 0 < un ∧ un < den ∧ s = (tn : ℚ) / den ∧
      t = (un : ℚ) / den ∧ cross2 (sub2 p2 p1) (sub2 q2 q1) ≠ 0 ∧
      h1 * den + tn * (h2 - h1) ≠ g1 * den + un * (g2 - g1) := by
  rcases hx : examine i j p1 p2 q1 q2 h1 h2 g1 g2 with _ | c | _
  · exact (examine_none_no_meet hx hs0 hs1 ht0 ht1 hM).elim
  · obtain ⟨tn, un, den, hden, h0tn, htn, h0un, hun, hA, hB, -, -, -, hcases, hC⟩ := examine_crossing hx
    obtain ⟨hs', ht'⟩ := meet_unique hM hC
    refine ⟨tn, un, den, hden, h0tn, htn, h0un, hun, ?_, ?_, hC, ?_⟩
    · rw [hA]; exact hs'
    · rw [hB]; exact ht'
    · rcases hcases with ⟨-, -, hlt⟩ | ⟨-, -, hlt⟩
      · exact ne_of_lt hlt
      · exact ne_of_gt hlt
  · exact (hne hx).elim

/-- **Two drawn points of two edges with the same drawing at parameters `s`, `t` have different heights
    (`zpt`) when the integer heights at the crossing differ.** -/
theorem zpt_ne_of_heights (D : V3) (u1 u2 w1 w2 : V3) (hz : 0 < D.z) {s t : ℚ}
    (hM : Meet (Len52.proj D u1) (Len52.proj D u2) (Len52.proj D w1) (Len52.proj D w2) s t)
    {tn un den : ℤ} (hden : 0 < den) (hs : s = (tn : ℚ) / den) (ht : t = (un : ℚ) / den)
    (hne : height D u1 * den + tn * (height D u2 - height D u1) ≠
      height D w1 * den + un * (height D w2 - height D w1)) :
    zpt (ptOf u1, ptOf u2) s ≠ zpt (ptOf w1, ptOf w2) t := by
  intro hzeq
  have hl : lerp (Len52.proj D u1) (Len52.proj D u2) s = lerp (Len52.proj D w1) (Len52.proj D w2) t := by
    unfold Meet at hM
    unfold lerp
    exact Prod.ext hM.1 hM.2
  have hh := height_diff D u1 u2 w1 w2 hz s t hl
  have hzu : (ptOf u1) 2 = (u1.z : ℚ) := by simp [ptOf]
  have hzu2 : (ptOf u2) 2 = (u2.z : ℚ) := by simp [ptOf]
  have hzw : (ptOf w1) 2 = (w1.z : ℚ) := by simp [ptOf]
  have hzw2 : (ptOf w2) 2 = (w2.z : ℚ) := by simp [ptOf]
  unfold zpt at hzeq
  dsimp only at hzeq
  rw [hzu, hzu2, hzw, hzw2] at hzeq
  have hz0 : ((u1.z : ℚ) + s * ((u2.z : ℚ) - u1.z)) - ((w1.z : ℚ) + t * ((w2.z : ℚ) - w1.z)) = 0 := by
    linarith
  rw [hz0, mul_zero] at hh
  have hd : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  have e1 := height_terms D u1 u2 tn den hden
  have e2 := height_terms D w1 w2 un den hden
  rw [← hs] at e1
  rw [← ht] at e2
  have h3 : ((height D u1 * den + tn * (height D u2 - height D u1) : ℤ) : ℚ) / den =
      ((height D w1 * den + un * (height D w2 - height D w1) : ℤ) : ℚ) / den := by
    rw [e1, e2]
    linarith
  have h4 := (div_left_inj' hd).1 h3
  exact hne (by exact_mod_cast h4)

/-- **The drawn pair of edges `i`, `j` (with `(i, j)` a pair checked by `Len52.diagram`) meets in the
    closed square only at a crossing with the properties of `Reg`.** -/
theorem pair_facts (D : V3) (w : List ℕ) (hz : 0 < D.z) {i j : ℕ} (hi : i < (vset w).length)
    (hj : j < (vset w).length) (hne : pr (edgeData D w) (i, j) ≠ PairRes.bad) {s t : ℚ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmeet : dpt (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD i (0, 0)) s =
      dpt (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD j (0, 0)) t) :
    0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
      (pd (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD i (0, 0))
        ((edges ((vset w).map ptOf)).getD j (0, 0))).2.2.1 ≠ 0 ∧
      zpt ((edges ((vset w).map ptOf)).getD i (0, 0)) s ≠
        zpt ((edges ((vset w).map ptOf)).getD j (0, 0)) t := by
  have hd : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have hi' : i < (vset w).length := hi
  rw [edges_getD _ i hi, edges_getD _ j hj] at hmeet ⊢
  rw [pr_examine D w i j hi hj] at hne
  have hM : Meet (Len52.proj D ((vset w).getD i 0)) (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0))
      (Len52.proj D ((vset w).getD j 0)) (Len52.proj D ((vset w).getD ((j + 1) % (vset w).length) 0)) s t := by
    rw [dpt_ptOf D hz, dpt_ptOf D hz] at hmeet
    simp only [Prod.mk.injEq] at hmeet
    obtain ⟨m1, m2⟩ := hmeet
    exact ⟨(div_left_inj' hd).1 m1, (div_left_inj' hd).1 m2⟩
  obtain ⟨tn, un, den, hden, h0tn, htn, h0un, hun, hs', ht', hC, hne'⟩ :=
    examine_meet hne hs0 hs1 ht0 ht1 hM
  have hdq : (0 : ℚ) < den := by exact_mod_cast hden
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs']; exact div_pos (by exact_mod_cast h0tn) hdq
  · rw [hs', div_lt_one hdq]; exact_mod_cast htn
  · rw [ht']; exact div_pos (by exact_mod_cast h0un) hdq
  · rw [ht', div_lt_one hdq]; exact_mod_cast hun
  · rw [pd_den D _ _ _ _ hz]
    exact div_ne_zero (by exact_mod_cast hC) (pow_ne_zero 2 hd)
  · exact zpt_ne_of_heights D _ _ _ _ hz hM hden hs' ht' hne'

/-- **`GNonAdj`: two non-adjacent edges of a successful diagram, if their drawings meet in the closed square
    of parameters, meet at a point interior to both and not parallel.** -/
theorem gnonadj_of_diagram {D : V3} {w : List ℕ} {cs : List Crossing} (hz : 0 < D.z)
    (hnd : (vset w).Nodup) (h : diagram D w = some cs) :
    GNonAdj (dA D.x D.z) (dA D.y D.z) (edges (wpoly w)) := by
  rw [← vset_ptOf]
  unfold GNonAdj
  intro e he e' he' hadj s t hs0 hs1 ht0 ht1 hmeet
  obtain ⟨i, hi, rfl⟩ := exists_index_of_mem _ (0, 0) he
  obtain ⟨j, hj, rfl⟩ := exists_index_of_mem _ (0, 0) he'
  have hi' : i < (vset w).length := by rw [← length_edges_map (vset w)]; exact hi
  have hj' : j < (vset w).length := by rw [← length_edges_map (vset w)]; exact hj
  have hbad := (cs_facts hz h).2
  rw [edgeData_length] at hbad
  rcases nonAdj_pair hnd hi' hj' hadj with ⟨_, hmem⟩ | ⟨_, hmem⟩
  · obtain ⟨h1, h2, h3, h4, h5, _⟩ := pair_facts D w hz hi' hj' (hbad _ hmem) hs0 hs1 ht0 ht1 hmeet
    exact ⟨h1, h2, h3, h4, h5⟩
  · obtain ⟨h1, h2, h3, h4, h5, _⟩ := pair_facts D w hz hj' hi' (hbad _ hmem) ht0 ht1 hs0 hs1 hmeet.symm
    refine ⟨h3, h4, h1, h2, ?_⟩
    intro hc
    apply h5
    rw [pd_den_swap, hc, neg_zero]

/-- **`Reg.hgt`: at a crossing of a successful diagram the two heights differ.** -/
theorem hgt_of_diagram {D : V3} {w : List ℕ} {cs : List Crossing} (hz : 0 < D.z)
    (hnd : (vset w).Nodup) (h : diagram D w = some cs) :
    ∀ e ∈ edges (wpoly w), ∀ e' ∈ edges (wpoly w), nonAdj e e' = true → ∀ s t : ℚ, 0 < s → s < 1 →
      0 < t → t < 1 → dpt (dA D.x D.z) (dA D.y D.z) e s = dpt (dA D.x D.z) (dA D.y D.z) e' t →
      zpt e s ≠ zpt e' t := by
  rw [← vset_ptOf]
  intro e he e' he' hadj s t hs0 hs1 ht0 ht1 hmeet
  obtain ⟨i, hi, rfl⟩ := exists_index_of_mem _ (0, 0) he
  obtain ⟨j, hj, rfl⟩ := exists_index_of_mem _ (0, 0) he'
  have hi' : i < (vset w).length := by rw [← length_edges_map (vset w)]; exact hi
  have hj' : j < (vset w).length := by rw [← length_edges_map (vset w)]; exact hj
  have hbad := (cs_facts hz h).2
  rw [edgeData_length] at hbad
  rcases nonAdj_pair hnd hi' hj' hadj with ⟨_, hmem⟩ | ⟨_, hmem⟩
  · exact (pair_facts D w hz hi' hj' (hbad _ hmem) hs0.le hs1.le ht0.le ht1.le hmeet).2.2.2.2.2
  · exact fun hc => (pair_facts D w hz hj' hi' (hbad _ hmem) ht0.le ht1.le hs0.le hs1.le hmeet.symm).2.2.2.2.2
      hc.symm

/-! ## `ParDistinct`: the events on one edge have different parameters -/

/-- the keys of all events of a successful diagram are distinct (they are a permutation of the keys of the
    passages, which are distinct by `DistinctPos`) -/
theorem uu_keys_nodup {D : V3} {w : List ℕ} {cs : List Crossing} (hz : 0 < D.z)
    (hnd : (vset w).Nodup) (h : diagram D w = some cs) :
    ((Uu (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))).map Prod.fst).Nodup :=
  ((uu_perm_vv hz hnd h).map Prod.fst).nodup_iff.2 (vv_keys_nodup _ (distinctPos_of_diagram h))

theorem map_filterMap_eq {α β γ : Type} (g : β → γ) (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).map g = l.filterMap (fun x => (f x).map g)
  | [] => rfl
  | x :: l => by
    cases hf : f x <;> simp [List.filterMap_cons, hf, map_filterMap_eq g f l]

/-- the events on edge `i` have distinct parameters, because the keys of all events are distinct -/
theorem evOn_fst_nodup (a b : ℚ) (es : List Edge) {i : ℕ} (hi : i < es.length)
    (hkeys : ((Uu a b es).map Prod.fst).Nodup) : ((evOn a b es (es.getD i (0, 0))).map Prod.fst).Nodup := by
  have hsplit : (Uu a b es).map Prod.fst = (List.range es.length).flatMap
      (fun i' => ((List.range es.length).filterMap (fun j => entryK a b es i' j)).map Prod.fst) := by
    unfold Uu
    rw [List.map_flatMap]
  rw [hsplit] at hkeys
  have hb := (List.nodup_flatMap.1 hkeys).1 i (List.mem_range.2 hi)
  have hkey : ((List.range es.length).filterMap (fun j => entryK a b es i j)).map Prod.fst =
      ((evOn a b es (es.getD i (0, 0))).map Prod.fst).map (keyI i) := by
    rw [evOn_index, map_filterMap_eq Prod.fst (fun j => entryK a b es i j)]
    conv_rhs => rw [map_filterMap_eq Prod.fst, map_filterMap_eq (keyI i)]
    congr 1
    funext x
    unfold entryK
    split_ifs <;> simp [Option.map_map, Function.comp_def]
  rw [hkey] at hb
  exact List.Nodup.of_map (keyI i) hb

/-- **`ParDistinct` of a successful diagram.** -/
theorem pardistinct_of_diagram {D : V3} {w : List ℕ} {cs : List Crossing} (hz : 0 < D.z)
    (hnd : (vset w).Nodup) (h : diagram D w = some cs) :
    ParDistinct (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf)) := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := exists_index_of_mem _ (0, 0) he
  exact evOn_fst_nodup _ _ _ hi (uu_keys_nodup hz hnd h)

/-! ## The genericity and regularity of the polygon of a successful diagram -/

theorem gen_of_diagram {D : V3} {w : List ℕ} {cs : List Crossing} (hz : 0 < D.z)
    (hnd : (vset w).Nodup) (h : diagram D w = some cs) :
    Gen (dA D.x D.z) (dA D.y D.z) (edges (wpoly w)) :=
  ⟨gvert_of_diagram hz h, gnonadj_of_diagram hz hnd h, gadj_of_diagram hz hnd h, by
    rw [← vset_ptOf]; exact pardistinct_of_diagram hz hnd h⟩

/-- **The polygon of a successful diagram is regular at the rational direction `(dA D.x D.z, dA D.y D.z)`.** -/
theorem reg_of_diagram {D : V3} {w : List ℕ} {cs : List Crossing} (hz : 0 < D.z)
    (hpoly : Len52.IsPolygon w) (h : diagram D w = some cs) :
    Reg (dA D.x D.z) (dA D.y D.z) (edges (wpoly w)) :=
  ⟨gen_of_diagram hz hpoly.2.2.2 h, hgt_of_diagram hz hpoly.2.2.2 h⟩

end Lean42
