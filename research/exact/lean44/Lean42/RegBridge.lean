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
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {X Y D sg : ℤ} (hpos : 0 < D * sg)
    (hout : X * sg < 0 ∨ X * sg > D * sg ∨ Y * sg < 0 ∨ Y * sg > D * sg)
    (hX : s * (D : ℚ) = (X : ℚ)) (hY : t * (D : ℚ) = (Y : ℚ)) : False := by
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
    | cases hn
    | exact noMeet_A hM ‹_› ‹_›
    | exact noMeet_B hM hs0 hs1 ht0 ht1 ‹_›
    | exact noMeet_range hM hs0 hs1 ht0 ht1 (by omega) ‹_› (meet_s_identity hM) (meet_t_identity hM)
