/-
  Lean42.ListBridge -- the vertices, edges and drawn edges of a word, by index.  Step M2c-iii of TOPHYP_PLAN.md.

  For a polygon word `w` with vertices `vs = Len52.vset w` (n of them) the polygon of `PolyGauss` is
  `L = vs.map ptOf`, whose edge number i is `(L[i], L[(i+1) % n])`, and `Len52.edgeData D w` lists the drawn edges and
  the heights at the end points in the same order.  Two edges are adjacent (share an end point) iff their indices
  differ by one modulo n, when the vertices are distinct.
-/
import Lean42.PairBridge

namespace Lean42
open Len52

theorem ptOf_inj : Function.Injective ptOf := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [ptOf] at h0 h1 h2
  cases a; cases b
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
  simp only [V3.mk.injEq]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem getD_of_lt {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

variable (vs : List V3)

theorem length_edges_map (vs : List V3) : (edges (vs.map ptOf)).length = vs.length := by
  rw [edges_eq_zip]; simp

/-- edge number `i` of the polygon of `vs` -/
theorem edges_getD (i : ℕ) (hi : i < vs.length) :
    (edges (vs.map ptOf)).getD i (0, 0) = (ptOf (vs.getD i 0), ptOf (vs.getD ((i + 1) % vs.length) 0)) := by
  have hz := edges_eq_zip (vs.map ptOf)
  have hlt : i < (edges (vs.map ptOf)).length := by rw [length_edges_map]; exact hi
  have hr : (i + 1) % vs.length < vs.length := Nat.mod_lt _ (by omega)
  rw [getD_of_lt _ _ _ hlt]
  simp only [hz, List.getElem_zip, List.getElem_rotate, List.getElem_map]
  have e1 : vs.getD i 0 = vs[i] := getD_of_lt _ _ _ hi
  have e2 : vs.getD ((i + 1) % vs.length) 0 = vs[(i + 1) % vs.length] := getD_of_lt _ _ _ hr
  rw [e1, e2]
  simp

/-- the drawn edge number `i` of a word -/
theorem edgeData_getD (D : V3) (w : List ℕ) (i : ℕ) (hi : i < (vset w).length) :
    (edgeData D w).getD i d0 =
      (Len52.proj D ((vset w).getD i 0), Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0),
        height D ((vset w).getD i 0), height D ((vset w).getD ((i + 1) % (vset w).length) 0)) := by
  unfold edgeData
  simp only
  rw [getD_of_lt _ _ _ (by simpa using hi)]
  simp

theorem length_edgeData (D : V3) (w : List ℕ) : (edgeData D w).length = (vset w).length := by
  simp [edgeData]

/-- the test of the pair of edges `(i, j)` in `Len52.diagram` -/
theorem pr_examine (D : V3) (w : List ℕ) (i j : ℕ) (hi : i < (vset w).length) (hj : j < (vset w).length) :
    pr (edgeData D w) (i, j) =
      examine i j (Len52.proj D ((vset w).getD i 0)) (Len52.proj D ((vset w).getD ((i + 1) % (vset w).length) 0))
        (Len52.proj D ((vset w).getD j 0)) (Len52.proj D ((vset w).getD ((j + 1) % (vset w).length) 0))
        (height D ((vset w).getD i 0)) (height D ((vset w).getD ((i + 1) % (vset w).length) 0))
        (height D ((vset w).getD j 0)) (height D ((vset w).getD ((j + 1) % (vset w).length) 0)) := by
  unfold pr
  rw [edgeData_getD D w i hi, edgeData_getD D w j hj]

theorem getD_inj_iff (vs : List V3) (hnd : vs.Nodup) {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length) :
    vs.getD i 0 = vs.getD j 0 ↔ i = j := by
  rw [getD_of_lt _ _ _ hi, getD_of_lt _ _ _ hj]
  exact hnd.getElem_inj_iff

/-- two edges of the polygon of `vs` share no end point and are different, by index -/
theorem nonAdj_iff (vs : List V3) (hnd : vs.Nodup) {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length) :
    nonAdj ((edges (vs.map ptOf)).getD i (0, 0)) ((edges (vs.map ptOf)).getD j (0, 0)) = true ↔
      i ≠ j ∧ (i + 1) % vs.length ≠ j ∧ (j + 1) % vs.length ≠ i := by
  have hn : 0 < vs.length := by omega
  have hi' : (i + 1) % vs.length < vs.length := Nat.mod_lt _ hn
  have hj' : (j + 1) % vs.length < vs.length := Nat.mod_lt _ hn
  rw [edges_getD vs i hi, edges_getD vs j hj]
  unfold nonAdj
  simp only [decide_eq_true_eq, ne_eq, Prod.mk.injEq, ptOf_inj.eq_iff]
  rw [getD_inj_iff vs hnd hi hj, getD_inj_iff vs hnd hi' hj, getD_inj_iff vs hnd hj' hi,
    getD_inj_iff vs hnd hi' hj']
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => h1 (by simp [h]), fun h => ?_, fun h => ?_⟩
    · exact h2 h
    · exact h3 h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rintro ⟨h4, h5⟩
    exact h1 h4

/-- for `i < j`: the pair `(i, j)` is in `nonAdjPairs` iff the edges share no end point -/
theorem mem_nonAdjPairs_iff {n i j : ℕ} (hij : i < j) (hj : j < n) :
    (i, j) ∈ nonAdjPairs n ↔ (i + 1) % n ≠ j ∧ (j + 1) % n ≠ i := by
  unfold nonAdjPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨i', hi', j', ⟨hj', h1, h2, h3⟩, rfl, rfl⟩
    constructor
    · intro h
      rcases Nat.lt_or_ge (i' + 1) n with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h; exact h2 h.symm
      · have : i' + 1 = n := by omega
        rw [this, Nat.mod_self] at h; omega
    · intro h
      rcases Nat.lt_or_ge (j' + 1) n with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have : j' + 1 = n := by omega
        rw [this, Nat.mod_self] at h
        exact h3 ⟨h.symm, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨i, by omega, j, ⟨hj, hij, ?_, ?_⟩, rfl, rfl⟩
    · intro h; apply h1; rw [h]; exact Nat.mod_eq_of_lt (by omega)
    · rintro ⟨h3, h4⟩
      apply h2
      rw [h3, h4, show n - 1 + 1 = n by omega, Nat.mod_self]

/-! ## `gevs` by index -/

theorem list_eq_range_map {α : Type} (l : List α) (d : α) : l = (List.range l.length).map (fun i => l.getD i d) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [getD_of_lt _ _ _ (by simpa using h1)]

theorem flatMap_index {α β : Type} (l : List α) (d : α) (f : α → List β) :
    l.flatMap f = (List.range l.length).flatMap (fun i => f (l.getD i d)) := by
  conv_lhs => rw [list_eq_range_map l d]
  rw [List.flatMap_map]

theorem filterMap_index {α β : Type} (l : List α) (d : α) (f : α → Option β) :
    l.filterMap f = (List.range l.length).filterMap (fun i => f (l.getD i d)) := by
  conv_lhs => rw [list_eq_range_map l d]
  rw [List.filterMap_map]
  rfl

end Lean42
