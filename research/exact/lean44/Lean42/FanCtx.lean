/-
  Lean42.FanCtx -- the global data of the fan construction (ideation/FAN_PLAN.md) and the facts derived from it.

  This file: triangles in space.  A point of a triangle with non-degenerate drawing has non-negative barycentric
  coordinates (`indrawn_of_mem_tri`); a triangle with corners in `T` lies in `T` (`tri_sub`); hence an edge that meets
  `T` only in `a` or `b` is free for every fan triangle that does not contain `a` and `b` in its drawing
  (`free_of_corners`).
-/
import Lean42.FanGeo
import Lean42.Meet

set_option autoImplicit false

namespace Lean42

section tris
variable {α β : ℚ}

theorem indrawn_of_mem_tri {a b c x : Pt} (hO : Odet α β a b c ≠ 0) (hx : x ∈ tri a b c) : InDrawn α β a b c x := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := mem_tri.1 hx
  have hp : prj α β (a + u • (b - a) + v • (c - a)) =
      ((prj α β a).1 + u * ((prj α β b).1 - (prj α β a).1) + v * ((prj α β c).1 - (prj α β a).1),
       (prj α β a).2 + u * ((prj α β b).2 - (prj α β a).2) + v * ((prj α β c).2 - (prj α β a).2)) := by
    simp only [prj, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ext <;> simp <;> ring
  have hlb : lb α β a b c (a + u • (b - a) + v • (c - a)) = u := by
    unfold lb; rw [hp, div_eq_iff hO]; simp only [Odet, det2]; ring
  have hlc : lc α β a b c (a + u • (b - a) + v • (c - a)) = v := by
    unfold lc; rw [hp, div_eq_iff hO]; simp only [Odet, det2]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold la; rw [hlb, hlc]; linarith
  · rw [hlb]; exact hu
  · rw [hlc]; exact hv

theorem tri_sub {a b c a' b' c' : Pt} (ha : a' ∈ tri a b c) (hb : b' ∈ tri a b c) (hc : c' ∈ tri a b c) :
    tri a' b' c' ⊆ tri a b c := by
  unfold tri
  apply convexHull_min _ (convex_convexHull ℚ _)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

theorem lerp3_mem_tri_ab {a b c : Pt} (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : lerp3 a b t ∈ tri a b c :=
  mem_tri.2 ⟨t, 0, h0, le_rfl, by linarith, by unfold lerp3; simp⟩

theorem lerp3_mem_tri_ac {a b c : Pt} (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : lerp3 a c t ∈ tri a b c :=
  mem_tri.2 ⟨0, t, le_rfl, h0, by linarith, by unfold lerp3; simp⟩

theorem lerp3_mem_tri_cb {a b c : Pt} (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : lerp3 c b t ∈ tri a b c :=
  mem_tri.2 ⟨t, 1 - t, h0, by linarith, by linarith, by
    unfold lerp3; ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring⟩

theorem a_mem_tri {a b c : Pt} : a ∈ tri a b c := mem_tri.2 ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩

/-- **Freeness for a fan triangle.**  If every point of the edge `(u, v)` in `T` is `a` or `b`, and the drawings of `a`
    and `b` are strictly outside the fan triangle `t ⊆ T`, then the edge is free for `t`. -/
theorem free_of_corners {a b c z bs z' : Pt} (u v : Pt) (hOt : Odet α β z bs z' ≠ 0) (hsub : tri z bs z' ⊆ tri a b c)
    (hfree : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 u v t ∈ tri a b c → lerp3 u v t = a ∨ lerp3 u v t = b)
    (ha : ∃ k : Fin 3, cd α β z bs z' k a < 0) (hb : ∃ k : Fin 3, cd α β z bs z' k b < 0) :
    Free α β z bs z' u v := by
  apply free_of_notin hOt
  intro t h0 h1 hin
  have hd := indrawn_of_mem_tri hOt hin
  rcases hfree t h0 h1 (hsub hin) with he | he <;> rw [he] at hd
  · obtain ⟨k, hk⟩ := ha
    obtain ⟨d1, d2, d3⟩ := hd
    fin_cases k <;> simp [cd] at hk <;> linarith
  · obtain ⟨k, hk⟩ := hb
    obtain ⟨d1, d2, d3⟩ := hd
    fin_cases k <;> simp [cd] at hk <;> linarith

end tris

/-! ### Genericity: meetings of drawn edges -/

section genmeet
variable {α β : ℚ}

/-- **Meetings in a generic edge list**: two different edges whose drawings meet do so at a crossing (non-adjacent,
    interior to both, found by `xing`) or at the drawing of their common vertex. -/
theorem gen_meet {L : List Edge} (hG : Gen α β L) {e f : Edge} (he : e ∈ L) (hf : f ∈ L) (hne : e ≠ f)
    (r t : ℚ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hm : dpt α β e r = dpt α β f t) :
    (nonAdj e f = true ∧ ∃ x : Xing, xing α β e f = some x ∧ x.s = r ∧ x.t = t) ∨
    (e.2 = f.1 ∧ r = 1 ∧ t = 0) ∨ (f.2 = e.1 ∧ r = 0 ∧ t = 1) := by
  by_cases hn : nonAdj e f = true
  · obtain ⟨h1, h2, h3, h4, hd⟩ := hG.nonadj e he f hf hn r t hr0 hr1 ht0 ht1 hm
    exact Or.inl ⟨hn, xing_of_meet α β e f hd r t ⟨h1, h2⟩ ⟨h3, h4⟩ hm⟩
  · have hn' : ¬ (e ≠ f ∧ e.2 ≠ f.1 ∧ f.2 ≠ e.1) := by simpa [nonAdj] using hn
    by_cases h21 : e.2 = f.1
    · exact Or.inr (Or.inl ⟨h21, hG.adj e he f hf h21 hne r t hr0 hr1 ht0 ht1 hm⟩)
    · have h12 : f.2 = e.1 := by
        by_contra h; exact hn' ⟨hne, h21, h⟩
      obtain ⟨a1, a2⟩ := hG.adj f hf e he h12 (Ne.symm hne) t r ht0 ht1 hr0 hr1 hm.symm
      exact Or.inr (Or.inr ⟨h12, a2, a1⟩)

end genmeet

end Lean42
