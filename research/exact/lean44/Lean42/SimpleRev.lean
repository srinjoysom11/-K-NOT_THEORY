import Lean42.Reverse

/-!
  Lean42.SimpleRev -- reversing a simple polygon gives a simple polygon.

  The edges of `L.reverse` are the edges of `L` with their ends swapped (`edges_reverse_rot`), and a
  segment does not depend on the order of its ends, so the pairwise condition `PairOK` carries over.
-/

set_option autoImplicit false

namespace Lean42

/-- A segment does not depend on the order of its two ends. -/
theorem seg_swap (a b : Pt) : seg a b = seg b a := by
  unfold seg
  rw [Set.pair_comm]

/-- An edge is an edge of the reversed polygon iff its flip is an edge of the polygon. -/
theorem mem_edges_reverse {L : List Pt} {e : Pt × Pt} :
    e ∈ edges L.reverse ↔ (e.2, e.1) ∈ edges L := by
  rw [edges_reverse_rot, List.mem_rotate, List.mem_map]
  constructor
  · rintro ⟨x, hx, hxe⟩
    rw [List.mem_reverse] at hx
    subst hxe
    simpa [fE] using hx
  · intro h
    exact ⟨(e.2, e.1), List.mem_reverse.2 h, rfl⟩

/-- Reversing a simple polygon gives a simple polygon. -/
theorem Simple.reverse {L : List Pt} (h : Simple L) : Simple L.reverse := by
  obtain ⟨h3, hnd, hpo⟩ := h
  refine ⟨by simpa using h3, List.nodup_reverse.2 hnd, ?_⟩
  intro e he e' he' hne' x hx hx'
  have hm : ∀ f ∈ edges L.reverse, (f.2, f.1) ∈ edges L := fun f hf => mem_edges_reverse.1 hf
  have hfe : (e.2, e.1) ≠ (e'.2, e'.1) := fun h' => hne' (by
    have := Prod.ext_iff.1 h'
    exact Prod.ext (by simpa using this.2) (by simpa using this.1))
  have := hpo (e.2, e.1) (hm e he) (e'.2, e'.1) (hm e' he') hfe
  have hx2 : x ∈ seg e.2 e.1 := by rw [seg_swap]; exact hx
  have hx2' : x ∈ seg e'.2 e'.1 := by rw [seg_swap]; exact hx'
  obtain ⟨h1, h2⟩ := this x hx2 hx2'
  simp only at h1 h2
  exact ⟨by tauto, by tauto⟩

theorem Simple.of_reverse {L : List Pt} (h : Simple L.reverse) : Simple L := by
  simpa using h.reverse

end Lean42
