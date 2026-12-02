/-
  Lean42.FanDelta -- a Delta-move between two polygons that are generic for the direction `(α, β)`, with a
  triangle `abc` that is not drawn as a segment, keeps the colouring counts.

  The hypotheses of `FanCtx.delta` come from the definition of a Delta-move (`DeltaMove`, Burde-Zieschang Def. 1.6):
  * the fan context exists by `exists_fan`;
  * `E` meets the closed triangle only at `a` and `b`, because the triangle meets the polygon only in `[a, b]`
    and the polygon is simple;
  * the heights differ at a crossing of two edges of `E`, because otherwise the two edges would share a point
    interior to both, which a simple polygon does not have.
-/
import Lean42.FanRec
import Lean42.StepFX2
import Lean42.Delta
import Lean42.BadDir

set_option autoImplicit false

namespace Lean42

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt}

theorem lerp3_mem_seg (p q : Pt) {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : lerp3 p q t ∈ seg p q :=
  mem_seg.2 ⟨t, h0, h1, rfl⟩

/-- an interior point of a non-degenerate segment is not an end -/
theorem lerp3_ne_ends {p q : Pt} (hpq : p ≠ q) {t : ℚ} (h0 : 0 < t) (h1 : t < 1) :
    lerp3 p q t ≠ p ∧ lerp3 p q t ≠ q := by
  constructor
  · intro h
    apply hpq
    have h' : t • (q - p) = 0 := by
      have := congrArg (fun X => X - p) h; simp only [lerp3] at this; simpa using this
    have := (smul_eq_zero.1 h').resolve_left h0.ne'
    exact (sub_eq_zero.1 this).symm
  · intro h
    apply hpq
    have h' : (1 - t) • (q - p) = 0 := by
      have := congrArg (fun X => q - X) h; simp only [lerp3] at this
      rw [sub_smul, one_smul, show q - p - t • (q - p) = q - (p + t • (q - p)) by abel, this, sub_self]
    have := (smul_eq_zero.1 h').resolve_left (by linarith)
    exact (sub_eq_zero.1 this).symm



/-- **The Delta-move theorem.** -/
theorem delta_colEq (hP : Simple (a :: b :: R)) (hQ : Simple (a :: c :: b :: R))
    (hT : tri a b c ∩ pset (a :: b :: R) = seg a b) (hO : Odet α β a b c ≠ 0)
    (hG : Gen α β (edges (a :: b :: R))) (hG' : Gen α β (edges (a :: c :: b :: R))) :
    ColEq (gevs α β (edges (a :: b :: R))) (gevs α β (edges (a :: c :: b :: R))) := by
  have hR : R ≠ [] := by
    rintro rfl; have := hP.1; simp at this
  obtain ⟨s, F⟩ := exists_fan hO hQ.2.1 hR hG hG'
  have memP : ∀ e ∈ Ech a b R, e ∈ edges (a :: b :: R) := fun e he => F.memE he
  have neAB : ∀ e ∈ Ech a b R, e ≠ (a, b) := fun e he h => F.ab_notin (h ▸ he)
  refine F.delta ?_ ?_
  · intro e he t h0 h1 hx
    have hxP : lerp3 e.1 e.2 t ∈ pset (a :: b :: R) := ⟨e, memP e he, lerp3_mem_seg _ _ h0 h1⟩
    have hxs : lerp3 e.1 e.2 t ∈ seg a b := by rw [← hT]; exact ⟨hx, hxP⟩
    exact (hP.2.2 (a, b) F.ab_mem e (memP e he) (neAB e he).symm _ hxs (lerp3_mem_seg _ _ h0 h1)).1
  · intro e he f hf x hx heq
    have hne : e ≠ f := by
      rintro rfl
      apply xing_den_ne α β e e x hx
      rw [den_dvec]; simp [det2]; ring
    obtain ⟨-, -, y1, y2, y3, y4⟩ := xing_params α β e f x hx
    have hp : dpt α β e x.s = dpt α β f x.t := xing_point α β e f x hx
    rw [dpt_eq_prj, dpt_eq_prj] at hp
    have hPQ : lerp3 e.1 e.2 x.s = lerp3 f.1 f.2 x.t :=
      pt_eq_of_prj hp (by rw [lerp3_apply, lerp3_apply]; exact heq)
    have hok := hP.2.2 e (memP e he) f (memP f hf) hne _ (lerp3_mem_seg _ _ y1.le y2.le)
      (by rw [hPQ]; exact lerp3_mem_seg _ _ y3.le y4.le)
    have hn := lerp3_ne_ends (edge_ne hP (memP e he)) y1 y2
    rcases hok.1 with h | h
    · exact hn.1 h
    · exact hn.2 h

end fan

end Lean42
