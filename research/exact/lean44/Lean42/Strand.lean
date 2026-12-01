/-
  Lean42.Strand -- general tools for the code of one strand in an elementary step (DELTA_TO_R.md, 2.5, lemma W).
-/
import Lean42.Side

namespace Lean42

section strand
variable {α β : ℚ} {a b c : Pt}

/-- **W (window).**  No crossing of the strand `(u, v)` with another edge lies strictly between its feet on two
    different sides of the triangle: such a point would be in the open triangle, on both edges. -/
theorem chord_gap (hO : Odet α β a b c ≠ 0) (u v : Pt) (i j : Fin 3) (hij : i ≠ j) (xi xj : Xing)
    (hxi : xing α β (u, v) (sideE a b c i) = some xi) (hxj : xing α β (u, v) (sideE a b c j) = some xj)
    (f : Edge) (x : Xing) (hx : xing α β (u, v) f = some x)
    (hNF : NoShared α β a b c u v f.1 f.2) : ¬ (min xi.s xj.s < x.s ∧ x.s < max xi.s xj.s) := by
  intro hbt
  obtain ⟨_, zi, pi, _, _⟩ := xing_side hO i u v xi hxi
  obtain ⟨_, zj, pj, _, _⟩ := xing_side hO j u v xj hxj
  obtain ⟨_, _, hxs⟩ := xing_params α β (u, v) f x hx
  have hpt := xing_point α β (u, v) f x hx
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have hopen := chord_open (α := α) (β := β) (a := a) (b := b) (c := c) u v i j hij xi.s xj.s x.s zi pi zj pj hbt
  refine hNF x.s x.t hxs.1 hxs.2.1 hxs.2.2.1 hxs.2.2.2 hpt ⟨hopen 0, hopen 1, hopen 2⟩

/-- the event keys separate: not between two keys and different from both means below both or above both -/
theorem sep_of_not_between (z s1 s2 : ℚ) (h1 : z ≠ s1) (h2 : z ≠ s2) (hgap : ¬ (min s1 s2 < z ∧ z < max s1 s2)) :
    (z < s1 ∧ z < s2) ∨ (s1 < z ∧ s2 < z) := by
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · exact absurd ⟨lt_of_le_of_lt (min_le_right _ _) h2, lt_of_lt_of_le h1 (le_max_left _ _)⟩ hgap
  · exact absurd ⟨lt_of_le_of_lt (min_le_left _ _) h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩ hgap
  · exact Or.inr ⟨h1, h2⟩

/-- the code of a strand changes by a map `ρ` of the events when the events with the path move in place -/
theorem strand_map (a b : ℚ) (pre post : List Edge) (B L R e : Edge)
    (hnd : ((evOn a b (pre ++ B :: post) e).map Prod.fst).Nodup)
    (hnd' : ((evOn a b (pre ++ L :: R :: post) e).map Prod.fst).Nodup)
    (hsep : ∀ z ∈ evOn a b pre e ++ evOn a b post e,
      ((∀ n ∈ (ev1 a b e B).toList, z.1 < n.1) ∧ (∀ n ∈ sortPar ((ev1 a b e L).toList ++ (ev1 a b e R).toList), z.1 < n.1)) ∨
      ((∀ n ∈ (ev1 a b e B).toList, n.1 < z.1) ∧ (∀ n ∈ sortPar ((ev1 a b e L).toList ++ (ev1 a b e R).toList), n.1 < z.1)))
    (ρ : GEv CName → GEv CName) (hfix : ∀ z ∈ evOn a b pre e ++ evOn a b post e, ρ z.2 = z.2)
    (hN : ((ev1 a b e B).toList.map Prod.snd).map ρ = (sortPar ((ev1 a b e L).toList ++ (ev1 a b e R).toList)).map Prod.snd) :
    gcode a b (pre ++ L :: R :: post) e = (gcode a b (pre ++ B :: post) e).map ρ := by
  obtain ⟨A, C, hmem, g1, g2⟩ := strand_surgery a b pre post B L R e hnd hnd' hsep
  have hid : ∀ l : List (GEv CName), (∀ x ∈ l, ∃ z ∈ evOn a b pre e ++ evOn a b post e, z.2 = x) → l.map ρ = l := by
    intro l hl
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id l)
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hl x hx
    exact hfix z hz
  rw [g1, g2, List.map_append, List.map_append, hid A (fun x hx => hmem x (List.mem_append_left _ hx)),
    hid C (fun x hx => hmem x (List.mem_append_right _ hx)), hN]

end strand

end Lean42
