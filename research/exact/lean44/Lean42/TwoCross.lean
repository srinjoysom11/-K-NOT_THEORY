/-
  Lean42.TwoCross -- a strand that crosses two different sides of the fan triangle (DELTA_TO_R.md, 2.5, lemma SL').

  Both crossings give the same over/under bit (Lemma H), and the two signs are equal iff exactly one of the two sides is the
  old side `B` (`kap B = 1`, `kap L = kap R = -1`).
-/
import Lean42.Strand

namespace Lean42

section twocross
variable {α β : ℚ} {a b c tA tB tC : Pt}

theorem side_plane (i : Fin 3) (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0)
    (hpc : hgt α β tA tB tC c = 0) :
    hgt α β tA tB tC (sideE a b c i).1 = 0 ∧ hgt α β tA tB tC (sideE a b c i).2 = 0 := by
  fin_cases i
  · exact ⟨hpc, hpb⟩
  · exact ⟨hpa, hpc⟩
  · exact ⟨hpa, hpb⟩

/-- a crossing point of the strand with side `i` has drawing in the drawn Delta-triangle -/
theorem side_indrawn (hO : Odet α β a b c ≠ 0) (i : Fin 3) (u v : Pt) (x : Xing)
    (hx : xing α β (u, v) (sideE a b c i) = some x)
    (hdr : ∀ y : Pt, 0 ≤ la α β a b c y → 0 ≤ lb α β a b c y → 0 ≤ lc α β a b c y → InDrawn α β tA tB tC y) :
    InDrawn α β tA tB tC (lerp3 u v x.s) := by
  obtain ⟨_, z, p, _, _⟩ := xing_side hO i u v x hx
  have hall : ∀ k : Fin 3, 0 ≤ cd α β a b c k (lerp3 u v x.s) := by
    intro k
    by_cases hk : k = i
    · rw [hk, z]
    · exact (p k hk).le
  exact hdr _ (hall 0) (hall 1) (hall 2)

/-- **SL'.**  Two crossings of a strand with two different sides: same over/under bit, and the signs are equal iff
    `kap i * kap j = -1`. -/
theorem two_cross (hO : Odet α β a b c ≠ 0) (i j : Fin 3) (hij : i ≠ j) (u v : Pt) (xi xj : Xing)
    (hxi : xing α β (u, v) (sideE a b c i) = some xi) (hxj : xing α β (u, v) (sideE a b c j) = some xj)
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ y : Pt, 0 ≤ la α β a b c y → 0 ≤ lb α β a b c y → 0 ≤ lc α β a b c y → InDrawn α β tA tB tC y)
    (hfr : Free α β tA tB tC u v) :
    xi.eOver = xj.eOver ∧ (kap i * kap j = -1 → xi.pos = xj.pos) ∧ (kap i * kap j = 1 → xi.pos ≠ xj.pos) := by
  obtain ⟨si, zi, pi, ti, ri⟩ := xing_side hO i u v xi hxi
  obtain ⟨sj, zj, pj, tj, rj⟩ := xing_side hO j u v xj hxj
  have hbi := eOver_iff (tA := tA) (tB := tB) (tC := tC) α β u v (sideE a b c i).1 (sideE a b c i).2 xi hxi
    (side_plane i hpa hpb hpc).1 (side_plane i hpa hpb hpc).2
  have hbj := eOver_iff (tA := tA) (tB := tB) (tC := tC) α β u v (sideE a b c j).1 (sideE a b c j).2 xj hxj
    (side_plane j hpa hpb hpc).1 (side_plane j hpa hpb hpc).2
  have hsame := hfr.same xi.s xj.s ri.1.le ri.2.1.le rj.1.le rj.2.1.le (side_indrawn hO i u v xi hxi hdr)
    (side_indrawn hO j u v xj hxj hdr)
  have hover : xi.eOver = xj.eOver := by
    rw [Bool.eq_iff_iff, hbi, hbj]; exact hsame
  refine ⟨hover, ?_, ?_⟩
  all_goals
    have hdi := (xing_data α β (u, v) (sideE a b c i) xi hxi).2
    have hdj := (xing_data α β (u, v) (sideE a b c j) xj hxj).2
    have hsl := two_feet_slope (α := α) (β := β) (a := a) (b := b) (c := c) u v i j hij xi.s xj.s zi pi zj pj
    have hO2 : 0 < Odet α β a b c ^ 2 := by positivity
    have e1 := den_side hO i u v
    have e2 := den_side hO j u v
    rw [hdi, hdj, ← hover]
    set di := (pd α β (u, v) (sideE a b c i)).2.2.1 with hdi'
    set dj := (pd α β (u, v) (sideE a b c j)).2.2.1 with hdj'
    have hprod : di * dj = kap i * kap j * (Odet α β a b c ^ 2 * ((cd α β a b c i u - cd α β a b c i v) *
        (cd α β a b c j u - cd α β a b c j v))) := by rw [e1, e2]; ring
  · intro hk
    have hpos : 0 < di * dj := by
      rw [hprod, hk]
      have := mul_neg_of_pos_of_neg hO2 hsl
      linarith
    have := pos_iff_of_mul_pos hpos
    cases xi.eOver <;> simp [this]
  · intro hk
    have hneg : di * dj < 0 := by
      rw [hprod, hk]
      have := mul_neg_of_pos_of_neg hO2 hsl
      linarith
    have hne : di ≠ 0 := by intro h0; rw [h0] at hneg; simp at hneg
    have hne' : dj ≠ 0 := by intro h0; rw [h0] at hneg; simp at hneg
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : 0 < dj := by nlinarith
      cases xi.eOver <;> simp [not_lt.2 h1.le, h2]
    · have h2 : dj < 0 := by nlinarith
      cases xi.eOver <;> simp [h1, not_lt.2 h2.le]

end twocross

end Lean42
