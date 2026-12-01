/-
  Lean42.Prof -- elementary facts about affine functions along a strand, used by the local cases
  (DELTA_TO_R.md, 2.5: lemmas CL and O1).  Everything here is arithmetic in Q.

  A strand `(u, v)` has the three barycentric coordinates `fa, fb, fc` of its points; each is an affine function of the
  parameter `r`, `f r = p + r (q - p)`.  `three_sides`: a segment cannot cross all three open sides of a triangle.
  `chords_meet`: two chords of a triangle whose feet on two sides are in opposite order meet in the open triangle.
-/
import Lean42.Prelude

namespace Lean42

/-- an affine function positive at two parameters is positive in between -/
theorem aff_mid (p q s1 sm s2 : ℚ) (h1 : s1 < sm) (h2 : sm < s2) (f1 : 0 < p + s1 * (q - p))
    (f2 : 0 < p + s2 * (q - p)) : 0 < p + sm * (q - p) := by
  have e : (s2 - s1) * (p + sm * (q - p)) = (s2 - sm) * (p + s1 * (q - p)) + (sm - s1) * (p + s2 * (q - p)) := by ring
  have : 0 < (s2 - s1) * (p + sm * (q - p)) := by
    rw [e]; exact add_pos (mul_pos (by linarith) f1) (mul_pos (by linarith) f2)
  by_contra hc
  push_neg at hc
  nlinarith

/-- **A segment cannot cross all three open sides of a triangle.**  The three coordinates vanish at `sa, sb, sc`,
    where the two other coordinates are positive; the one at the middle parameter is positive at both others. -/
theorem three_sides (pa pb pc qa qb qc sa sb sc : ℚ)
    (ha : pa + sa * (qa - pa) = 0 ∧ 0 < pb + sa * (qb - pb) ∧ 0 < pc + sa * (qc - pc))
    (hb : pb + sb * (qb - pb) = 0 ∧ 0 < pa + sb * (qa - pa) ∧ 0 < pc + sb * (qc - pc))
    (hc : pc + sc * (qc - pc) = 0 ∧ 0 < pa + sc * (qa - pa) ∧ 0 < pb + sc * (qb - pb)) : False := by
  obtain ⟨ha0, ha1, ha2⟩ := ha
  obtain ⟨hb0, hb1, hb2⟩ := hb
  obtain ⟨hc0, hc1, hc2⟩ := hc
  rcases lt_trichotomy sa sb with h1 | h1 | h1
  · rcases lt_trichotomy sb sc with h2 | h2 | h2
    · -- sa < sb < sc : the middle is b
      have := aff_mid pb qb sa sb sc h1 h2 ha1 hc2; linarith
    · subst h2; linarith
    · rcases lt_trichotomy sa sc with h3 | h3 | h3
      · -- sa < sc < sb : middle c
        have := aff_mid pc qc sa sc sb h3 h2 ha2 hb2; linarith
      · subst h3; linarith
      · -- sc < sa < sb : middle a
        have := aff_mid pa qa sc sa sb h3 h1 hc1 hb1; linarith
  · subst h1; linarith
  · rcases lt_trichotomy sa sc with h2 | h2 | h2
    · -- sb < sa < sc : middle a
      have := aff_mid pa qa sb sa sc h1 h2 hb1 hc1; linarith
    · subst h2; linarith
    · rcases lt_trichotomy sb sc with h3 | h3 | h3
      · -- sb < sc < sa : middle c
        have := aff_mid pc qc sb sc sa h3 h2 hb2 ha2; linarith
      · subst h3; linarith
      · -- sc < sb < sa : middle b
        have := aff_mid pb qb sc sb sa h3 h1 hc2 ha1; linarith

/-- one half of `chords_meet` -/
theorem chords_meet_aux (β ρ β' ρ' : ℚ) (hβ : 0 < β ∧ β < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hβ' : 0 < β' ∧ β' < 1) (hρ' : 0 < ρ' ∧ ρ' < 1) (h1 : β < β') (h2 : ρ' < ρ) :
    ∃ σ σ' : ℚ, 0 < σ ∧ σ < 1 ∧ 0 < σ' ∧ σ' < 1 ∧
      β + σ * (ρ - β) = β' + σ' * (ρ' - β') ∧ σ * (1 - ρ) = σ' * (1 - ρ') := by
  set num := (β - β') * (1 - ρ') with hnum
  set Dn := (1 - ρ) * (ρ' - β') - (ρ - β) * (1 - ρ') with hDn
  have hnum0 : num < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hdiff : Dn - num = (ρ' - ρ) * (1 - β') := by rw [hDn, hnum]; ring
  have hDnum : Dn < num := by
    have : (ρ' - ρ) * (1 - β') < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  have hDn0 : Dn < 0 := by linarith
  have h1' : 1 - ρ' ≠ 0 := by linarith
  have hσ0 : 0 < num / Dn := div_pos_of_neg_of_neg hnum0 hDn0
  have hσ1 : num / Dn < 1 := by rw [div_lt_iff_of_neg hDn0]; linarith
  set σ := num / Dn with hσ
  have h4 : σ * Dn = num := by rw [hσ]; exact div_mul_cancel₀ num hDn0.ne
  set σ' := σ * (1 - ρ) / (1 - ρ') with hσ'
  have h3 : σ' * (1 - ρ') = σ * (1 - ρ) := by rw [hσ']; field_simp
  have hσ'0 : 0 < σ' := div_pos (mul_pos hσ0 (by linarith)) (by linarith)
  have hσ'1 : σ' < 1 := by
    rw [hσ', div_lt_one (by linarith)]
    nlinarith
  refine ⟨σ, σ', hσ0, hσ1, hσ'0, hσ'1, ?_, h3.symm⟩
  have hX : (1 - ρ') * ((β + σ * (ρ - β)) - (β' + σ' * (ρ' - β'))) = 0 := by
    rw [hnum] at h4
    rw [hDn] at h4
    linear_combination (-(ρ' - β')) * h3 + (-1) * h4
  rcases mul_eq_zero.1 hX with h | h
  · exact absurd h h1'
  · linarith

theorem chords_meet (β ρ β' ρ' : ℚ) (hβ : 0 < β ∧ β < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hβ' : 0 < β' ∧ β' < 1) (hρ' : 0 < ρ' ∧ ρ' < 1) (h : (β - β') * (ρ - ρ') < 0) :
    ∃ σ σ' : ℚ, 0 < σ ∧ σ < 1 ∧ 0 < σ' ∧ σ' < 1 ∧
      β + σ * (ρ - β) = β' + σ' * (ρ' - β') ∧ σ * (1 - ρ) = σ' * (1 - ρ') := by
  rcases lt_trichotomy β β' with h1 | h1 | h1
  · have h2 : ρ' < ρ := by
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 h1).le]
    exact chords_meet_aux β ρ β' ρ' hβ hρ hβ' hρ' h1 h2
  · subst h1; simp at h
  · have h2 : ρ < ρ' := by
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 h1).le]
    obtain ⟨σ, σ', a, b, c, d, e, f⟩ := chords_meet_aux β' ρ' β ρ hβ' hρ' hβ hρ h1 h2
    exact ⟨σ', σ, c, d, a, b, e.symm, f.symm⟩

end Lean42
