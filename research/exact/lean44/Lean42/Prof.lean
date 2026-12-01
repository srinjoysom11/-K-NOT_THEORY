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

/-- **A chord that cuts a corner meets every chord that starts nearer to that corner.**  The crosser goes from the foot `lam`
    on `L` (coordinate `lc`) to the foot `β0` on `B` (coordinate `lb`); the other chord goes from the foot `β < β0` on `B`
    to the foot `ρ` on `R`. -/
theorem chords_meet_LB (lam β0 β ρ : ℚ) (hlam : 0 < lam ∧ lam < 1) (hβ0 : 0 < β0 ∧ β0 < 1)
    (hβ : 0 < β ∧ β < 1) (hρ : 0 < ρ ∧ ρ < 1) (h : β < β0) :
    ∃ σ τ : ℚ, 0 < σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧ τ * β0 = β + σ * (ρ - β) ∧ (1 - τ) * lam = σ * (1 - ρ) := by
  set D := β0 * (1 - ρ) + lam * (ρ - β) with hD
  have hDpos : 0 < D := by
    rcases le_or_gt β ρ with h1 | h1
    · have : 0 < β0 * (1 - ρ) := mul_pos hβ0.1 (by linarith)
      have : 0 ≤ lam * (ρ - β) := mul_nonneg hlam.1.le (by linarith)
      linarith
    · -- ρ < β
      nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hρ.2), mul_pos hlam.1 (sub_pos.2 h1), mul_pos (sub_pos.2 hlam.2) (sub_pos.2 h1),
        mul_pos hβ.1 hρ.1]
  set σ := lam * (β0 - β) / D with hσ
  have hσD : σ * D = lam * (β0 - β) := by rw [hσ]; exact div_mul_cancel₀ _ hDpos.ne'
  have hσ0 : 0 < σ := div_pos (mul_pos hlam.1 (sub_pos.2 h)) hDpos
  have hσ1 : σ < 1 := by
    rw [hσ, div_lt_one hDpos]
    -- lam (β0 - β) < β0 (1 - ρ) + lam (ρ - β)  iff  β0 (ρ + lam - 1) < lam ρ
    rcases le_or_gt (ρ + lam) 1 with h1 | h1
    · nlinarith [mul_pos hβ0.1 hlam.1, mul_pos hlam.1 hρ.1, mul_nonneg hβ0.1.le (sub_nonneg.2 h1)]
    · nlinarith [mul_pos (sub_pos.2 hβ0.2) (sub_pos.2 h1), mul_nonneg (sub_pos.2 hρ.2).le (sub_pos.2 hlam.2).le]
  have hβ0ne : β0 ≠ 0 := hβ0.1.ne'
  set τ := (β + σ * (ρ - β)) / β0 with hτ
  have e1 : τ * β0 = β + σ * (ρ - β) := by rw [hτ]; exact div_mul_cancel₀ _ hβ0ne
  have e2 : (1 - τ) * lam = σ * (1 - ρ) := by
    have h3 : β0 * ((1 - τ) * lam) = β0 * (σ * (1 - ρ)) := by
      have : β0 * ((1 - τ) * lam) = lam * (β0 - τ * β0) := by ring
      rw [this, e1]
      have : β0 * (σ * (1 - ρ)) = σ * (β0 * (1 - ρ)) := by ring
      rw [this]
      nlinarith [hσD, hD]
    exact mul_left_cancel₀ hβ0ne h3
  have hτ0 : 0 < τ := by
    rw [hτ]
    apply div_pos _ hβ0.1
    have : β + σ * (ρ - β) = (1 - σ) * β + σ * ρ := by ring
    rw [this]
    exact add_pos (mul_pos (by linarith) hβ.1) (mul_pos hσ0 hρ.1)
  have hτ1 : τ < 1 := by
    by_contra hc; push_neg at hc
    have : (1 - τ) * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hlam.1.le
    have : 0 < σ * (1 - ρ) := mul_pos hσ0 (by linarith)
    linarith
  exact ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩

/-- **A chord that cuts the corner `c` meets every chord whose foot on `R` is nearer to that corner.**  The crosser goes
    from the foot `lam` on `L` (coordinate `lc`) to the foot `ρ0` on `R` (coordinate `lb`); the other chord goes from the foot
    `β` on `B` to the foot `ρ < ρ0` on `R`. -/
theorem chords_meet_LR (lam ρ0 β ρ : ℚ) (hlam : 0 < lam ∧ lam < 1) (hρ0 : 0 < ρ0 ∧ ρ0 < 1)
    (hβ : 0 < β ∧ β < 1) (hρ : 0 < ρ ∧ ρ < 1) (h : ρ < ρ0) :
    ∃ σ τ : ℚ, 0 < σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧ τ * ρ0 = β + σ * (ρ - β) ∧
      (1 - τ) * lam + τ * (1 - ρ0) = σ * (1 - ρ) := by
  set N := β * (1 - ρ0) + lam * (ρ0 - β) with hN
  set Dd := ρ0 * (1 - ρ) - (ρ - β) * (1 - ρ0 - lam) with hDd
  have hNpos : 0 < N := by
    rcases le_or_gt β ρ0 with h1 | h1
    · have := mul_pos hβ.1 (sub_pos.2 hρ0.2)
      have := mul_nonneg hlam.1.le (sub_nonneg.2 h1)
      linarith
    · nlinarith [mul_pos hρ0.1 (sub_pos.2 hβ.2), mul_pos (sub_pos.2 hlam.2) (sub_pos.2 h1)]
  have hdiff : Dd - N = (ρ0 - ρ) * (1 - lam) := by rw [hDd, hN]; ring
  have hDdN : N < Dd := by
    have : 0 < (ρ0 - ρ) * (1 - lam) := mul_pos (sub_pos.2 h) (sub_pos.2 hlam.2)
    linarith
  have hDpos : 0 < Dd := by linarith
  set σ := N / Dd with hσ
  have hσD : σ * Dd = N := by rw [hσ]; exact div_mul_cancel₀ _ hDpos.ne'
  have hσ0 : 0 < σ := div_pos hNpos hDpos
  have hσ1 : σ < 1 := by rw [hσ, div_lt_one hDpos]; exact hDdN
  have hρ0ne : ρ0 ≠ 0 := hρ0.1.ne'
  set τ := (β + σ * (ρ - β)) / ρ0 with hτ
  have e1 : τ * ρ0 = β + σ * (ρ - β) := by rw [hτ]; exact div_mul_cancel₀ _ hρ0ne
  have e2 : (1 - τ) * lam + τ * (1 - ρ0) = σ * (1 - ρ) := by
    have h3 : ρ0 * ((1 - τ) * lam + τ * (1 - ρ0)) = ρ0 * (σ * (1 - ρ)) := by
      have : ρ0 * ((1 - τ) * lam + τ * (1 - ρ0)) = lam * ρ0 + (τ * ρ0) * (1 - ρ0 - lam) := by ring
      rw [this, e1]
      have : ρ0 * (σ * (1 - ρ)) = σ * (ρ0 * (1 - ρ)) := by ring
      rw [this]
      nlinarith [hσD, hDd, hN]
    exact mul_left_cancel₀ hρ0ne h3
  have hτ0 : 0 < τ := by
    rw [hτ]
    apply div_pos _ hρ0.1
    have : β + σ * (ρ - β) = (1 - σ) * β + σ * ρ := by ring
    rw [this]
    exact add_pos (mul_pos (by linarith) hβ.1) (mul_pos hσ0 hρ.1)
  have hτ1 : τ < 1 := by
    -- (1 - σ) β + σ ρ < ρ0
    have h1σ : (1 - σ) * Dd = (ρ0 - ρ) * (1 - lam) := by
      have : (1 - σ) * Dd = Dd - σ * Dd := by ring
      rw [this, hσD]; exact hdiff
    have hkey : ((1 - σ) * β + σ * ρ - ρ0) * Dd = -(ρ0 - ρ) * ρ0 * (1 - β) := by
      have : ((1 - σ) * β + σ * ρ - ρ0) * Dd = (1 - σ) * Dd * β + (σ * Dd) * ρ - ρ0 * Dd := by ring
      rw [this, h1σ, hσD]
      rw [hDd] at *
      nlinarith [hdiff, hN, hDd]
    have hneg : ((1 - σ) * β + σ * ρ - ρ0) * Dd < 0 := by
      rw [hkey]
      have : 0 < (ρ0 - ρ) * ρ0 * (1 - β) := mul_pos (mul_pos (sub_pos.2 h) hρ0.1) (sub_pos.2 hβ.2)
      linarith
    have : (1 - σ) * β + σ * ρ - ρ0 < 0 := by
      by_contra hc; push_neg at hc
      have := mul_nonneg hc hDpos.le
      linarith
    have hτρ : τ * ρ0 < ρ0 := by rw [e1]; nlinarith
    by_contra hc; push_neg at hc
    nlinarith
  exact ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩

/-- **A chord from the corner `a` to the foot `ρ0` on `R` meets every chord whose foot on `R` is nearer to `c`.** -/
theorem chords_meet_corner (β ρ0 ρ : ℚ) (hρ0 : 0 < ρ0 ∧ ρ0 < 1) (hβ : 0 < β ∧ β < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (h : ρ < ρ0) :
    ∃ σ τ : ℚ, 0 < σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧ τ * ρ0 = β + σ * (ρ - β) ∧ τ * (1 - ρ0) = σ * (1 - ρ) := by
  set Dd := ρ0 - ρ + β * (1 - ρ0) with hDd
  have hDpos : 0 < Dd := by
    have := mul_pos hβ.1 (sub_pos.2 hρ0.2)
    linarith
  set σ := β * (1 - ρ0) / Dd with hσ
  have hσD : σ * Dd = β * (1 - ρ0) := by rw [hσ]; exact div_mul_cancel₀ _ hDpos.ne'
  have hσ0 : 0 < σ := div_pos (mul_pos hβ.1 (sub_pos.2 hρ0.2)) hDpos
  have hσ1 : σ < 1 := by rw [hσ, div_lt_one hDpos]; linarith
  have h1ρ0 : 1 - ρ0 ≠ 0 := by linarith
  set τ := σ * (1 - ρ) / (1 - ρ0) with hτ
  have e2 : τ * (1 - ρ0) = σ * (1 - ρ) := by rw [hτ]; exact div_mul_cancel₀ _ h1ρ0
  have e1 : τ * ρ0 = β + σ * (ρ - β) := by
    have h3 : (1 - ρ0) * (τ * ρ0) = (1 - ρ0) * (β + σ * (ρ - β)) := by
      have : (1 - ρ0) * (τ * ρ0) = (τ * (1 - ρ0)) * ρ0 := by ring
      rw [this, e2]
      nlinarith [hσD, hDd]
    exact mul_left_cancel₀ h1ρ0 h3
  have hτ0 : 0 < τ := div_pos (mul_pos hσ0 (by linarith)) (by linarith)
  have hτ1 : τ < 1 := by
    rw [hτ, div_lt_one (by linarith)]
    have : σ * (1 - ρ) < 1 - ρ0 := by
      have h4 : (1 - σ) * Dd = ρ0 - ρ + β * (1 - ρ0) - β * (1 - ρ0) := by
        have : (1 - σ) * Dd = Dd - σ * Dd := by ring
        rw [this, hσD, hDd]
      -- (1 - σ) Dd = ρ0 - ρ ; we need σ (1 - ρ) < 1 - ρ0, i.e. β (1-ρ0)(1-ρ) < (1-ρ0) Dd
      have h5 : σ * Dd * (1 - ρ) = β * (1 - ρ0) * (1 - ρ) := by rw [hσD]
      have h6 : 0 < (1 - ρ0) * (ρ0 - ρ) := mul_pos (by linarith) (by linarith)
      have h7 : 0 < Dd := hDpos
      by_contra hc; push_neg at hc
      have : (1 - ρ0) * Dd ≤ σ * (1 - ρ) * Dd := mul_le_mul_of_nonneg_right hc h7.le
      nlinarith [hDd]
    exact this
  exact ⟨σ, τ, hσ0, hσ1, hτ0, hτ1, e1, e2⟩

end Lean42
