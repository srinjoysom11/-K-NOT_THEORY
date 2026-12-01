/-
  Lean42.Side -- the three sides of a drawn triangle, indexed by `Fin 3` (DELTA_TO_R.md, 2.3 and 2.5).

  Side `i` is the side on which the barycentric coordinate `cd i` vanishes: `0 = R = (c, b)` (where `la = 0`),
  `1 = L = (a, c)` (where `lb = 0`), `2 = B = (a, b)` (where `lc = 0`).  For a strand `(u, v)`:
  * `xing_side`: a crossing with side `i` happens at the zero of `cd i` along the strand, where the other two
    coordinates are positive;
  * `den_side`: the determinant of the directions is `kap i * O * (cd i u - cd i v)`, with `kap B = 1`, `kap L = kap R = -1`
    (the Sign Lemma);
  * `two_feet`: if a strand crosses two different sides, `cd i` and `cd j` have slopes of opposite signs, and the chord
    between the two feet is in the open triangle.
-/
import Lean42.StepA0

namespace Lean42

section side
variable (α β : ℚ) (a b c : Pt)

/-- the coordinate that vanishes on side `i` -/
def cd (i : Fin 3) (x : Pt) : ℚ :=
  match i with
  | 0 => la α β a b c x
  | 1 => lb α β a b c x
  | 2 => lc α β a b c x

/-- side `i` as a path edge -/
def sideE (i : Fin 3) : Edge :=
  match i with
  | 0 => (c, b)
  | 1 => (a, c)
  | 2 => (a, b)

/-- the sign constant of the Sign Lemma -/
def kap (i : Fin 3) : ℚ :=
  match i with
  | 0 => -1
  | 1 => -1
  | 2 => 1

/-- the coordinate that is the parameter along side `i` -/
def parI (i : Fin 3) : Fin 3 :=
  match i with
  | 0 => 1
  | 1 => 2
  | 2 => 1

variable {α β a b c}

theorem cd_lerp (i : Fin 3) (x y : Pt) (t : ℚ) :
    cd α β a b c i (lerp3 x y t) = cd α β a b c i x + t * (cd α β a b c i y - cd α β a b c i x) := by
  fin_cases i
  · exact la_lerp x y t
  · exact lb_lerp x y t
  · exact lc_lerp x y t

theorem lf_side (hO : Odet α β a b c ≠ 0) (i : Fin 3) (x : Pt) :
    lf (dP α β (sideE a b c i)) (dQ α β (sideE a b c i)) (prj α β x) = kap i * Odet α β a b c * cd α β a b c i x := by
  fin_cases i
  · simp only [sideE, dP, dQ, kap, cd]; rw [lf_R hO]; ring
  · simp only [sideE, dP, dQ, kap, cd]; rw [lf_L hO]; ring
  · simp only [sideE, dP, dQ, kap, cd]; rw [lf_B hO]; ring

theorem cd_prj (i : Fin 3) (x y : Pt) (h : prj α β x = prj α β y) :
    cd α β a b c i x = cd α β a b c i y := by
  fin_cases i
  · exact la_prj x y h
  · exact lb_prj x y h
  · exact lc_prj x y h

/-- **The crossing of a strand with side `i`.** -/
theorem xing_side (hO : Odet α β a b c ≠ 0) (i : Fin 3) (u v : Pt) (x : Xing)
    (hx : xing α β (u, v) (sideE a b c i) = some x) :
    x.s = cd α β a b c i u / (cd α β a b c i u - cd α β a b c i v) ∧
    cd α β a b c i (lerp3 u v x.s) = 0 ∧ (∀ j : Fin 3, j ≠ i → 0 < cd α β a b c j (lerp3 u v x.s)) ∧
    x.t = cd α β a b c (parI i) (lerp3 u v x.s) ∧ (0 < x.s ∧ x.s < 1 ∧ 0 < x.t ∧ x.t < 1) := by
  fin_cases i
  · obtain ⟨h1, h2, h3, h4, h5⟩ := xing_R_data hO u v x hx
    refine ⟨h1, h4, ?_, h2, h5⟩
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simp only [cd]; rw [← h2]; exact h5.2.2.1
    · simp only [cd]; rw [h3]; linarith [h5.2.2.2]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := xing_L_data hO u v x hx
    refine ⟨h1, h4, ?_, h2, h5⟩
    intro j hj
    fin_cases j
    · simp only [cd]; rw [h3]; linarith [h5.2.2.2]
    · exact absurd rfl hj
    · simp only [cd]; rw [← h2]; exact h5.2.2.1
  · obtain ⟨h1, h2, h3, h4, h5⟩ := xing_B_data hO u v x hx
    refine ⟨h1, h4, ?_, h2, h5⟩
    intro j hj
    fin_cases j
    · simp only [cd]; rw [h3]; linarith [h5.2.2.2]
    · simp only [cd]; rw [← h2]; exact h5.2.2.1
    · exact absurd rfl hj

theorem den_side (hO : Odet α β a b c ≠ 0) (i : Fin 3) (u v : Pt) :
    (pd α β (u, v) (sideE a b c i)).2.2.1 = kap i * Odet α β a b c * (cd α β a b c i u - cd α β a b c i v) := by
  rw [den_eq]
  have h1 := lf_side hO i u
  have h2 := lf_side hO i v
  simp only [dP, dQ] at h1 h2 ⊢
  rw [h1, h2]; ring

/-- an affine combination of two points of the strand -/
theorem cd_comb (i : Fin 3) (u v : Pt) (s1 s2 θ : ℚ) :
    cd α β a b c i (lerp3 u v ((1 - θ) * s1 + θ * s2)) =
      (1 - θ) * cd α β a b c i (lerp3 u v s1) + θ * cd α β a b c i (lerp3 u v s2) := by
  rw [cd_lerp, cd_lerp, cd_lerp]; ring

/-- **Two feet.**  A strand that has a foot on side `i` (at `s1`) and a foot on side `j ≠ i` (at `s2`) has the slopes
    of `cd i` and `cd j` of opposite signs. -/
theorem two_feet_slope (u v : Pt) (i j : Fin 3) (hij : i ≠ j) (s1 s2 : ℚ)
    (z1 : cd α β a b c i (lerp3 u v s1) = 0) (p1 : ∀ k, k ≠ i → 0 < cd α β a b c k (lerp3 u v s1))
    (z2 : cd α β a b c j (lerp3 u v s2) = 0) (p2 : ∀ k, k ≠ j → 0 < cd α β a b c k (lerp3 u v s2)) :
    (cd α β a b c i u - cd α β a b c i v) * (cd α β a b c j u - cd α β a b c j v) < 0 := by
  have e1 := cd_lerp (α := α) (β := β) (a := a) (b := b) (c := c) i u v s1
  have e2 := cd_lerp (α := α) (β := β) (a := a) (b := b) (c := c) i u v s2
  have e3 := cd_lerp (α := α) (β := β) (a := a) (b := b) (c := c) j u v s1
  have e4 := cd_lerp (α := α) (β := β) (a := a) (b := b) (c := c) j u v s2
  have q2 := p2 i hij
  have q1 := p1 j (Ne.symm hij)
  set Di := cd α β a b c i u - cd α β a b c i v with hDi
  set Dj := cd α β a b c j u - cd α β a b c j v with hDj
  have h1 : (s1 - s2) * Di > 0 := by nlinarith
  have h2 : (s2 - s1) * Dj > 0 := by nlinarith
  by_contra hcon; push_neg at hcon
  have := mul_pos h1 h2
  nlinarith [mul_nonneg (sq_nonneg (s1 - s2)) hcon]

/-- **The chord between two feet is in the open triangle.** -/
theorem chord_open (u v : Pt) (i j : Fin 3) (hij : i ≠ j) (s1 s2 s : ℚ)
    (z1 : cd α β a b c i (lerp3 u v s1) = 0) (p1 : ∀ k, k ≠ i → 0 < cd α β a b c k (lerp3 u v s1))
    (z2 : cd α β a b c j (lerp3 u v s2) = 0) (p2 : ∀ k, k ≠ j → 0 < cd α β a b c k (lerp3 u v s2))
    (hs : min s1 s2 < s ∧ s < max s1 s2) (k : Fin 3) : 0 < cd α β a b c k (lerp3 u v s) := by
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := between_theta s1 s2 s hs
  rw [hθ, cd_comb]
  by_cases hki : k = i
  · subst hki
    rw [z1]
    exact add_pos_of_nonneg_of_pos (by simp) (mul_pos hθ0 (p2 k hij))
  · by_cases hkj : k = j
    · subst hkj
      rw [z2]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (p1 k hki)) (by simp)
    · exact add_pos (mul_pos (by linarith) (p1 k hki)) (mul_pos hθ0 (p2 k hkj))

end side

end Lean42
