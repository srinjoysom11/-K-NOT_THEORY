/- The quarter circles of the all-sharp curve, and the description of all its double points (`meet`). -/
import Lattice.SharpCross

open Ropelength Real Set

namespace Lattice
namespace Sharp

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### The shape of an arc -/

theorem dir_pnt (H : ℤ) : dir ((H:ℝ) / 2) = pnt (H % 2 = 0) (eps H) 0 := by
  have m : H % 4 = 0 ∨ H % 4 = 1 ∨ H % 4 = 2 ∨ H % 4 = 3 := by omega
  unfold eps pnt
  rw [dir_mod]
  rcases m with m | m | m | m
  · have : H % 2 = 0 := by omega
    simp only [m, this, if_true, true_or]
    apply Complex.ext <;> simp
  · have : ¬H % 2 = 0 := by omega
    simp only [m, this, if_false, if_true, or_true, show ¬((1:ℤ) = 0) by omega]
    apply Complex.ext <;> simp
  · have : H % 2 = 0 := by omega
    simp only [m, this, if_true, if_false, show ¬((2:ℤ) = 0) by omega, show ¬((2:ℤ) = 1) by omega, or_self]
    apply Complex.ext <;> simp
  · have : ¬H % 2 = 0 := by omega
    simp only [m, this, if_false, show ¬((3:ℤ) = 0) by omega, show ¬((3:ℤ) = 1) by omega,
      show ¬((3:ℤ) = 2) by omega, or_self]
    apply Complex.ext <;> simp

theorem arc_turn (j : ℤ) (h : Arc P j) : sj P j = 1 ∨ sj P j = -1 := by
  have p : ((j%6).toNat = 1 ↔ j%6 = 1) ∧ ((j%6).toNat = 3 ↔ j%6 = 3) := by omega
  unfold sj sp; unfold Arc at h
  simp only [p.1, p.2]
  split_ifs <;> omega

/-- the parities of the lines before and after an arc -/
theorem arc_lines (j : ℤ) (h : Arc P j) : ¬Arc P (j-1) ∧ ¬Arc P (j+1) ∧ (Hor P (j-1) ↔ Hj P j % 2 = 0)
    ∧ (Hor P (j+1) ↔ (Hj P j + sj P j) % 2 = 0) := by
  set c := j/6 with hc
  have h' := h
  unfold Arc at h'
  rw [← hc] at h'
  have Hsucc := H_succ P c
  have nc : ∀ i, i % 6 ≠ 2 → ¬Conn P i := fun i e k => e k.2
  have edge : ∀ i, ¬Conn P i → (Hor P i ↔ H P (if i % 6 = 0 then i/6 else i/6+1) % 2 = 0) := fun i k => by
    unfold Hor; rw [if_neg k, own_nc P i k]
  have conn : ∀ i, Conn P i → (Hor P i ↔ H P (i/6) % 2 = 1) := fun i k => by
    unfold Hor own; rw [if_pos k, if_pos (Or.inr k)]
  have p : j % 6 = 1 ∨ j % 6 = 3 := by omega
  have t := τ_cases P c
  have e1 : (j-1)/6 = c ∧ (j-1) % 6 = j % 6 - 1 := by omega
  have e2 : (j+1)/6 = c ∧ (j+1) % 6 = j % 6 + 1 := by omega
  have a1 : ¬Arc P (j-1) := by unfold Arc; rw [e1.1]; omega
  have a2 : ¬Arc P (j+1) := by unfold Arc; rw [e2.1]; omega
  refine ⟨a1, a2, ?_⟩
  have Hjv : Hj P j = if j % 6 = 1 then H P c else H P c + τ P c / 2 := by
    unfold Hj Hp
    rw [← hc]
    rcases p with p | p
    · rw [p, if_pos rfl]
      simp only [Int.toNat_one, show ¬((1:ℕ) = 0) by omega, if_false, if_true]
      split_ifs <;> rfl
    · have t2 : τ P c = 2 ∨ τ P c = -2 := by omega
      rw [p, if_neg (show ¬((3:ℤ) = 1) by omega), show (3:ℤ).toNat = 3 by rfl,
        if_neg (show ¬((3:ℕ) = 0) by omega), if_neg (show τ P c ≠ 0 by omega),
        if_neg (show ¬(τ P c = 1 ∨ τ P c = -1) by omega), if_neg (show ¬((3:ℕ) = 1) by omega),
        if_pos (show (3:ℕ) ≤ 3 by omega)]
  have sjv : sj P j = if τ P c = 1 ∨ τ P c = -1 then τ P c else τ P c / 2 := by
    unfold sj sp
    rw [← hc]
    have q : (j%6).toNat = 1 ∨ (j%6).toNat = 3 := by omega
    split_ifs <;> omega
  by_cases t1 : τ P c = 1 ∨ τ P c = -1
  · have p1 : j % 6 = 1 := by omega
    rw [Hjv, sjv, if_pos p1, if_pos t1]
    constructor
    · rw [edge _ (nc _ (by omega)), if_pos (show (j-1) % 6 = 0 by omega), e1.1]
    · have k : ¬Conn P (j+1) := fun k => by have := k.1; rw [e2.1] at this; omega
      rw [edge _ k, if_neg (show (j+1) % 6 ≠ 0 by omega), e2.1, Hsucc]
  have t2 : τ P c = 2 ∨ τ P c = -2 := by omega
  rw [sjv, if_neg t1, Hjv]
  rcases p with p | p
  · rw [if_pos p]
    have k : Conn P (j+1) := ⟨by rw [e2.1]; exact t2, by omega⟩
    constructor
    · rw [edge _ (nc _ (by omega)), if_pos (show (j-1) % 6 = 0 by omega), e1.1]
    · rw [conn _ k, e2.1]; omega
  · rw [if_neg (show ¬(j % 6 = 1) by omega)]
    have k : Conn P (j-1) := ⟨by rw [e1.1]; exact t2, by omega⟩
    constructor
    · rw [conn _ k, e1.1]; omega
    · rw [edge _ (nc _ (by omega)), if_neg (show (j+1) % 6 ≠ 0 by omega), e2.1, Hsucc]
      omega

theorem arc_next (d : ℝ) (j : ℤ) (h : Arc P j) :
    Vj P d (j+1) = Vj P d j + ((d * unit P : ℝ) : ℂ) * (dir ((Hj P j : ℝ) / 2) + dir (((Hj P j + sj P j : ℤ) : ℝ) / 2)) := by
  set c := j/6 with hc
  have h' := h
  unfold Arc at h'
  rw [← hc] at h'
  have p : j % 6 = 1 ∨ j % 6 = 3 := by omega
  have nx : Vj P d (j+1) = V P d c ((j%6).toNat + 1) := by rw [Vj_succ, if_neg (by omega), ← hc]
  have st : Vj P d j = V P d c (j%6).toNat := rfl
  have t := τ_cases P c
  have Uc : ∀ q, dir ((H P q : ℝ) / 2) = U P q := fun q => rfl
  have Hs : H P c + τ P c = H P (c+1) := (H_succ P c).symm
  rw [nx, st]
  unfold Hj sj Hp sp
  rw [← hc]
  by_cases t1 : τ P c = 1 ∨ τ P c = -1
  · have p1 : (j%6).toNat = 1 := by omega
    have t0 : τ P c ≠ 0 := by omega
    rw [p1]
    simp only [V, t0, t1, if_true, if_false, show ¬((1:ℕ) = 0) by omega, show ¬((1:ℕ)+1 = 0) by omega,
      show ¬((1:ℕ)+1 = 1) by omega, Hs, Uc]
    push_cast; ring
  have t2 : τ P c = 2 ∨ τ P c = -2 := by omega
  have t0 : τ P c ≠ 0 := by omega
  have half : H P c + τ P c / 2 + τ P c / 2 = H P (c+1) := by omega
  obtain ⟨-, -, Un, -⟩ := rev_v P c t2
  rcases p with p | p
  · have p1 : (j%6).toNat = 1 := by omega
    rw [p1]
    simp only [V, t0, t1, t2, if_true, if_false, show ¬((1:ℕ) = 0) by omega, show ¬((1:ℕ)+1 = 0) by omega,
      show ¬((1:ℕ)+1 = 1) by omega, true_or, Uc, show (1:ℕ)+1 = 2 by rfl]
    ring
  · have p1 : (j%6).toNat = 3 := by omega
    rw [p1]
    simp only [V, t0, t1, t2, if_true, if_false, show ¬((3:ℕ) = 0) by omega, show ¬((3:ℕ)+1 = 0) by omega,
      show ¬((3:ℕ)+1 = 1) by omega, show ¬((3:ℕ)+1 = 2) by omega, show ¬((3:ℕ)+1 = 3) by omega,
      show ¬((3:ℕ) = 1) by omega, show ¬((3:ℕ) = 2) by omega, show (3:ℕ) ≤ 3 by omega, or_true, half, Uc]
    rw [Un]; push_cast; ring

/-- an arc is `V + r (sin θ · u + (1 - cos θ) · u')`, `θ = πx/2` -/
theorem arc_eq (d : ℝ) (j : ℤ) (h : Arc P j) (x : ℝ) :
    g P d j x = Vj P d j + ((d * unit P : ℝ) : ℂ) * ((Real.sin (π * x / 2) : ℂ) * dir ((Hj P j : ℝ) / 2)
      + ((1 - Real.cos (π * x / 2) : ℝ) : ℂ) * dir (((Hj P j + sj P j : ℤ) : ℝ) / 2)) := by
  have s := arc_turn P j h
  have s0 : sj P j ≠ 0 := by omega
  unfold g
  rw [if_neg s0]
  have key : ∀ (H s : ℤ), s = 1 ∨ s = -1 → dir (((H:ℝ) + s * x) / 2) = dir ((H:ℝ)/2)
        * ((Real.cos (π * x / 2) : ℂ) + (s:ℂ) * (Real.sin (π * x / 2) : ℂ) * Complex.I)
      ∧ dir (((H + s : ℤ) : ℝ) / 2) = dir ((H:ℝ)/2) * ((s:ℂ) * Complex.I) := by
    intro H s hs
    have e : ∀ t : ℝ, dir t = (Real.cos (π * t) : ℂ) + (Real.sin (π * t) : ℂ) * Complex.I := fun t => by
      unfold dir; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have add : ∀ a b : ℝ, dir (a + b) = dir a * dir b := fun a b => by
      unfold dir; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have a : π * ((s:ℝ) * x / 2) = (s:ℝ) * (π * x / 2) := by ring
    have b : π * ((s:ℝ) / 2) = (s:ℝ) * (π / 2) := by ring
    constructor
    · rw [show ((H:ℝ) + s * x) / 2 = (H:ℝ)/2 + (s:ℝ) * x / 2 by ring, add, e ((s:ℝ) * x / 2), a]
      rcases hs with rfl | rfl <;> push_cast <;> simp [Real.cos_neg, Real.sin_neg] <;> ring_nf
    · rw [show (((H + s : ℤ)) : ℝ) / 2 = (H:ℝ)/2 + (s:ℝ) / 2 by push_cast; ring, add, e ((s:ℝ) / 2), b]
      rcases hs with rfl | rfl <;> push_cast <;> simp [Real.cos_neg, Real.sin_neg]
  obtain ⟨k1, k2⟩ := key (Hj P j) (sj P j) s
  rw [k1, k2]
  have sq : ((sj P j : ℤ) : ℂ) * (sj P j : ℂ) = 1 := by rcases s with s | s <;> rw [s] <;> simp
  have I2 := Complex.I_mul_I
  push_cast
  linear_combination (-(((d:ℂ) * (unit P : ℂ)) * dir ((Hj P j : ℝ)/2) * ((sj P j : ℂ) * (sj P j : ℂ))
      * Complex.sin (π * x / 2))) * I2
    + (((d:ℂ) * (unit P : ℂ)) * dir ((Hj P j : ℝ)/2) * Complex.sin (π * x / 2)) * sq

theorem g_zero (d : ℝ) (j : ℤ) : g P d j 0 = Vj P d j := by
  unfold g; split
  · simp
  · rw [show (Hj P j : ℝ) + sj P j * 0 = Hj P j by ring, sub_self, mul_zero, sub_zero]

theorem g_one (d : ℝ) (j : ℤ) : g P d j 1 = Vj P d (j+1) := by
  by_cases h : Arc P j
  · rw [arc_eq P d j h, arc_next P d j h, mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two]
    push_cast; ring
  · have s := (sj_zero P j).2 h
    unfold g; rw [if_pos s]; push_cast; ring

theorem eps_int' (H : ℤ) : (eps H : ℝ) = 1 ∨ (eps H : ℝ) = -1 := eps_cases H

/-- an arc in coordinates: it rounds the corner of the lines of the pieces before and after -/
theorem arc_form (d : ℝ) (j : ℤ) (h : Arc P j) : (Hor P (j+1) ↔ ¬Hor P (j-1)) ∧
    ∃ s1 s2 : ℝ, (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧ ∀ x : ℝ, g P d j x = pnt (Hor P (j-1))
      ((across P (j+1) : ℝ) + d * unit P * off P (j+1) - s1 * (d * unit P) * (1 - Real.sin (π * x / 2)))
      ((across P (j-1) : ℝ) + d * unit P * off P (j-1) + s2 * (d * unit P) * (1 - Real.cos (π * x / 2))) := by
  obtain ⟨a1, a2, p1, p2⟩ := arc_lines P j h
  have s := arc_turn P j h
  have flip : Hor P (j+1) ↔ ¬Hor P (j-1) := by rw [p1, p2]; omega
  refine ⟨flip, eps (Hj P j), eps (Hj P j + sj P j), eps_cases _, eps_cases _, fun x => ?_⟩
  set r : ℝ := d * unit P with hr
  have U0 : dir ((Hj P j : ℝ) / 2) = pnt (Hor P (j-1)) (eps (Hj P j)) 0 := by
    rw [dir_pnt, pnt_congr p1.symm]
  have U1 : dir (((Hj P j + sj P j : ℤ) : ℝ) / 2) = pnt (Hor P (j-1)) 0 (eps (Hj P j + sj P j)) := by
    rw [dir_pnt, pnt_congr p2.symm]
    unfold pnt
    by_cases c : Hor P (j-1)
    · rw [if_pos c, if_neg (fun k => flip.1 k c)]
    · rw [if_neg c, if_pos (flip.2 c)]
  have before : Vj P d j = pnt (Hor P (j-1)) ((along P (j-1) : ℝ) + sgl P (j-1) * lim P d (j-1) 1)
      ((across P (j-1) : ℝ) + r * off P (j-1)) := by
    rw [hr, ← form P d (j-1) a1, g_one, sub_add_cancel]
  have after : Vj P d (j+1) = pnt (Hor P (j-1)) ((across P (j+1) : ℝ) + r * off P (j+1))
      ((along P (j+1) : ℝ) + sgl P (j+1) * lim P d (j+1) 0) := by
    rw [hr, ← g_zero, form P d (j+1) a2]
    unfold pnt
    by_cases c : Hor P (j-1)
    · rw [if_pos c, if_neg (fun k => flip.1 k c)]
    · rw [if_neg c, if_pos (flip.2 c)]
  have step := arc_next P d j h
  rw [before, after, U0, U1, ← hr] at step
  have coords : (across P (j+1) : ℝ) + r * off P (j+1)
        = (along P (j-1) : ℝ) + sgl P (j-1) * lim P d (j-1) 1 + r * eps (Hj P j) := by
    unfold pnt at step
    by_cases c : Hor P (j-1)
    · simp only [c, if_true] at step
      have := congrArg Complex.re step
      simpa using this
    · simp only [c, if_false] at step
      have := congrArg Complex.im step
      simpa using this
  rw [arc_eq P d j h, before, U0, U1, ← hr, coords]
  unfold pnt
  by_cases c : Hor P (j-1)
  · simp only [c, if_true]
    apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring
  · simp only [c, if_false]
    apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

/-! ### Meeting an arc -/

theorem line_eq (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) {B B' k k' : ℤ} (t : ℝ) (ht : |t| ≤ 2) (h : Off P k) (h' : Off P k')
    (e : (B:ℝ) + d * unit P * (k + t) = B' + d * unit P * k') : B = B' ∧ k = k' ∧ t = 0 := by
  have du : 0 < d * unit P := mul_pos d0 (unit_pos P)
  have a := off_mul P d d0 d1 h
  have b := off_mul P d d0 d1 h'
  have small : |d * unit P * ((k:ℝ) + t - k')| < 1 := by
    have us : d * unit P ≤ 1/1200 := le_trans (mul_le_of_le_one_left (unit_pos P).le d1) (unit_small P)
    have c : |d * unit P * t| ≤ 1/600 := by
      rw [abs_mul, abs_of_pos du]
      exact (mul_le_mul us ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have e : d * unit P * ((k:ℝ) + t - k') = d * unit P * k + d * unit P * t - d * unit P * k' := by ring
    rw [e]
    refine (abs_sub _ _).trans_lt ?_
    have := abs_add_le (d * unit P * k) (d * unit P * t)
    linarith
  obtain ⟨x, y⟩ := int_add_small (B - B') (d * unit P * ((k:ℝ) + t - k')) (by push_cast; linear_combination e) small
  have z : (k:ℝ) + t - k' = 0 := (mul_eq_zero.1 y).resolve_left du.ne'
  have tk : t = ((k' - k : ℤ) : ℝ) := by push_cast; linarith
  have m5 : (k' - k) % 5 = 0 := by have := h.2.1; have := h'.2.1; omega
  have le : |k' - k| ≤ 2 := by rw [tk] at ht; exact_mod_cast ht
  have le' := abs_le.1 le
  have kk : k' - k = 0 := by omega
  exact ⟨by omega, by omega, by rw [tk, kk, Int.cast_zero]⟩

theorem angle (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ Real.sin (π * x / 2) ∧ Real.sin (π * x / 2) ≤ 1 ∧ 0 ≤ Real.cos (π * x / 2) ∧ Real.cos (π * x / 2) ≤ 1
      ∧ (Real.cos (π * x / 2) = 1 → x = 0) ∧ (Real.sin (π * x / 2) = 1 → x = 1) := by
  have pp := Real.pi_pos
  have a : 0 ≤ π * x / 2 := by have := mul_nonneg pp.le hx.1; linarith
  have b : π * x / 2 ≤ π / 2 := by have := mul_le_mul_of_nonneg_left hx.2 pp.le; linarith
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi a (by linarith), Real.sin_le_one _,
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, b⟩, Real.cos_le_one _, fun h => ?_, fun h => ?_⟩
  · have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h
    have : π * x = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left pp.ne'
  · have e : Real.sin (π * x / 2) = Real.sin (π/2) := by rw [h, Real.sin_pi_div_two]
    have := Real.injOn_sin (x₁ := π * x / 2) ⟨by linarith, b⟩ (x₂ := π/2) ⟨by linarith, le_rfl⟩ e
    have : π * x = π * 1 := by linarith
    exact mul_left_cancel₀ pp.ne' this

theorem sin_inj (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (e : Real.sin (π * x / 2) = Real.sin (π * y / 2)) : x = y := by
  have pp := Real.pi_pos
  have key : ∀ x : ℝ, x ∈ Icc (0:ℝ) 1 → π * x / 2 ∈ Icc (-(π/2)) (π/2) := fun x hx => by
    have a := mul_nonneg pp.le hx.1
    have b := mul_le_mul_of_nonneg_left hx.2 pp.le
    constructor <;> linarith
  have := Real.injOn_sin (key x hx) (key y hy) e
  exact mul_left_cancel₀ pp.ne' (by linarith : π * x = π * y)

theorem bend (s t : ℝ) (hs : s = 1 ∨ s = -1) (t0 : 0 ≤ t) (t1 : t ≤ 1) : |s * t| ≤ 1 := by
  rcases hs with h | h <;> rw [h, abs_le] <;> constructor <;> linarith

theorem meet_arc_straight (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j j' : ℤ) (h : Arc P j) (h' : ¬Arc P j') (x y : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (eq : g P d j x = g P d j' y) : Res P j x j' y := by
  obtain ⟨a1, a2, -, -⟩ := arc_lines P j h
  obtain ⟨flip, s1, s2, hs1, hs2, fm⟩ := arc_form P d j h
  obtain ⟨sn0, sn1, cs0, cs1, atc, ats⟩ := angle x hx
  have ends01 : x = 0 ∨ x = 1 := by
    have e := eq
    rw [fm, form P d j' h'] at e
    by_cases hor : Hor P (j-1) ↔ Hor P j'
    · rw [pnt_congr hor, pnt_inj] at e
      have key := line_eq P d d0 d1 (B := across P (j-1)) (B' := across P j') (k := off P (j-1)) (k' := off P j')
        (s2 * (1 - Real.cos (π * x / 2))) ((bend _ _ hs2 (by linarith) (by linarith)).trans (by norm_num))
        (off_off P _) (off_off P _) (by linear_combination e.2)
      have z : s2 * (1 - Real.cos (π * x / 2)) = 0 := key.2.2
      have : s2 ≠ 0 := by rcases hs2 with h | h <;> rw [h] <;> norm_num
      exact Or.inl (atc (by have := (mul_eq_zero.1 z).resolve_left this; linarith))
    · rw [pnt_cross hor] at e
      have key := line_eq P d d0 d1 (B := across P (j+1)) (B' := across P j') (k := off P (j+1)) (k' := off P j')
        (-(s1 * (1 - Real.sin (π * x / 2))))
        (by rw [abs_neg]; exact (bend _ _ hs1 (by linarith) (by linarith)).trans (by norm_num))
        (off_off P _) (off_off P _) (by linear_combination e.1)
      have z : s1 * (1 - Real.sin (π * x / 2)) = 0 := neg_eq_zero.1 key.2.2
      have : s1 ≠ 0 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
      exact Or.inr (ats (by have := (mul_eq_zero.1 z).resolve_left this; linarith))
  rcases ends01 with rfl | rfl
  · have e : g P d (j-1) 1 = g P d j' y := by rw [g_one, sub_add_cancel, ← g_zero]; exact eq
    rcases meet_straight P d d0 d1 (j-1) j' a1 h' 1 y ⟨zero_le_one, le_rfl⟩ hy e with
      ⟨m, a, b⟩ | ⟨m, a, -, -⟩ | ⟨m, -, b, -⟩ | ⟨-, -, -, -, b, -⟩
    · exact Or.inr (Or.inr (Or.inl ⟨-m, by rw [a, neg_mul]; ring, rfl, b⟩))
    · have : j' = j + m * Nn P := by rw [a]; ring
      rw [this, Arc_per] at h'
      exact absurd h h'
    · exact absurd b one_ne_zero
    · exact absurd b.2 (lt_irrefl _)
  · have e : g P d (j+1) 0 = g P d j' y := by rw [g_zero, ← g_one]; exact eq
    rcases meet_straight P d d0 d1 (j+1) j' a2 h' 0 y ⟨le_rfl, zero_le_one⟩ hy e with
      ⟨m, a, b⟩ | ⟨m, -, b, -⟩ | ⟨m, a, -, -⟩ | ⟨-, -, -, -, b, -⟩
    · exact Or.inr (Or.inl ⟨m, a, rfl, b⟩)
    · exact absurd b zero_ne_one
    · have : j' = j + (-m) * Nn P := by rw [neg_mul]; omega
      rw [this, Arc_per] at h'
      exact absurd h h'
    · exact absurd b.1 (lt_irrefl _)

/-! ### Two arcs -/

theorem lim_long (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (h : ¬Arc P j) (c : ¬Conn P j) :
    2 * (d * unit P) < lim P d j 1 - lim P d j 0 := by
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  rcases kinds P j h with k | ⟨-, k⟩
  · exact absurd k c
  rcases k with p | ⟨p, t⟩ | ⟨p, t⟩ | ⟨p, t⟩
  · obtain ⟨a, b⟩ := lim0 P d j p
    rw [a, b]
    split_ifs
    · linarith
    · rcases eps_cases (H P (j/6)) with e | e <;> rw [e] <;> linarith
    · linarith
  · rw [limS P d j p t, limS P d j p t]; linarith
  · have p0 : j % 6 ≠ 0 := by omega
    rw [limC P d j p0 t, limC P d j p0 t]
    have : (eps (H P (j/6+1)) : ℝ) * (d * ρ P (j/6)) + d * unit P ≤ 1/20 := by
      rcases eps_cases (H P (j/6+1)) with e | e <;> rw [e] <;> linarith
    linarith
  · have p0 : j % 6 ≠ 0 := by omega
    have p2 : j % 6 ≠ 2 := by omega
    rw [limR P d j p0 t p2, limR P d j p0 t p2]
    linarith

theorem run_mono (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (a b : ℤ) (ha : ¬Arc P a) (ca : ¬Conn P a) (hb : ¬Arc P b)
    (cb : ¬Conn P b) (run : ∀ i : ℤ, 0 ≤ i → i ≤ own P b - own P a → step P (own P a + i) = step P (own P a)) :
    ∀ m, a ≤ m → m ≤ b → (own P a : ℝ) + lim P d a 0 ≤ own P m + lim P d m 0 := by
  have ch := run_chain P d a b ha ca hb cb run
  intro m am
  induction m, am using Int.le_induction with
  | base => exact fun _ => le_rfl
  | succ m am ih =>
    intro mb
    obtain ⟨sm, nm, -⟩ := ch m am (by omega)
    have j := (ch (m+1) (by omega) mb).2.2 (by omega)
    rw [add_sub_cancel_right] at j
    have l := lim_lt P d d0 d1 m sm nm
    have := ih (by omega)
    linarith

/-- no line carries a piece that runs into a corner and a piece that leaves the same corner -/
theorem no_reverse (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j j' : ℤ) (h : Arc P j) (h' : Arc P j')
    (c : ¬Conn P (j-1)) (c' : ¬Conn P (j'+1)) (hor : Hor P (j-1) ↔ Hor P (j'+1))
    (eoff : off P (j-1) = off P (j'+1))
    (close : |((along P (j'+1) : ℝ) + sgl P (j'+1) * lim P d (j'+1) 0)
        - ((along P (j-1) : ℝ) + sgl P (j-1) * lim P d (j-1) 1)| ≤ 2 * (d * unit P)) : False := by
  obtain ⟨a1, -, -, -⟩ := arc_lines P j h
  obtain ⟨-, a2, -, -⟩ := arc_lines P j' h'
  obtain ⟨m, D, ob, hs, sg, al⟩ := line_run P d (j-1) (j'+1) c c' hor eoff
  have sub : j' + 1 - m * Nn P = (j'+1) + (-m) * Nn P := by ring
  set b := j' + 1 - m * Nn P with hb
  set a := j - 1 with ha
  have sb : ¬Arc P b := by rw [sub, Arc_per]; exact a2
  have cb : ¬Conn P b := by rw [sub, Conn_per]; exact c'
  have lb : lim P d b 0 = lim P d (j'+1) 0 := by rw [sub, lim_per]
  have ab : along P b = along P (j'+1) := by rw [sub, along_per]
  have sgb : sgl P b = sgl P (j'+1) := by rw [sub, sgl_per]
  rw [← ab, ← sgb, ← lb, sg, al] at close
  have diff : ((along P a + sgl P a * D : ℤ) : ℝ) + sgl P a * lim P d b 0
        - ((along P a : ℝ) + sgl P a * lim P d a 1)
      = sgl P a * (((own P b : ℝ) + lim P d b 0) - ((own P a : ℝ) + lim P d a 1)) := by
    rw [ob]; push_cast; ring
  have s1 : |(sgl P a : ℝ)| = 1 := by rcases sgl_cases P a with k | k <;> rw [k] <;> simp
  rw [diff, abs_mul, s1, one_mul] at close
  rcases lt_or_ge a b with l | l
  · have mono : own P a ≤ own P b := by
      rw [own_nc P a c, own_nc P b cb]
      split <;> split <;> omega
    have := (run_chain P d a b a1 c sb cb (fun i i0 i1 => hs i (by omega) (by omega)) (a+1) (by omega) (by omega)).1
    rw [ha, sub_add_cancel] at this
    exact this h
  · have mono : own P b ≤ own P a := by
      rw [own_nc P a c, own_nc P b cb]
      split <;> split <;> omega
    have run : ∀ i : ℤ, 0 ≤ i → i ≤ own P a - own P b → step P (own P b + i) = step P (own P b) := by
      intro i i0 i1
      have x := hs (D + i) (by omega) (by omega)
      have y := hs D (min_le_right _ _) (le_max_right _ _)
      rw [ob, add_assoc, x, y]
    have m1 := run_mono P d d0 d1 b a sb cb a1 c run a l le_rfl
    have long := lim_long P d d0 d1 a a1 c
    have := (abs_le.1 close).1
    linarith

theorem arcs_parallel (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j j' : ℤ) (h : Arc P j) (h' : Arc P j') (x y : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (eq : g P d j x = g P d j' y)
    (hor : Hor P (j-1) ↔ Hor P (j'-1)) : Res P j x j' y := by
  obtain ⟨a1, a2, -, -⟩ := arc_lines P j h
  obtain ⟨b1, b2, -, -⟩ := arc_lines P j' h'
  obtain ⟨flip, s1, s2, hs1, hs2, fm⟩ := arc_form P d j h
  obtain ⟨flip', t1, t2, ht1, ht2, fm'⟩ := arc_form P d j' h'
  obtain ⟨sn0, sn1, cs0, cs1, atc, ats⟩ := angle x hx
  obtain ⟨sn0', sn1', cs0', cs1', atc', ats'⟩ := angle y hy
  have e := eq
  rw [fm, fm'] at e
  have two : ∀ (s t u v : ℝ), s = 1 ∨ s = -1 → t = 1 ∨ t = -1 → 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      |s * u| + |t * v| ≤ 2 := fun s t u v hs ht a b c e => by
    have := bend s u hs a b
    have := bend t v ht c e
    linarith
  rw [pnt_congr hor, pnt_inj] at e
  obtain ⟨e1, e2⟩ := e
  have k1 := line_eq P d d0 d1 (B := across P (j+1)) (B' := across P (j'+1)) (k := off P (j+1))
    (k' := off P (j'+1)) (t1 * (1 - Real.sin (π * y / 2)) - s1 * (1 - Real.sin (π * x / 2)))
    ((abs_sub _ _).trans (two _ _ _ _ ht1 hs1 (by linarith) (by linarith) (by linarith) (by linarith)))
    (off_off P _) (off_off P _) (by linear_combination e1)
  have k2 := line_eq P d d0 d1 (B := across P (j-1)) (B' := across P (j'-1)) (k := off P (j-1))
    (k' := off P (j'-1)) (s2 * (1 - Real.cos (π * x / 2)) - t2 * (1 - Real.cos (π * y / 2)))
    ((abs_sub _ _).trans (two _ _ _ _ hs2 ht2 (by linarith) (by linarith) (by linarith) (by linarith)))
    (off_off P _) (off_off P _) (by linear_combination e2)
  have z1 : t1 * (1 - Real.sin (π * y / 2)) = s1 * (1 - Real.sin (π * x / 2)) := by linarith [k1.2.2]
  have same : Real.sin (π * x / 2) = Real.sin (π * y / 2) := by
    have a : ∀ s u : ℝ, s = 1 ∨ s = -1 → 0 ≤ u → |s * u| = u := fun s u hs hu => by
      rcases hs with k | k <;> rw [k] <;> simp [abs_of_nonneg hu]
    have := congrArg abs z1
    rw [a _ _ ht1 (by linarith), a _ _ hs1 (by linarith)] at this
    linarith
  have xy : x = y := sin_inj x y hx hy same
  subst xy
  rcases eq_or_lt_of_le hx.2 with x1 | x1
  · subst x1
    have ee : g P d (j+1) 0 = g P d (j'+1) 0 := by rw [g_zero, g_zero, ← g_one, ← g_one]; exact eq
    rcases meet_straight P d d0 d1 (j+1) (j'+1) a2 b2 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ee with
      ⟨m, a, -⟩ | ⟨m, -, b, -⟩ | ⟨m, -, -, b⟩ | ⟨-, -, -, -, b, -⟩
    · exact Or.inl ⟨m, by omega, rfl⟩
    · exact absurd b zero_ne_one
    · exact absurd b zero_ne_one
    · exact absurd b.1 (lt_irrefl _)
  · have lt1 : Real.sin (π * x / 2) < 1 := lt_of_le_of_ne sn1 fun c => x1.ne (ats c)
    have ss : t1 = s1 := mul_right_cancel₀ (show 1 - Real.sin (π * x / 2) ≠ 0 by linarith) z1
    have ee : g P d (j-1) 1 = g P d (j'-1) 1 := by
      rw [g_one, g_one, sub_add_cancel, sub_add_cancel, ← g_zero, ← g_zero, fm, fm', pnt_congr hor,
        k1.1, k1.2.1, k2.1, k2.2.1, ss]
      simp
    rcases meet_straight P d d0 d1 (j-1) (j'-1) a1 b1 1 1 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ ee with
      ⟨m, a, -⟩ | ⟨m, -, -, b⟩ | ⟨m, -, b, -⟩ | ⟨-, -, -, -, b, -⟩
    · exact Or.inl ⟨m, by omega, rfl⟩
    · exact absurd b one_ne_zero
    · exact absurd b one_ne_zero
    · exact absurd b.2 (lt_irrefl _)

theorem twice (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j j' : ℤ) (h : Arc P j) (h' : Arc P j')
    (c : ¬Conn P (j-1)) (eoff : off P (j-1) = off P (j'+1)) (hor : Hor P (j-1) ↔ Hor P (j'+1))
    (ac : across P (j+1) = across P (j'-1)) (oc : off P (j+1) = off P (j'-1)) : False := by
  have du : 0 < d * unit P := mul_pos d0 (unit_pos P)
  obtain ⟨a1, -, -, -⟩ := arc_lines P j h
  obtain ⟨-, b2, -, -⟩ := arc_lines P j' h'
  obtain ⟨-, s1, s2, hs1, -, fm⟩ := arc_form P d j h
  obtain ⟨flip', t1, t2, -, ht2, fm'⟩ := arc_form P d j' h'
  have c' : ¬Conn P (j'+1) := fun k => by
    have a := (off_mod P (j-1)).2 c
    have b := (off_mod P (j'+1)).1 k
    omega
  refine no_reverse P d d0 d1 j j' h h' c c' hor eoff ?_
  have first : (along P (j-1) : ℝ) + sgl P (j-1) * lim P d (j-1) 1
      = (across P (j+1) : ℝ) + d * unit P * off P (j+1) - s1 * (d * unit P) := by
    have u : g P d (j-1) 1 = g P d j 0 := by rw [g_one, g_zero, sub_add_cancel]
    rw [form P d (j-1) a1, fm, pnt_inj] at u
    rw [u.1]; simp
  have second : (along P (j'+1) : ℝ) + sgl P (j'+1) * lim P d (j'+1) 0
      = (across P (j'-1) : ℝ) + d * unit P * off P (j'-1) + t2 * (d * unit P) := by
    have u : g P d (j'+1) 0 = g P d j' 1 := by rw [g_zero, g_one]
    have nh : ¬(Hor P (j'+1) ↔ Hor P (j'-1)) := fun k =>
          have nb : ¬Hor P (j'-1) := fun b => flip'.1 (k.2 b) b
          nb (k.1 (flip'.2 nb))
    rw [form P d (j'+1) b2, fm', pnt_cross nh] at u
    rw [u.1]; simp
  rw [first, second, ac, oc, show ∀ A : ℝ, A + t2 * (d * unit P) - (A - s1 * (d * unit P))
      = (t2 + s1) * (d * unit P) from fun A => by ring, abs_mul, abs_of_pos du]
  refine mul_le_mul_of_nonneg_right ?_ du.le
  rcases ht2 with a | a <;> rcases hs1 with b | b <;> rw [a, b] <;> norm_num

theorem two_bends (s t u v : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (u0 : 0 ≤ u) (u1 : u ≤ 1) (v0 : 0 ≤ v)
    (v1 : v ≤ 1) : |s * u| + |t * v| ≤ 2 := by
  have := bend s u hs u0 u1
  have := bend t v ht v0 v1
  linarith

/-- two corners met crosswise lie on the same two lines -/
theorem cross_lines (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j j' : ℤ) (s1 t2 s2 t1 u v w z : ℝ)
    (hs1 : s1 = 1 ∨ s1 = -1) (ht2 : t2 = 1 ∨ t2 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (ht1 : t1 = 1 ∨ t1 = -1)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) (w0 : 0 ≤ w) (w1 : w ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (e1 : (across P (j+1) : ℝ) + d * unit P * off P (j+1) - s1 * (d * unit P) * u
      = (across P (j'-1) : ℝ) + d * unit P * off P (j'-1) + t2 * (d * unit P) * v)
    (e2 : (across P (j-1) : ℝ) + d * unit P * off P (j-1) + s2 * (d * unit P) * w
      = (across P (j'+1) : ℝ) + d * unit P * off P (j'+1) - t1 * (d * unit P) * z) :
    (across P (j+1) = across P (j'-1) ∧ off P (j+1) = off P (j'-1)) ∧
      (across P (j-1) = across P (j'+1) ∧ off P (j-1) = off P (j'+1)) := by
  have k1 := line_eq P d d0 d1 (B := across P (j+1)) (B' := across P (j'-1)) (k := off P (j+1))
    (k' := off P (j'-1)) (-(s1 * u) - t2 * v)
    (by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      exact two_bends _ _ _ _ hs1 ht2 u0 u1 v0 v1)
    (off_off P _) (off_off P _) (by linear_combination e1)
  have k2 := line_eq P d d0 d1 (B := across P (j-1)) (B' := across P (j'+1)) (k := off P (j-1))
    (k' := off P (j'+1)) (s2 * w + t1 * z)
    ((abs_add_le _ _).trans (two_bends _ _ _ _ hs2 ht1 w0 w1 z0 z1))
    (off_off P _) (off_off P _) (by linear_combination e2)
  exact ⟨⟨k1.1, k1.2.1⟩, k2.1, k2.2.1⟩

theorem arcs_cross (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j j' : ℤ) (h : Arc P j) (h' : Arc P j') (x y : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (eq : g P d j x = g P d j' y)
    (hor : ¬(Hor P (j-1) ↔ Hor P (j'-1))) : False := by
  obtain ⟨flip, s1, s2, hs1, hs2, fm⟩ := arc_form P d j h
  obtain ⟨flip', t1, t2, ht1, ht2, fm'⟩ := arc_form P d j' h'
  obtain ⟨sn0, sn1, cs0, cs1, -, -⟩ := angle x hx
  obtain ⟨sn0', sn1', cs0', cs1', -, -⟩ := angle y hy
  have e := eq
  rw [fm, fm', pnt_cross hor] at e
  obtain ⟨k1, k2⟩ := cross_lines P d d0 d1 j j' s1 t2 s2 t1 (1 - Real.sin (π * x / 2))
    (1 - Real.cos (π * y / 2)) (1 - Real.cos (π * x / 2)) (1 - Real.sin (π * y / 2)) hs1 ht2 hs2 ht1
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) e.1 e.2
  have h1 : Hor P (j-1) ↔ Hor P (j'+1) :=
    ⟨fun a => flip'.2 fun b => hor ⟨fun _ => b, fun _ => a⟩,
      fun c => by_contra fun a => hor ⟨fun x => absurd x a, fun y => absurd y (flip'.1 c)⟩⟩
  have h2 : Hor P (j'-1) ↔ Hor P (j+1) :=
    ⟨fun b => flip.2 fun a => hor ⟨fun _ => b, fun _ => a⟩,
      fun c => by_contra fun b => hor ⟨fun a => absurd a (flip.1 c), fun x => absurd x b⟩⟩
  by_cases c : Conn P (j-1)
  · have c' : ¬Conn P (j'-1) := by
      intro k
      have oc := (off_mod P (j'-1)).1 k
      have oa := (off_mod P (j-1)).1 c
      -- both lines of the corner would be connectors
      have nc : ¬Conn P (j+1) := by
        intro z
        have p := c.2
        have q := z.2
        omega
      have ob := (off_mod P (j+1)).2 nc
      rw [k1.2] at ob
      omega
    exact twice P d d0 d1 j' j h' h c' k1.2.symm h2 k2.1.symm k2.2.symm
  · exact twice P d d0 d1 j j' h h' c k2.2 h1 k1.1 k1.2

theorem meet_arcs (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j j' : ℤ) (h : Arc P j) (h' : Arc P j') (x y : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (eq : g P d j x = g P d j' y) : Res P j x j' y := by
  by_cases hor : Hor P (j-1) ↔ Hor P (j'-1)
  · exact arcs_parallel P d d0 d1 j j' h h' x y hx hy eq hor
  · exact (arcs_cross P d d0 d1 j j' h h' x y hx hy eq hor).elim

/-! ### All double points -/

/-- two parameters with the same shadow are the same point of the chain of pieces, or a crossing of two
perpendicular straight pieces whose levels differ by at least 1 -/
theorem meet (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j j' : ℤ) (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (eq : g P d j x = g P d j' y) : Res P j x j' y := by
  by_cases h : Arc P j <;> by_cases h' : Arc P j'
  · exact meet_arcs P d d0 d1 j j' h h' x y hx hy eq
  · exact meet_arc_straight P d d0 d1 j j' h h' x y hx hy eq
  · exact Res_symm P (meet_arc_straight P d d0 d1 j' j h' h y x hy hx eq.symm)
  · exact meet_straight P d d0 d1 j j' h h' x y hx hy eq

end Sharp
end Lattice
