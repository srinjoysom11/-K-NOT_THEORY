/- **Where two pieces of the curve can meet.** If the joints on one face have different offsets, the straight segments
(*chords*) between the face points behave as segments between points on the sides of a square. If in addition the
turns at the ends are small against the distances between the face points and the chords (`Clear`), two pieces meet
only where both are straight. So the double points of the curve are the crossing points of the chords. -/
import Lattice.CutEnd
import Lattice.CutIso

open Ropelength Real Set

namespace Lattice
namespace Cut

open Sharp (cell)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n) (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100)

/-- the cross product of two complex numbers, seen as vectors -/
def cr (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- the point of the chord `j` with parameter `β` -/
noncomputable def pc (j : ℤ) (β : ℝ) : ℂ := Fp P o (j-1) + Dv P o j * (β:ℂ)

/-- different joints have different points -/
def Sepd : Prop := ∀ j k, Fp P o j = Fp P o k → (N P : ℤ) ∣ k - j

theorem pc_zero (j : ℤ) : pc P o j 0 = Fp P o (j-1) := by unfold pc; simp
theorem pc_one (j : ℤ) : pc P o j 1 = Fp P o j := by unfold pc Dv; push_cast; ring

include small in
theorem Dv_ne (j : ℤ) : Dv P o j ≠ 0 := by
  intro c
  have := Dv_long P o small j
  rw [c, norm_zero] at this; norm_num at this

include small in
theorem Dv_short (j : ℤ) : ‖Dv P o j‖ ≤ 2 := by
  have a := Dv_near P o small j
  have b := (axis_facts _ _ (cin_hor P (p P j)) (cout_hor P (p P j)) (piece_dirs P j)).2
  have := norm_sub_norm_le (Dv P o j) ((u (cout P (p P j)) - u (cin P (p P j))) / 2)
  linarith

include small in
/-- there is more than one piece -/
theorem not_one : ¬(N P : ℤ) ∣ 1 := by
  intro h
  have N0 : (0:ℤ) < N P := by exact_mod_cast N_pos P
  have one : (N P : ℤ) = 1 := Int.eq_one_of_dvd_one N0.le h
  -- then the two ends of a piece are one point
  have : Fp P o 1 = Fp P o 0 := by
    have q : Function.Periodic (Fp P o) (N P : ℤ) → Fp P o 1 = Fp P o 0 := fun per => by
      have := per 0
      rwa [zero_add, one] at this
    have p1 : p P 1 = p P 0 + Sharp.K P := by
      have := p_per P 0
      rwa [zero_add, one] at this
    have o1 : o 1 = o 0 ∨ o 1 ≠ o 0 := em _
    have m : mid P (p P 1) = mid P (p P 0) := by rw [p1, mid_per]
    have c : cin P (p P 1) = cin P (p P 0) := by rw [p1, cin_per]
    have d : cout P (p P 1) = cout P (p P 0) := by rw [p1, cout_per]
    have a := mid_entry P 1
    rw [sub_self] at a
    have s : S P (p P 1) = S P (p P 0) := by rw [p1]; unfold S site; rw [Sharp.cell_per]
    rw [s, c] at a
    unfold mid at a
    have : u (cout P (p P 0)) = u (cin P (p P 0)) := by linear_combination 2 * a
    have inj : ∀ x y : Step, x.val < 4 → y.val < 4 → x ≠ y → u x ≠ u y := by
      intro x y hx hy ne e
      have := dot_u_self hx
      rcases dot_u_ne hx hy ne.symm with k | k <;> rw [← e] at k <;> linarith
    exact absurd this (inj _ _ (cout_hor P _) (cin_hor P _) (piece_dirs P 0).symm)
  exact Dv_ne P o small 1 (by unfold Dv; rw [sub_self, this, sub_self])

/-! ### The chords inside the square -/

/-- the start of a chord lies on the side of its square by which the cell is entered -/
theorem Fp_start (j : ℤ) : Fp P o (j-1) = S P (p P j) + u (cin P (p P j)) / 2
    + (o (j-1) : ℂ) * tau (cin P (p P j)) := by
  obtain ⟨-, -, -, -, F0⟩ := Fp_entry P o j
  exact F0

theorem Fp_end (j : ℤ) : Fp P o j = S P (p P j) + u (cout P (p P j)) / 2 + (o j : ℂ) * tau (cout P (p P j)) := rfl

/-- a side point against the four directions of the square -/
theorem side_dot {s d : Step} (hs : s.val < 4) (hd : d.val < 4) {r : ℝ} (hr : |r| ≤ 1/100) :
    (d = s → dt (u s / 2 + (r:ℂ) * tau s) (u d) = 1/2) ∧
      (d ≠ s → dt (u s / 2 + (r:ℂ) * tau s) (u d) ≤ 1/100) := by
  have e2 : u s / 2 = u s * ((1/2 : ℝ) : ℂ) := by push_cast; ring
  rw [dot_add_left, e2, dot_real_mul, dot_real_mul']
  constructor
  · intro k; rw [k, dot_u_self hs, dot_tau_self hs]; ring
  · intro k
    have a : dt (u s) (u d) ≤ 0 := by
      rcases dot_u_ne hs hd k with h | h <;> rw [h] <;> norm_num
    have b : r * dt (tau s) (u d) ≤ 1/100 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (dot_tau_le s hd)) hr
    linarith

include small in
theorem side_dot_le {s d : Step} (hs : s.val < 4) (hd : d.val < 4) (j : ℤ) :
    dt (u s / 2 + (o j : ℂ) * tau s) (u d) ≤ 1/2 := by
  by_cases k : d = s
  · rw [(side_dot hs hd (small j)).1 k]
  · exact ((side_dot hs hd (small j)).2 k).trans (by norm_num)

include small in
/-- the inner points of a chord are inside the square -/
theorem inside_pc (j : ℤ) {β : ℝ} (β0 : 0 < β) (β1 : β < 1) : Inside P (p P j) (pc P o j β) := by
  intro d hd
  have eh : (cin P (p P j)).val < 4 := cin_hor P _
  have sh : (cout P (p P j)).val < 4 := cout_hor P _
  have es : cin P (p P j) ≠ cout P (p P j) := piece_dirs P j
  have e : pc P o j β - S P (p P j)
      = (u (cin P (p P j)) / 2 + (o (j-1) : ℂ) * tau (cin P (p P j))) * ((1-β : ℝ) : ℂ)
        + (u (cout P (p P j)) / 2 + (o j : ℂ) * tau (cout P (p P j))) * (β : ℂ) := by
    unfold pc Dv
    rw [Fp_start P o j, Fp_end P o j]; push_cast; ring
  rw [e, dot_add_left, dot_real_mul, dot_real_mul]
  have a := side_dot_le o small eh hd (j-1)
  have b := side_dot_le o small sh hd j
  by_cases k : d = cin P (p P j)
  · have c := (side_dot sh hd (small j)).2 (fun x => es (k.symm.trans x))
    nlinarith
  · have c := (side_dot eh hd (small (j-1))).2 k
    nlinarith

theorem Fp_not_inside (small : ∀ j, |o j| ≤ 1/100) (q m : ℤ) : ¬Inside P q (Fp P o m) :=
  face_not_inside P q (p P m) (small m)

include small in
/-- a face point lies on a chord only at one of its ends -/
theorem seg_face (sep : Sepd P o) {k m : ℤ} {β : ℝ} (β0 : 0 ≤ β) (β1 : β ≤ 1) (e : pc P o k β = Fp P o m) :
    (N P : ℤ) ∣ m - (k-1) ∨ (N P : ℤ) ∣ m - k := by
  rcases eq_or_lt_of_le β0 with z | z
  · rw [← z, pc_zero] at e; exact Or.inl (sep _ _ e)
  rcases eq_or_lt_of_le β1 with y | y
  · rw [y, pc_one] at e; exact Or.inr (sep _ _ e)
  exact absurd (e ▸ inside_pc P o small k z y) (Fp_not_inside P o small _ m)

include small in
theorem pc_site {j k : ℤ} {β γ : ℝ} (β0 : 0 < β) (β1 : β < 1) (γ0 : 0 < γ) (γ1 : γ < 1)
    (e : pc P o j β = pc P o k γ) : site P (p P j) = site P (p P k) :=
  inside_site P (inside_pc P o small j β0 β1) (e ▸ inside_pc P o small k γ0 γ1)

include small in
/-- two chords that follow each other meet only at their common end -/
theorem pc_next (sep : Sepd P o) {j : ℤ} (two : ¬(N P : ℤ) ∣ 2) {β γ : ℝ} (β1 : β < 1) (γ0 : 0 < γ) :
    pc P o j β ≠ pc P o (j+1) γ := by
  intro e
  have one := not_one P o small
  have no : ∀ a : ℤ, (a = 1 ∨ a = -1) → ¬(N P : ℤ) ∣ a := fun a h d => by
    rcases h with h | h <;> rw [h] at d
    · exact one d
    · exact one (dvd_neg.1 d)
  have no2 : ∀ a : ℤ, (a = 2 ∨ a = -2) → ¬(N P : ℤ) ∣ a := fun a h d => by
    rcases h with h | h <;> rw [h] at d
    · exact two d
    · exact two (dvd_neg.1 d)
  set r : ℝ := (1-β)/γ with hr
  have r0 : 0 < r := div_pos (by linarith) γ0
  have gr : (γ:ℂ) * (r:ℂ) = 1 - (β:ℂ) := by
    have : γ * r = 1 - β := by rw [hr]; field_simp
    exact_mod_cast this
  have γne : (γ:ℂ) ≠ 0 := by exact_mod_cast γ0.ne'
  have F1 : Fp P o (j+1) = Fp P o j + (r:ℂ) * (Fp P o (j-1) - Fp P o j) := by
    have E := e
    unfold pc Dv at E
    rw [add_sub_cancel_right] at E
    refine mul_left_cancel₀ γne ?_
    linear_combination -E - (Fp P o (j-1) - Fp P o j) * gr
  rcases le_or_gt r 1 with c | c
  · have : pc P o j (1-r) = Fp P o (j+1) := by
      rw [F1]; unfold pc Dv; push_cast; ring
    rcases seg_face P o small sep (by linarith) (by linarith) this with d | d
    · exact no2 _ (Or.inl (by ring)) d
    · exact no _ (Or.inl (by ring)) d
  · have rne : (r:ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    have : pc P o (j+1) r⁻¹ = Fp P o (j-1) := by
      unfold pc Dv
      rw [add_sub_cancel_right, F1]
      push_cast; field_simp; ring
    rcases seg_face P o small sep (inv_pos.2 r0).le (inv_le_one_of_one_le₀ c.le) this with d | d
    · exact no _ (Or.inr (by ring)) d
    · exact no2 _ (Or.inr (by ring)) d

include small in
/-- two chords with four different ends and a common inner point are not parallel -/
theorem pc_cr (sep : Sepd P o) {j k : ℤ} {β γ : ℝ} (β0 : 0 < β) (β1 : β < 1) (γ0 : 0 < γ) (γ1 : γ < 1)
    (a : ¬(N P : ℤ) ∣ (k-1) - (j-1)) (b : ¬(N P : ℤ) ∣ (k-1) - j) (c : ¬(N P : ℤ) ∣ k - (j-1))
    (d : ¬(N P : ℤ) ∣ k - j) (e : pc P o j β = pc P o k γ) : cr (Dv P o j) (Dv P o k) ≠ 0 := by
  intro h
  have dj := Dv_ne P o small j
  have dk := Dv_ne P o small k
  obtain ⟨r, hr⟩ : ∃ r : ℝ, Dv P o k = (r:ℂ) * Dv P o j := by
    have ne : (Dv P o j).re^2 + (Dv P o j).im^2 ≠ 0 := by
      intro z
      have a : (Dv P o j).re = 0 := by nlinarith [sq_nonneg (Dv P o j).im, sq_nonneg (Dv P o j).re]
      have b : (Dv P o j).im = 0 := by nlinarith [sq_nonneg (Dv P o j).im, sq_nonneg (Dv P o j).re]
      exact dj (Complex.ext a b)
    refine ⟨((Dv P o k).re * (Dv P o j).re + (Dv P o k).im * (Dv P o j).im)
      / ((Dv P o j).re^2 + (Dv P o j).im^2), ?_⟩
    unfold cr at h
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, div_mul_eq_mul_div, eq_div_iff ne]
      linear_combination (Dv P o j).im * (-h)
    · rw [Complex.im_ofReal_mul, div_mul_eq_mul_div, eq_div_iff ne]
      linear_combination (Dv P o j).re * h
  have r0 : r ≠ 0 := by
    intro z; rw [z] at hr; simp at hr; exact dk hr
  have E := e
  unfold pc at E
  rw [hr] at E
  -- the ends of the chord `k` on the line of the chord `j`
  have A : pc P o j (β - γ * r) = Fp P o (k-1) := by
    unfold pc; push_cast; linear_combination E
  have B : pc P o j (β + (1-γ) * r) = Fp P o k := by
    have : Fp P o k = Fp P o (k-1) + Dv P o k := by unfold Dv; ring
    rw [this, hr]
    unfold pc; push_cast; linear_combination E
  have outA : ¬(0 ≤ β - γ * r ∧ β - γ * r ≤ 1) := fun ⟨x, y⟩ => by
    rcases seg_face P o small sep x y A with h | h
    · exact a h
    · exact b h
  have outB : ¬(0 ≤ β + (1-γ) * r ∧ β + (1-γ) * r ≤ 1) := fun ⟨x, y⟩ => by
    rcases seg_face P o small sep x y B with h | h
    · exact c h
    · exact d h
  -- then the start of the chord `j` is inside the chord `k`
  set s : ℝ := γ - β / r with hs
  have C : pc P o k s = Fp P o (j-1) := by
    have sr : (s:ℂ) * (r:ℂ) = (γ:ℂ) * r - β := by
      have : s * r = γ * r - β := by rw [hs]; field_simp
      exact_mod_cast this
    unfold pc; rw [hr]; push_cast
    linear_combination -E + Dv P o j * sr
  have mem : 0 ≤ s ∧ s ≤ 1 := by
    have X : β - γ * r < 0 ∨ 1 < β - γ * r := by
      by_contra x; push_neg at x; exact outA ⟨x.1, x.2⟩
    have Y : β + (1-γ) * r < 0 ∨ 1 < β + (1-γ) * r := by
      by_contra x; push_neg at x; exact outB ⟨x.1, x.2⟩
    have key : s = -(β - γ * r) / r := by rw [hs]; field_simp; ring
    have key' : 1 - s = (β + (1-γ) * r - 0) / r := by rw [hs]; field_simp; ring
    have γr : ∀ z : ℝ, 0 < z → 0 < γ * z ∧ 0 < (1-γ) * z := fun z hz =>
      ⟨mul_pos γ0 hz, mul_pos (by linarith) hz⟩
    have γ0' : 0 < γ := γ0
    rcases lt_or_gt_of_ne r0 with g | g
    · obtain ⟨p1, p2⟩ := γr (-r) (by linarith)
      have x : 1 < β - γ * r := by
        rcases X with x | x
        · exfalso; linarith
        · exact x
      have y : β + (1-γ) * r < 0 := by
        rcases Y with y | y
        · exact y
        · exfalso; linarith
      constructor
      · rw [key]; exact div_nonneg_of_nonpos (by linarith) g.le
      · have : 0 ≤ 1 - s := by rw [key']; exact div_nonneg_of_nonpos (by linarith) g.le
        linarith
    · obtain ⟨p1, p2⟩ := γr r g
      have x : β - γ * r < 0 := by
        rcases X with x | x
        · exact x
        · exfalso; linarith
      have y : 1 < β + (1-γ) * r := by
        rcases Y with y | y
        · exfalso; linarith
        · exact y
      constructor
      · rw [key]; exact div_nonneg (by linarith) g.le
      · have : 0 ≤ 1 - s := by rw [key']; exact div_nonneg (by linarith) g.le
        linarith
  rcases seg_face P o small sep mem.1 mem.2 C with h | h
  · exact a (by rw [← neg_sub]; exact dvd_neg.2 h)
  · exact c (by rw [← neg_sub]; exact dvd_neg.2 h)

/-! ### The pieces -/

variable (δ : ℝ) (δ0 : 0 < δ) (δ4 : δ ≤ 1/200)

include δ0 small in
theorem g_near (j : ℤ) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : ‖g P o δ j x - pc P o j (Bb δ x)‖ ≤ 2 * δ :=
  G_near δ0 (norm_vt P o _) (norm_vt P o _) x0 x1

include δ0 δ4 small in
theorem g_start (j : ℤ) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ δ) : ‖g P o δ j x - Fp P o (j-1)‖ ≤ 6 * δ := by
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  have a := g_near P o small δ δ0 j x0 (by linarith : x ≤ 1)
  obtain ⟨b0, -, b2, -⟩ := Bb_bounds δ0 d4 x0 (by linarith : x ≤ 1)
  have c : ‖pc P o j (Bb δ x) - Fp P o (j-1)‖ ≤ 2 * (2 * δ) := by
    unfold pc
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg b0]
    exact mul_le_mul (Dv_short P o small j) (by linarith) b0 (by norm_num)
  have := norm_sub_le_norm_sub_add_norm_sub (g P o δ j x) (pc P o j (Bb δ x)) (Fp P o (j-1))
  linarith

include δ0 δ4 small in
theorem g_stop (j : ℤ) {x : ℝ} (x0 : 1 - δ ≤ x) (x1 : x ≤ 1) : ‖g P o δ j x - Fp P o j‖ ≤ 6 * δ := by
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  have a := g_near P o small δ δ0 j (by linarith : 0 ≤ x) x1
  obtain ⟨-, b1, -, b3⟩ := Bb_bounds δ0 d4 (by linarith : 0 ≤ x) x1
  have c : ‖pc P o j (Bb δ x) - Fp P o j‖ ≤ 2 * (2 * δ) := by
    have e : pc P o j (Bb δ x) - Fp P o j = -(Dv P o j * ((1 - Bb δ x : ℝ) : ℂ)) := by
      unfold pc Dv; push_cast; ring
    rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul (Dv_short P o small j) (by linarith) (by linarith) (by norm_num)
  have := norm_sub_le_norm_sub_add_norm_sub (g P o δ j x) (pc P o j (Bb δ x)) (Fp P o j)
  linarith

include δ0 δ4 small in
/-- a piece is simple -/
theorem g_inj (j : ℤ) {x y : ℝ} (x0 : 0 ≤ x) (xy : x < y) (y1 : y ≤ 1) : g P o δ j x ≠ g P o δ j y := by
  intro e
  have d100 : δ ≤ 1/100 := δ4.trans (by norm_num)
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  rcases le_or_gt y (2/3) with c | c
  · have := start_g P o small δ δ0 d100 j (s := 1) (Or.inl rfl) ⟨x0, by linarith⟩ ⟨by linarith, c⟩ xy
    simp only [e] at this
    exact lt_irrefl _ this
  rcases le_or_gt (1/3) x with c' | c'
  · have := end_g P o small δ δ0 d100 j (s := 1) (Or.inl rfl) ⟨c', by linarith⟩ ⟨by linarith, y1⟩ xy
    simp only [e] at this
    exact lt_irrefl _ this
  -- far apart along the segment
  have I := Ib_pos δ0 d4
  have far : 1/3 ≤ Bb δ y - Bb δ x := by
    have a : Bb δ x ≤ Bb δ (1/3) := by
      rcases eq_or_lt_of_le c'.le with h | h
      · rw [h]
      · exact (Bb_strict δ0 d4 x0 h (by norm_num)).le
    have b : Bb δ (2/3) ≤ Bb δ y := by
      rcases eq_or_lt_of_le c.le with h | h
      · rw [h]
      · exact (Bb_strict δ0 d4 (by norm_num) h y1).le
    have m : 1/3 ≤ Bb δ (2/3) - Bb δ (1/3) := by
      have s := intervalIntegral.integral_interval_sub_left (beta_int δ 0 (2/3)) (beta_int δ 0 (1/3))
      have v : ∫ u in (1/3:ℝ)..(2/3), beta δ u = 1/3 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun u hu => ?_]
        · norm_num
        · rw [uIcc_of_le (by norm_num)] at hu
          exact beta_mid δ0 (by linarith [hu.1]) (by linarith [hu.2])
      unfold Bb
      rw [div_sub_div_same, s, v, le_div_iff₀ I]
      have := (Ib_bounds δ0 d4).2
      linarith
    linarith
  have a := g_near P o small δ δ0 j x0 (by linarith : x ≤ 1)
  have b := g_near P o small δ δ0 j (by linarith : 0 ≤ y) y1
  have d : ‖pc P o j (Bb δ y) - pc P o j (Bb δ x)‖ ≤ 4 * δ := by
    rw [← e] at b
    have t := norm_sub_le_norm_sub_add_norm_sub (pc P o j (Bb δ y)) (g P o δ j x) (pc P o j (Bb δ x))
    rw [norm_sub_rev (pc P o j (Bb δ y)) (g P o δ j x)] at t
    linarith
  have f : pc P o j (Bb δ y) - pc P o j (Bb δ x) = Dv P o j * ((Bb δ y - Bb δ x : ℝ) : ℂ) := by
    unfold pc; push_cast; ring
  rw [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at d
  have := mul_le_mul (Dv_long P o small j) far (by norm_num) (norm_nonneg _)
  linarith

include δ0 δ4 small in
/-- two pieces in one cube, at their common face: they meet only away from it -/
theorem adj (K : ℤ) (na : ¬Across P K) {s t : ℝ} (s0 : δ ≤ s) (s1 : s < 1) (t0 : 0 < t) (t1 : t ≤ 1 - δ)
    (e : g P o δ K s = g P o δ (K+1) t) : s ≤ 1 - δ ∧ δ ≤ t := by
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  set h := cout P (p P K) with hh
  have hh4 : h.val < 4 := cout_hor P _
  have c1 : cin P (p P (K+1)) = h := (entry_face P K).resolve_left na
  have SS : S P (p P (K+1)) = S P (p P K) := by
    have m := mid_entry P (K+1)
    rw [add_sub_cancel_right, c1] at m
    unfold mid at m
    linear_combination -m
  set F := Fp P o K with hF
  set w1 := Fp P o (K-1) - F with hw1
  set w2 := Fp P o (K+1) - F with hw2
  -- the depth of the other ends behind the face
  have FS : dt (F - S P (p P K)) (u h) = 1/2 := by
    have : F - S P (p P K) = u h / 2 + (o K : ℂ) * tau h := by rw [hF, Fp_end P o K, ← hh]; ring
    rw [this]; exact (side_dot hh4 hh4 (small K)).1 rfl
  have depth : ∀ z : ℂ, dt (z - S P (p P K)) (u h) ≤ 1/100 → 2/5 ≤ dt (z - F) (-u h) := by
    intro z hz
    have : z - F = (z - S P (p P K)) - (F - S P (p P K)) := by ring
    rw [dot_neg_right, this, dot_sub_left, FS]; linarith
  have r1 : 2/5 ≤ dt w1 (-u h) := by
    refine depth _ ?_
    have : Fp P o (K-1) - S P (p P K) = u (cin P (p P K)) / 2 + (o (K-1) : ℂ) * tau (cin P (p P K)) := by
      rw [Fp_start P o K]; ring
    rw [this]
    exact (side_dot (cin_hor P _) hh4 (small _)).2 (hh ▸ (piece_dirs P K).symm)
  have r2 : 2/5 ≤ dt w2 (-u h) := by
    refine depth _ ?_
    have : Fp P o (K+1) - S P (p P K) = u (cout P (p P (K+1))) / 2
        + (o (K+1) : ℂ) * tau (cout P (p P (K+1))) := by
      rw [Fp_end P o (K+1), SS]; ring
    rw [this]
    exact (side_dot (cout_hor P _) hh4 (small _)).2 fun x => piece_dirs P (K+1) (c1.trans x)
  set σ := sense P o K with hσ
  have vt_eq : vt P o K = (σ:ℂ) * tau h := by unfold vt; rw [if_neg na]
  set α := 1 - Bb δ s with hα
  set β := Bb δ t with hβ
  set a1 := Ab δ (1-s) with ha1
  set a2 := Ab δ t with ha2
  have α0 : 0 < α := by
    have := Bb_strict δ0 d4 (by linarith : 0 ≤ s) s1 le_rfl
    rw [Bb_one δ0 d4] at this; rw [hα]; linarith
  have L : g P o δ K s = F + w1 * (α:ℂ) - vt P o K * (a1:ℂ) := by
    unfold g G
    rw [Ab_far δ0 s0, hw1, hF, hα, ha1]; push_cast; ring
  have R : g P o δ (K+1) t = F + w2 * (β:ℂ) + vt P o K * (a2:ℂ) := by
    unfold g G
    rw [add_sub_cancel_right, Ab_far δ0 (x := 1-t) (by linarith), hw2, hF, hβ, ha2]; push_cast; ring
  rw [L, R, vt_eq] at e
  have E : w1 * (α:ℂ) - tau h * ((σ * a1 : ℝ) : ℂ) = w2 * (β:ℂ) + tau h * ((σ * a2 : ℝ) : ℂ) := by
    push_cast; linear_combination e
  have tu : dt (tau h) (-u h) = 0 := by rw [dot_neg_right, dot_tau_self hh4, neg_zero]
  have tt : dt (tau h) (tau h) = 1 := by rw [norm_sq_dot, norm_tau, one_pow]
  have e1 := congrArg (fun z => dt z (-u h)) E
  have e2 := congrArg (fun z => dt z (tau h)) E
  simp only [dot_sub_left, dot_add_left, dot_real_mul, tu, mul_zero, sub_zero, add_zero] at e1
  simp only [dot_sub_left, dot_add_left, dot_real_mul, tt, mul_one] at e2
  have mu1 : mu P o K (Fp P o (K-1)) = dt w1 (tau h) / dt w1 (-u h) := by
    unfold mu dt; rw [← hF, ← hh, ← hw1]
    congr 1 <;> simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring
  have mu2 : mu P o K (Fp P o (K+1)) = dt w2 (tau h) / dt w2 (-u h) := by
    unfold mu dt; rw [← hF, ← hh, ← hw2]
    congr 1 <;> simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring
  set m1 := dt w1 (tau h) / dt w1 (-u h) with hm1
  set m2 := dt w2 (tau h) / dt w2 (-u h) with hm2
  have q1 : dt w1 (tau h) = m1 * dt w1 (-u h) := by
    rw [hm1, div_mul_cancel₀]; exact (lt_of_lt_of_le (by norm_num) r1).ne'
  have q2 : dt w2 (tau h) = m2 * dt w2 (-u h) := by
    rw [hm2, div_mul_cancel₀]; exact (lt_of_lt_of_le (by norm_num) r2).ne'
  have key : α * dt w1 (-u h) * (m1 - m2) = σ * (a1 + a2) := by
    rw [q1, q2] at e2
    linear_combination e2 + m2 * (-e1)
  have a10 : 0 ≤ a1 := Ab_nonneg δ0 (by linarith)
  have a20 : 0 ≤ a2 := Ab_nonneg δ0 t0.le
  have P0 : 0 < α * dt w1 (-u h) := mul_pos α0 (lt_of_lt_of_le (by norm_num) r1)
  have zero : a1 + a2 = 0 := by
    have hs : σ = if m1 ≤ m2 then 1 else -1 := by rw [hσ]; unfold sense; rw [mu1, mu2]
    split at hs
    next le =>
      rw [hs, one_mul] at key
      have := mul_nonpos_of_nonneg_of_nonpos P0.le (show m1 - m2 ≤ 0 by linarith)
      linarith
    next gt =>
      rw [hs] at key
      have := mul_pos P0 (show 0 < m1 - m2 by linarith)
      linarith
  refine ⟨?_, ?_⟩
  · by_contra c
    have := Ab_pos δ0 (x := 1-s) (by linarith) (by linarith)
    rw [← ha1] at this; linarith
  · by_contra c
    have := Ab_pos δ0 (x := t) t0 (not_le.1 c)
    rw [← ha2] at this; linarith

/-- the turns at the ends are small against the distances from the face points to the chords -/
def Clear : Prop := ∀ (m k : ℤ) (β : ℝ), 0 ≤ β → β ≤ 1 → ‖Fp P o m - pc P o k β‖ ≤ 8 * δ →
  (N P : ℤ) ∣ m - (k-1) ∨ (N P : ℤ) ∣ m - k

include δ0 δ4 small in
/-- **Two pieces meet only where both are straight.** -/
theorem middle (clear : Clear P o δ) (per : Function.Periodic o (N P)) {j k : ℤ} (ne : ¬(N P : ℤ) ∣ k - j)
    {s t : ℝ} (s0 : 0 < s) (s1 : s < 1) (t0 : 0 < t) (t1 : t < 1) (e : g P o δ j s = g P o δ k t) :
    δ ≤ s ∧ s ≤ 1 - δ := by
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  have d100 : δ ≤ 1/100 := δ4.trans (by norm_num)
  have same : site P (p P j) = site P (p P k) :=
    inside_site P (g_inside P o small δ δ0 d100 j s0 s1) (e ▸ g_inside P o small δ δ0 d100 k t0 t1)
  have B := Bb_bounds δ0 d4 t0.le t1.le
  have gk : ∀ m : ℤ, (N P : ℤ) ∣ k - m → g P o δ k = g P o δ m := by
    intro m ⟨q, hq⟩
    have pg : Function.Periodic (g P o δ) (N P : ℤ) := fun x => g_per P o δ per x
    have := pg.int_mul q m
    simp only [Int.cast_id] at this
    rwa [show m + q * (N P:ℤ) = k by rw [mul_comm]; omega] at this
  -- a joint between two pieces over one site is a reversal joint
  have nA : ∀ K : ℤ, site P (p P K) = site P (p P (K+1)) → ¬Across P K := by
    intro K h A
    have m := mid_entry P (K+1)
    rw [add_sub_cancel_right] at m
    unfold Across at A
    have s' : S P (p P (K+1)) = S P (p P K) := by unfold S; rw [h]
    unfold mid at m
    rw [s', A, u_opp] at m
    have z : u (cout P (p P K)) = 0 := by linear_combination m
    have := norm_u (cout_hor P (p P K))
    rw [z, norm_zero] at this; norm_num at this
  have far : ∀ (m : ℤ) (x y : ℝ), 0 ≤ x → x ≤ δ → 0 ≤ y → y ≤ δ → g P o δ m x ≠ g P o δ (m+1) y := by
    intro m x y a b c d h
    have p1 := g_start P o small δ δ0 δ4 m a b
    have p2 := g_start P o small δ δ0 δ4 (m+1) c d
    rw [add_sub_cancel_right, ← h] at p2
    have := norm_sub_le_norm_sub_add_norm_sub (Fp P o m) (g P o δ m x) (Fp P o (m-1))
    rw [norm_sub_rev (Fp P o m) (g P o δ m x)] at this
    have l := Dv_long P o small m
    unfold Dv at l
    linarith
  have far' : ∀ (m : ℤ) (x y : ℝ), 1-δ ≤ x → x ≤ 1 → 1-δ ≤ y → y ≤ 1 → g P o δ m x ≠ g P o δ (m+1) y := by
    intro m x y a b c d h
    have p1 := g_stop P o small δ δ0 δ4 m a b
    have p2 := g_stop P o small δ δ0 δ4 (m+1) c d
    rw [← h] at p2
    have := norm_sub_le_norm_sub_add_norm_sub (Fp P o (m+1)) (g P o δ m x) (Fp P o m)
    rw [norm_sub_rev (Fp P o (m+1)) (g P o δ m x)] at this
    have l := Dv_long P o small (m+1)
    unfold Dv at l
    rw [add_sub_cancel_right] at l
    linarith
  constructor
  · by_contra c
    push_neg at c
    have c1 := g_start P o small δ δ0 δ4 j s0.le c.le
    have c2 := g_near P o small δ δ0 k t0.le t1.le
    rw [← e] at c2
    have d : ‖Fp P o (j-1) - pc P o k (Bb δ t)‖ ≤ 8 * δ := by
      have := norm_sub_le_norm_sub_add_norm_sub (Fp P o (j-1)) (g P o δ j s) (pc P o k (Bb δ t))
      rw [norm_sub_rev (Fp P o (j-1)) (g P o δ j s)] at this
      linarith
    rcases clear _ _ _ B.1 B.2.1 d with h | h
    · exact ne (by rw [show k - j = -((j-1) - (k-1)) by ring]; exact dvd_neg.2 h)
    · have h' : (N P : ℤ) ∣ k - (j-1) := by
        rw [show k - (j-1) = -((j-1) - k) by ring]; exact dvd_neg.2 h
      rw [gk _ h'] at e
      have nj : ¬Across P (j-1) := by
        refine nA (j-1) ?_
        rw [sub_add_cancel, same]
        have : cell P (p P k) = cell P (p P (j-1)) := by
          obtain ⟨q, hq⟩ := h'
          have : p P k = p P (j-1) + q * Sharp.K P := by
            have per' : Function.Periodic (fun i => cell P (p P i)) (N P : ℤ) := fun i => by
              simp only; rw [p_per, Sharp.cell_per]
            have pp : Function.Periodic (fun i => p P i - i / (N P:ℤ) * Sharp.K P) (N P : ℤ) := fun x => by
              have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
              simp only [p_per]
              rw [show x + (N P:ℤ) = x + 1 * (N P:ℤ) by ring, Int.add_mul_ediv_right _ _ N0]; ring
            have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
            have v := pp.int_mul q (j-1)
            simp only [Int.cast_id] at v
            rw [Int.add_mul_ediv_right _ _ N0, add_mul,
              show j - 1 + q * (N P:ℤ) = k by rw [mul_comm q]; omega] at v
            omega
          rw [this]
          exact (Sharp.cell_eq P).2 ⟨-q, by ring⟩
        unfold site; rw [this]
      have e' : g P o δ (j-1) t = g P o δ (j-1+1) s := by rw [sub_add_cancel]; exact e.symm
      have td : δ ≤ t := by
        by_contra h
        exact far (j-1) t s t0.le (not_le.1 h).le s0.le c.le e'
      have := (adj P o small δ δ0 δ4 (j-1) nj td t1 s0 (by linarith) e').2
      linarith
  · by_contra c
    push_neg at c
    have c1 := g_stop P o small δ δ0 δ4 j c.le s1.le
    have c2 := g_near P o small δ δ0 k t0.le t1.le
    rw [← e] at c2
    have d : ‖Fp P o j - pc P o k (Bb δ t)‖ ≤ 8 * δ := by
      have := norm_sub_le_norm_sub_add_norm_sub (Fp P o j) (g P o δ j s) (pc P o k (Bb δ t))
      rw [norm_sub_rev (Fp P o j) (g P o δ j s)] at this
      linarith
    rcases clear _ _ _ B.1 B.2.1 d with h | h
    · have h' : (N P : ℤ) ∣ k - (j+1) := by
        rw [show k - (j+1) = -(j - (k-1)) by ring]; exact dvd_neg.2 h
      rw [gk _ h'] at e
      have nj : ¬Across P j := by
        intro A
        have s' : site P (p P j) = site P (p P (j+1)) :=
          inside_site P (g_inside P o small δ δ0 d100 j s0 s1) (e ▸ g_inside P o small δ δ0 d100 (j+1) t0 t1)
        exact nA j s' A
      have td : t ≤ 1 - δ := by
        by_contra h
        exact far' j s t c.le s1.le (not_le.1 h).le t1.le e
      have := (adj P o small δ δ0 δ4 j nj (by linarith) s1 t0 td e).1
      linarith
    · exact ne (by rw [show k - j = -(j - k) by ring]; exact dvd_neg.2 h)

end Cut
end Lattice
