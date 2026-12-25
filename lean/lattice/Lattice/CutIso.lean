/- **The cut curve has the knot type of the polygon** (file 10, Lemma 1): `Shape`. The isotopy is the straight line
from the polygon, run through as in `CutPoly.lean`, to the curve. It needs no crossing analysis: at every time a point
is either strictly inside the cube of one cell, or on the face of one joint. -/
import Lattice.CutPoly

open Ropelength Real Set
open scoped RealInnerProductSpace ContDiff

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cc)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-- the scalar product of two directions -/
def dt (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

/-! ### Scalar products of directions -/

theorem dot_add_left (a b m : ℂ) : dt (a + b) m = dt a m + dt b m := by unfold dt; simp; ring
theorem dot_sub_left (a b m : ℂ) : dt (a - b) m = dt a m - dt b m := by unfold dt; simp; ring
theorem dot_real_mul (a m : ℂ) (r : ℝ) : dt (a * (r:ℂ)) m = r * dt a m := by unfold dt; simp; ring
theorem dot_real_mul' (a m : ℂ) (r : ℝ) : dt ((r:ℂ) * a) m = r * dt a m := by unfold dt; simp; ring
theorem dot_neg_left (a m : ℂ) : dt (-a) m = -dt a m := by unfold dt; simp; ring
theorem dot_neg_right (a m : ℂ) : dt a (-m) = -dt a m := by unfold dt; simp; ring
theorem dot_comm' (a b : ℂ) : dt a b = dt b a := by unfold dt; ring

theorem norm_sq_dot (a : ℂ) : dt a a = ‖a‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl

theorem dot_le (a b : ℂ) : |dt a b| ≤ ‖a‖ * ‖b‖ := by
  have h : dt a b = (a * (starRingEnd ℂ) b).re := by unfold dt; simp
  rw [h]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_conj]

/-- the four unit steps, with their scalar products -/
theorem dot_u {s d : Step} (hs : s.val < 4) (hd : d.val < 4) :
    dt (u s) (u d) = (if d = s then 1 else if d = s.opp then -1 else 0) := by
  obtain ⟨a, b, c, e⟩ := u_vals
  have o : (0:Step).opp = 1 ∧ (1:Step).opp = 0 ∧ (2:Step).opp = 3 ∧ (3:Step).opp = 2 := by decide
  obtain ⟨o0, o1, o2, o3⟩ := o
  rcases hor_cases s hs with h | h | h | h <;> rcases hor_cases d hd with k | k | k | k <;> subst h k <;>
    simp [a, b, c, e, o0, o1, o2, o3, dt, Fin.ext_iff]

theorem dot_u_self {s : Step} (hs : s.val < 4) : dt (u s) (u s) = 1 := by rw [dot_u hs hs, if_pos rfl]

theorem dot_u_ne {s d : Step} (hs : s.val < 4) (hd : d.val < 4) (ne : d ≠ s) :
    dt (u s) (u d) = 0 ∨ dt (u s) (u d) = -1 := by
  rw [dot_u hs hd, if_neg ne]; split <;> simp

theorem dot_tau_self {s : Step} (hs : s.val < 4) : dt (tau s) (u s) = 0 := by
  obtain ⟨a, b, c, e⟩ := u_vals
  obtain ⟨f, g, k, l⟩ := tau_vals
  rcases hor_cases s hs with h | h | h | h <;> subst h <;> simp [a, b, c, e, f, g, k, l, dt]

theorem dot_tau_le (s : Step) {d : Step} (hd : d.val < 4) : |dt (tau s) (u d)| ≤ 1 := by
  refine (dot_le _ _).trans ?_
  rw [norm_tau, norm_u hd, one_mul]

theorem tau_opp : ∀ s : Step, tau s.opp = tau s := by
  intro s
  unfold tau
  rw [Polygon.hv_opp]
  simp [Prod.fst_neg]

theorem opp_hor : ∀ t : Step, t.val < 4 → t.opp.val < 4 := by decide
theorem opp_opp : ∀ t : Step, t.opp.opp = t := by decide
theorem opp_ne : ∀ t : Step, t.val < 4 → t.opp ≠ t := by decide

/-! ### The vertex at each end of a piece -/

variable (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100)

/-- the face by which the piece `j` is entered -/
theorem Fp_entry (j : ℤ) : ∃ s : Step, s.val < 4 ∧ (s = cin P (p P j) ∨ s = (cin P (p P j)).opp) ∧
    cout P (p P (j-1)) = s ∧
    Fp P o (j-1) = S P (p P j) + u (cin P (p P j)) / 2 + (o (j-1) : ℂ) * tau (cin P (p P j)) := by
  have h := entry_face P (j-1)
  rw [sub_add_cancel] at h
  refine ⟨cout P (p P (j-1)), cout_hor P _, ?_, rfl, ?_⟩
  · rcases h with h | h
    · exact Or.inr (by rw [h, opp_opp])
    · exact Or.inl h.symm
  · have t : tau (cout P (p P (j-1))) = tau (cin P (p P j)) := by
      rcases h with h | h
      · rw [h, tau_opp]
      · rw [h]
    unfold Fp
    rw [mid_entry, t]

/-- the direction at the entry does not point out of the cube -/
theorem v0_dot (j : ℤ) : dt (vt P o (j-1)) (u (cin P (p P j))) = 0 ∨
    vt P o (j-1) = -u (cin P (p P j)) := by
  have h := entry_face P (j-1)
  rw [sub_add_cancel] at h
  by_cases c : Across P (j-1)
  · have c' : cin P (p P j) = (cout P (p P (j-1))).opp := by
      have := c; unfold Across at this; rwa [sub_add_cancel] at this
    refine Or.inr ?_
    unfold vt; rw [if_pos c, c', u_opp, neg_neg]
  · have c' : cin P (p P j) = cout P (p P (j-1)) := by
      refine h.resolve_left fun k => c ?_
      unfold Across; rwa [sub_add_cancel]
    refine Or.inl ?_
    unfold vt; rw [if_neg c, ← c', dot_real_mul', dot_tau_self (cin_hor P _), mul_zero]

/-- the direction at the exit does not point into the cube -/
theorem v1_dot (j : ℤ) : dt (vt P o j) (u (cout P (p P j))) = 0 ∨ vt P o j = u (cout P (p P j)) := by
  by_cases c : Across P j
  · exact Or.inr (by unfold vt; rw [if_pos c])
  · exact Or.inl (by unfold vt; rw [if_neg c, dot_real_mul', dot_tau_self (cout_hor P _), mul_zero])

/-! ### Inside the square of a cell -/

/-- strictly inside the square of the cell `q`, seen from above -/
def Inside (q : ℤ) (z : ℂ) : Prop := ∀ d : Step, d.val < 4 → dt (z - S P q) (u d) < 1/2

theorem site_of_S {q q' : ℤ} (h : ∀ d : Step, d.val < 4 → dt (S P q - S P q') (u d) < 1) : site P q = site P q' := by
  obtain ⟨a, b, c, e⟩ := u_vals
  have re : ((site P q).1 : ℝ) - (site P q').1 = dt (S P q - S P q') (u 0) := by
    rw [a]; unfold S dt; simp
  have re' : -(((site P q).1 : ℝ) - (site P q').1) = dt (S P q - S P q') (u 1) := by
    rw [b]; unfold S dt; simp
  have im : ((site P q).2 : ℝ) - (site P q').2 = dt (S P q - S P q') (u 2) := by
    rw [c]; unfold S dt; simp
  have im' : -(((site P q).2 : ℝ) - (site P q').2) = dt (S P q - S P q') (u 3) := by
    rw [e]; unfold S dt; simp
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  rw [← re] at h0; rw [← re'] at h1; rw [← im] at h2; rw [← im'] at h3
  have k : ∀ x y : ℤ, ((x:ℝ) - y < 1) → (-((x:ℝ) - y) < 1) → x = y := by
    intro x y a b
    have a' : x - y < 1 := by exact_mod_cast a
    have b' : -(x - y) < 1 := by exact_mod_cast b
    omega
  exact Prod.ext (k _ _ h0 h1) (k _ _ h2 h3)

theorem inside_site {q q' : ℤ} {z : ℂ} (a : Inside P q z) (b : Inside P q' z) : site P q = site P q' := by
  refine site_of_S P fun d hd => ?_
  have x := b d hd
  have y := a d.opp (opp_hor d hd)
  rw [u_opp, dot_neg_right] at y
  have e : S P q - S P q' = (z - S P q') - (z - S P q) := by ring
  rw [e, dot_sub_left]; linarith

/-- a point of a face is in no open square -/
theorem face_not_inside (q r : ℤ) {c : ℝ} (hc : |c| ≤ 1/100) : ¬Inside P q (mid P r + (c:ℂ) * tau (cout P r)) := by
  intro h
  set s := cout P r with hs
  have sh : s.val < 4 := cout_hor P r
  have key : ∀ d : Step, d.val < 4 → (d = s ∨ d = s.opp) →
      ∃ m : ℤ, dt (mid P r + (c:ℂ) * tau s - S P q) (u d) = m + 1/2 := by
    intro d hd e
    have t : dt ((c:ℂ) * tau s) (u d) = 0 := by
      rw [dot_real_mul']
      rcases e with e | e
      · rw [e, dot_tau_self sh, mul_zero]
      · rw [e, u_opp, dot_neg_right, dot_tau_self sh, neg_zero, mul_zero]
    have int : ∀ a b : ℤ × ℤ, ∃ m : ℤ, dt (((a.1:ℂ) + a.2 * Complex.I) - ((b.1:ℂ) + b.2 * Complex.I)) (u d) = m := by
      intro a b
      refine ⟨(a.1-b.1) * (hv d).1 + (a.2-b.2) * (hv d).2, ?_⟩
      unfold dt u; simp
    obtain ⟨m, hm⟩ := int (site P r) (site P q)
    have half : dt (u s / 2) (u d) = 1/2 ∨ dt (u s / 2) (u d) = -(1/2) := by
      have : u s / 2 = u s * ((1/2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, dot_real_mul]
      rcases e with e | e
      · left; rw [e, dot_u_self sh]; ring
      · right; rw [e, u_opp, dot_neg_right, dot_u_self sh]; ring
    have split : mid P r + (c:ℂ) * tau s - S P q = (S P r - S P q) + u s / 2 + (c:ℂ) * tau s := by
      unfold mid; rw [← hs]; ring
    rw [split, dot_add_left, dot_add_left, t, add_zero]
    unfold S
    rw [hm]
    rcases half with k | k
    · exact ⟨m, by rw [k]⟩
    · exact ⟨m - 1, by rw [k]; push_cast; ring⟩
  obtain ⟨m, hm⟩ := key s sh (Or.inl rfl)
  obtain ⟨m', hm'⟩ := key s.opp (opp_hor s sh) (Or.inr rfl)
  have a := h s sh
  have b := h s.opp (opp_hor s sh)
  rw [hm] at a
  rw [hm'] at b
  have neg : (m':ℝ) + 1/2 = -((m:ℝ) + 1/2) := by
    rw [← hm, ← hm', u_opp, dot_neg_right]
  have a' : (m:ℝ) < ((0:ℤ):ℝ) := by push_cast; linarith
  have b' : (m':ℝ) < ((0:ℤ):ℝ) := by push_cast; linarith
  have a'' : m < 0 := by exact_mod_cast a'
  have b'' : m' < 0 := by exact_mod_cast b'
  have e : ((m + m' : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
  have e' : m + m' = -1 := by exact_mod_cast e
  omega

/-- two points of faces coincide only if the faces do -/
theorem face_mid {q r : ℤ} {c c' : ℝ} (hc : |c| ≤ 1/100) (hc' : |c'| ≤ 1/100)
    (e : mid P q + (c:ℂ) * tau (cout P q) = mid P r + (c':ℂ) * tau (cout P r)) : mid P q = mid P r := by
  have d : ‖mid P q - mid P r‖ ≤ 1/50 := by
    have : mid P q - mid P r = (c':ℂ) * tau (cout P r) - (c:ℂ) * tau (cout P q) := by linear_combination e
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_tau, norm_tau, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have int : ∃ a b : ℤ, mid P q - mid P r = ((a:ℂ) + b * Complex.I) / 2 := by
    refine ⟨2 * (site P q).1 + (hv (cout P q)).1 - 2 * (site P r).1 - (hv (cout P r)).1,
      2 * (site P q).2 + (hv (cout P q)).2 - 2 * (site P r).2 - (hv (cout P r)).2, ?_⟩
    unfold mid S u; push_cast; ring
  obtain ⟨a, b, h⟩ := int
  have re := (Complex.abs_re_le_norm _).trans d
  have im := (Complex.abs_im_le_norm _).trans d
  rw [h] at re im
  simp [Complex.div_re, Complex.div_im] at re im
  have z : ∀ a : ℤ, |(a:ℝ)| ≤ 1/25 → a = 0 := by
    intro a h
    have : |(a:ℝ)| < 1 := lt_of_le_of_lt h (by norm_num)
    have : |a| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  have a0 : a = 0 := z a (by
    have e : (a:ℝ) * 2 / (2*2) = a/2 := by ring
    rw [abs_le] at re ⊢; constructor <;> linarith [re.1, re.2])
  have b0 : b = 0 := z b (by rw [abs_le] at im ⊢; constructor <;> linarith [im.1, im.2])
  rw [a0, b0] at h
  simp at h
  exact sub_eq_zero.1 h

variable (δ : ℝ) (δ0 : 0 < δ) (δ4 : δ ≤ 1/100)

include small δ0 δ4 in
/-- **A piece of the curve stays inside the cube of its cell.** -/
theorem g_inside (j : ℤ) {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : Inside P (p P j) (g P o δ j x) := by
  intro d hd
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  set e := cin P (p P j) with he
  set s := cout P (p P j) with hs
  have eh : e.val < 4 := cin_hor P _
  have sh : s.val < 4 := cout_hor P _
  have es : e ≠ s := piece_dirs P j
  obtain ⟨-, -, -, -, F0⟩ := Fp_entry P o j
  rw [← he] at F0
  have F1 : Fp P o j = S P (p P j) + u s / 2 + (o j : ℂ) * tau s := rfl
  set B := Bb δ x with hB
  have B0 : 0 < B := by
    have := Bb_strict δ0 d4 le_rfl x0 x1.le
    rwa [Bb_zero] at this
  have B1 : B < 1 := by
    have := Bb_strict δ0 d4 x0.le x1 le_rfl
    rwa [Bb_one δ0 d4] at this
  have Bb' := Bb_bounds δ0 d4 x0.le x1.le
  set A0 := dt (u e / 2 + (o (j-1) : ℂ) * tau e) (u d) with hA0
  set A1 := dt (u s / 2 + (o j : ℂ) * tau s) (u d) with hA1
  set a0 := dt (vt P o (j-1)) (u d) with ha0
  set a1 := dt (vt P o j) (u d) with ha1
  have val : dt (g P o δ j x - S P (p P j)) (u d)
      = (1-B) * A0 + B * A1 + Ab δ x * a0 - Ab δ (1-x) * a1 := by
    have : g P o δ j x - S P (p P j) = (u e / 2 + (o (j-1) : ℂ) * tau e) * ((1-B : ℝ) : ℂ)
        + (u s / 2 + (o j : ℂ) * tau s) * ((B : ℝ) : ℂ)
        + vt P o (j-1) * (Ab δ x : ℂ) - vt P o j * (Ab δ (1-x) : ℂ) := by
      unfold g G; rw [F0, F1, ← hB]; push_cast; ring
    rw [this, dot_sub_left, dot_add_left, dot_add_left, dot_real_mul, dot_real_mul, dot_real_mul, dot_real_mul]
  rw [val]
  have half : ∀ t : Step, t.val < 4 → ∀ r : ℝ, |r| ≤ 1/100 →
      (d = t → dt (u t / 2 + (r:ℂ) * tau t) (u d) = 1/2) ∧
      (d ≠ t → dt (u t / 2 + (r:ℂ) * tau t) (u d) ≤ 1/100) := by
    intro t th r hr
    have e2 : u t / 2 = u t * ((1/2 : ℝ) : ℂ) := by push_cast; ring
    rw [dot_add_left, e2, dot_real_mul, dot_real_mul']
    constructor
    · intro k; rw [k, dot_u_self th, dot_tau_self th]; ring
    · intro k
      have a : dt (u t) (u d) ≤ 0 := by
        rcases dot_u_ne th hd k with h | h <;> rw [h] <;> norm_num
      have b : r * dt (tau t) (u d) ≤ 1/100 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (dot_tau_le t hd)) hr
      linarith
  have h0 := half e eh (o (j-1)) (small _)
  have h1 := half s sh (o j) (small _)
  have A0le : A0 ≤ 1/2 := by
    by_cases k : d = e
    · rw [hA0, h0.1 k]
    · exact (h0.2 k).trans (by norm_num)
  have A1le : A1 ≤ 1/2 := by
    by_cases k : d = s
    · rw [hA1, h1.1 k]
    · exact (h1.2 k).trans (by norm_num)
  have unit : ∀ v : ℂ, ‖v‖ = 1 → |dt v (u d)| ≤ 1 := fun v h => by
    refine (dot_le _ _).trans ?_
    rw [h, norm_u hd, one_mul]
  have a0le := abs_le.1 (unit _ (norm_vt P o (j-1)))
  have a1le := abs_le.1 (unit _ (norm_vt P o j))
  rw [← ha0] at a0le
  rw [← ha1] at a1le
  have P0 := Ab_nonneg δ0 x0.le
  have P1 := Ab_nonneg δ0 (sub_nonneg.2 x1.le)
  have Q0 := Ab_le δ0 x0.le
  have Q1 := Ab_le δ0 (sub_nonneg.2 x1.le)
  rcases le_total x (1/2) with c | c
  · have z : Ab δ (1-x) = 0 := Ab_far δ0 (by linarith)
    rw [z, zero_mul, sub_zero]
    by_cases k : d = e
    · have A0e : A0 = 1/2 := h0.1 k
      have a0n : a0 ≤ 0 := by
        rcases v0_dot P o j with h | h
        · rw [ha0, k, he, h]
        · rw [ha0, h, ← he, k, dot_neg_left, dot_u_self eh]; norm_num
      have A1s : A1 ≤ 1/100 := h1.2 (by rw [k]; exact es)
      have := mul_nonpos_of_nonneg_of_nonpos P0 a0n
      have := mul_le_mul_of_nonneg_left A1s B0.le
      rw [A0e]; linarith
    have A0s : A0 ≤ 1/100 := h0.2 k
    have m0 := mul_le_mul_of_nonneg_left A0s (sub_nonneg.2 B1.le)
    have m1 := mul_le_mul_of_nonneg_left A1le B0.le
    rcases lt_or_ge x δ with l | l
    · have B2 : B ≤ 1/50 := by linarith [Bb'.2.2.1]
      have : Ab δ x * a0 ≤ 1/100 := by
        have := mul_le_mul_of_nonneg_left a0le.2 P0
        linarith
      linarith
    · rw [Ab_far δ0 l, zero_mul, add_zero]; linarith
  · have z : Ab δ x = 0 := Ab_far δ0 (by linarith)
    rw [z, zero_mul, add_zero]
    by_cases k : d = s
    · have A1e : A1 = 1/2 := h1.1 k
      have a1n : 0 ≤ a1 := by
        rcases v1_dot P o j with h | h
        · rw [ha1, k, hs, h]
        · rw [ha1, h, ← hs, k, dot_u_self sh]; norm_num
      have A0s : A0 ≤ 1/100 := h0.2 (by rw [k]; exact es.symm)
      have := mul_nonneg P1 a1n
      have := mul_le_mul_of_nonneg_left A0s (sub_nonneg.2 B1.le)
      rw [A1e]; linarith
    have A1s : A1 ≤ 1/100 := h1.2 k
    have m1 := mul_le_mul_of_nonneg_left A1s B0.le
    have m0 := mul_le_mul_of_nonneg_left A0le (sub_nonneg.2 B1.le)
    rcases lt_or_ge (1-x) δ with l | l
    · have B2 : 1 - B ≤ 1/50 := by linarith [Bb'.2.2.2]
      have : -(Ab δ (1-x) * a1) ≤ 1/100 := by
        have := mul_le_mul_of_nonneg_left a1le.1 P1
        linarith
      linarith
    · rw [Ab_far δ0 l, zero_mul, sub_zero]; linarith

/-! ### Functionals that do not decrease -/

/-- the functionals of the cone about `w` -/
noncomputable def mf (w : ℂ) (s : ℝ) : ℂ := (8:ℂ) * w + (s:ℂ) * (Complex.I * w)

theorem dot_mf (a w : ℂ) (s : ℝ) : dt a (mf w s) = 8 * dt a w + s * dt a (Complex.I * w) := by
  unfold dt mf; simp; ring

theorem mf_ge {a w : ℂ} {s c : ℝ} (hs : s = 1 ∨ s = -1) (h : c ≤ dt a w) :
    8 * c - ‖a‖ * ‖w‖ ≤ dt a (mf w s) := by
  rw [dot_mf]
  have b := abs_le.1 (dot_le a (Complex.I * w))
  rw [norm_mul, Complex.norm_I, one_mul] at b
  rcases hs with k | k <;> rw [k] <;> linarith [b.1, b.2]

theorem norm_mf_le (w : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) : ‖mf w s‖ ≤ 9 * ‖w‖ := by
  unfold mf
  refine (norm_add_le _ _).trans ?_
  have : ‖(s:ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; rcases hs with k | k <;> rw [k] <;> norm_num
  rw [norm_mul, norm_mul, norm_mul, this, Complex.norm_I]
  norm_num; linarith [norm_nonneg w]

/-- a functional along the polygon through a cell -/
theorem dot_ps (q : ℤ) (r : ℝ) (m : ℂ) : dt (ps P q r) m = dt (S P q) m
    + (1 - cl (3*r)) / 2 * dt (u (cin P q)) m + cl (3*r-2) / 2 * dt (u (cout P q)) m := by
  unfold ps
  rw [dot_add_left, dot_add_left, dot_real_mul, dot_real_mul]

theorem ps_mono (q : ℤ) (m : ℂ) {a b : ℝ} (A B : ℝ) (ab : a ≤ b) (Aa : A ≤ a) (bB : b ≤ B)
    (h0 : dt (u (cin P q)) m ≤ 0 ∨ 1/3 ≤ A) (h1 : 0 ≤ dt (u (cout P q)) m ∨ B ≤ 2/3) :
    dt (ps P q a) m ≤ dt (ps P q b) m := by
  rw [dot_ps, dot_ps]
  have x := cl_mono (show 3*a ≤ 3*b by linarith)
  have y := cl_mono (show 3*a-2 ≤ 3*b-2 by linarith)
  have t0 : (1 - cl (3*a)) / 2 * dt (u (cin P q)) m ≤ (1 - cl (3*b)) / 2 * dt (u (cin P q)) m := by
    rcases h0 with h | h
    · exact mul_le_mul_of_nonpos_right (by linarith) h
    · rw [cl_one (y := 3*a) (by linarith), cl_one (y := 3*b) (by linarith)]
  have t1 : cl (3*a-2) / 2 * dt (u (cout P q)) m ≤ cl (3*b-2) / 2 * dt (u (cout P q)) m := by
    rcases h1 with h | h
    · exact mul_le_mul_of_nonneg_right (by linarith) h
    · rw [cl_zero (y := 3*a-2) (by linarith), cl_zero (y := 3*b-2) (by linarith)]
  linarith

include δ0 in
theorem g_dot_deriv (j : ℤ) (m : ℂ) (x : ℝ) :
    HasDerivAt (fun x => dt (g P o δ j x) m) (dt (g' P o δ j x) m) x := by
  have d : HasDerivAt (g P o δ j) (g' P o δ j x) x := G_deriv δ0 x
  have re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x d
  have im := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x d
  exact (re.mul_const m.re).add (im.mul_const m.im)

include δ0 in
theorem g_strict (j : ℤ) (m : ℂ) (A B : ℝ) (pos : ∀ x, A < x → x < B → 0 < dt (g' P o δ j x) m) :
    StrictMonoOn (fun x => dt (g P o δ j x) m) (Icc A B) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (g_dot_deriv P o δ δ0 j m x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(g_dot_deriv P o δ δ0 j m x).deriv]
  exact pos x hx.1 hx.2

include small δ0 δ4 in
/-- the derivative of a piece against a functional: `v` is the direction at the near end -/
theorem slope_pos (j : ℤ) {x : ℝ} (x0 : 0 < x) (x1 : x < 1) {m v : ℂ} {b : ℝ} (hb : |b| ≤ 1/100)
    (neg : b < 0 → δ/2 ≤ x ∧ x ≤ 1 - δ/2) (hm : ‖m‖ ≤ 27)
    (D : 1 ≤ dt ((u (cout P (p P j)) - u (cin P (p P j)))/2) m) (V : b ≠ 0 → 0 ≤ dt v m) (vn : ‖v‖ = 1) :
    0 < dt (Dv P o j) m * (beta δ x / Ib δ) + dt v m * b := by
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  have I := Ib_pos δ0 d4
  have DD : 2/5 ≤ dt (Dv P o j) m := by
    have near := Dv_near P o small j
    have e : dt (Dv P o j) m = dt ((u (cout P (p P j)) - u (cin P (p P j)))/2) m
        + dt (Dv P o j - (u (cout P (p P j)) - u (cin P (p P j)))/2) m := by
      rw [← dot_add_left]; congr 1; ring
    have b := (abs_le.1 (dot_le (Dv P o j - (u (cout P (p P j)) - u (cin P (p P j)))/2) m)).1
    have c : ‖Dv P o j - (u (cout P (p P j)) - u (cin P (p P j)))/2‖ * ‖m‖ ≤ 1/50 * 27 :=
      mul_le_mul near hm (norm_nonneg _) (by norm_num)
    rw [e]; linarith
  have bp : 0 < beta δ x / Ib δ := div_pos (beta_pos δ0 x0 x1) I
  by_cases c : 0 ≤ b
  · have : 0 ≤ dt v m * b := by
      rcases eq_or_lt_of_le c with z | z
      · rw [← z, mul_zero]
      · exact mul_nonneg (V z.ne') c
    have := mul_pos (show 0 < dt (Dv P o j) m by linarith) bp
    linarith
  · have c' := neg (not_le.1 c)
    have one : 1 ≤ beta δ x / Ib δ := by
      rw [beta_mid δ0 (by linarith [c'.1]) (by linarith [c'.2]), le_div_iff₀ I, one_mul]
      exact (Ib_bounds δ0 d4).2
    have v0 := V (not_le.1 c).ne
    have vm : dt v m ≤ 27 := by
      refine (le_abs_self _).trans ((dot_le _ _).trans ?_)
      rw [vn, one_mul]; exact hm
    have b' := (abs_le.1 hb).1
    have : -(27/100) ≤ dt v m * b := by
      have h1 := mul_le_mul_of_nonneg_left b' v0
      linarith
    have := mul_le_mul DD one zero_le_one (le_trans (by norm_num) DD)
    linarith

theorem Ab'_bound (δ0 : 0 < δ) {y : ℝ} (y0 : 0 ≤ y) : |Ab' δ y| ≤ 1/100 := eps_deriv (div_nonneg y0 δ0.le)

theorem Ab'_neg (δ0 : 0 < δ) {y : ℝ} (h : Ab' δ y < 0) : δ/2 ≤ y ∧ y ≤ δ := by
  constructor
  · by_contra c
    push_neg at c
    unfold Ab' at h
    rw [psi_deriv_small (by rw [div_lt_iff₀ δ0]; linarith), mul_one] at h
    exact absurd h (not_lt.2 eps_pos.le)
  · by_contra c
    push_neg at c
    unfold Ab' at h
    rw [psi_deriv_large ((one_lt_div δ0).2 c), mul_zero] at h
    exact lt_irrefl _ h

theorem Ab'_zero_far (δ0 : 0 < δ) {y : ℝ} (h : δ < y) : Ab' δ y = 0 := by
  unfold Ab'; rw [psi_deriv_large ((one_lt_div δ0).2 h), mul_zero]

/-! ### The three stretches of a piece -/

/-- the axis of the cone at the start of the piece `j`, and at its end -/
noncomputable def w0 (j : ℤ) : ℂ := vt P o (j-1) - (2:ℂ) * u (cin P (p P j))
noncomputable def w1 (j : ℤ) : ℂ := vt P o j + (2:ℂ) * u (cout P (p P j))

theorem two_mul_dot (a m : ℂ) : dt ((2:ℂ) * a) m = 2 * dt a m := by
  have : (2:ℂ) = ((2:ℝ):ℂ) := by norm_num
  rw [this, dot_real_mul']

theorem axis_facts (e s : Step) (eh : e.val < 4) (sh : s.val < 4) (es : e ≠ s) :
    (dt (u s) (u e) = 0 ∨ dt (u s) (u e) = -1) ∧ ‖(u s - u e)/2‖ ≤ 1 := by
  refine ⟨dot_u_ne sh eh es, ?_⟩
  rw [norm_div]
  have := norm_sub_le (u s) (u e)
  rw [norm_u sh, norm_u eh] at this
  norm_num; linarith

/-- at the start -/
theorem start_facts (j : ℤ) : 1 ≤ dt (vt P o (j-1)) (w0 P o j) ∧ 2 ≤ dt (-u (cin P (p P j))) (w0 P o j)
    ∧ 1/2 ≤ dt ((u (cout P (p P j)) - u (cin P (p P j)))/2) (w0 P o j) ∧ ‖w0 P o j‖ ≤ 3 := by
  set e := cin P (p P j) with he
  set s := cout P (p P j) with hs
  set v := vt P o (j-1) with hv'
  have eh : e.val < 4 := cin_hor P _
  have sh : s.val < 4 := cout_hor P _
  have es : e ≠ s := piece_dirs P j
  have vn : ‖v‖ = 1 := norm_vt P o _
  have ev : dt v (u e) = 0 ∨ v = -u e := v0_dot P o j
  have vv : dt v v = 1 := by rw [norm_sq_dot, vn, one_pow]
  have ee := dot_u_self eh
  obtain ⟨se, -⟩ := axis_facts e s eh sh es
  have sv : |dt (u s) v| ≤ 1 := by
    refine (dot_le _ _).trans ?_
    rw [vn, norm_u sh, one_mul]
  have W : ∀ a : ℂ, dt a (w0 P o j) = dt a v - 2 * dt a (u e) := by
    intro a
    rw [dot_comm', w0, ← he, ← hv', dot_sub_left, two_mul_dot, dot_comm' v a, dot_comm' (u e) a]
  have half : (u s - u e)/2 = (u s - u e) * ((1/2 : ℝ) : ℂ) := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [W]
    rcases ev with h | h
    · rw [h, vv]; norm_num
    · rw [vv, h, dot_neg_left, ee]; norm_num
  · rw [W, dot_neg_left, dot_neg_left, ee, dot_comm' (u e) v]
    rcases ev with h | h
    · rw [h]; norm_num
    · rw [h, dot_neg_left, ee]; norm_num
  · rw [W, half, dot_real_mul, dot_real_mul, dot_sub_left, dot_sub_left, ee]
    rcases ev with h | h
    · rw [dot_comm' (u e) v, h]
      rcases se with k | k <;> rw [k] <;> linarith [(abs_le.1 sv).1]
    · rw [h, dot_neg_right, dot_neg_right, ee]
      rcases se with k | k <;> rw [k] <;> norm_num
  · unfold w0
    rw [← he, ← hv']
    refine (norm_sub_le _ _).trans ?_
    rw [vn, norm_mul, norm_u eh]; norm_num

/-- at the end -/
theorem end_facts (j : ℤ) : 1 ≤ dt (vt P o j) (w1 P o j) ∧ 2 ≤ dt (u (cout P (p P j))) (w1 P o j)
    ∧ 1/2 ≤ dt ((u (cout P (p P j)) - u (cin P (p P j)))/2) (w1 P o j) ∧ ‖w1 P o j‖ ≤ 3 := by
  set e := cin P (p P j) with he
  set s := cout P (p P j) with hs
  set v := vt P o j with hv'
  have eh : e.val < 4 := cin_hor P _
  have sh : s.val < 4 := cout_hor P _
  have es : e ≠ s := piece_dirs P j
  have vn : ‖v‖ = 1 := norm_vt P o _
  have sv : dt v (u s) = 0 ∨ v = u s := v1_dot P o j
  have vv : dt v v = 1 := by rw [norm_sq_dot, vn, one_pow]
  have ss := dot_u_self sh
  obtain ⟨se, -⟩ := axis_facts e s eh sh es
  have ev : |dt (u e) v| ≤ 1 := by
    refine (dot_le _ _).trans ?_
    rw [vn, norm_u eh, one_mul]
  have W : ∀ a : ℂ, dt a (w1 P o j) = dt a v + 2 * dt a (u s) := by
    intro a
    rw [dot_comm', w1, ← hs, ← hv', dot_add_left, two_mul_dot, dot_comm' v a, dot_comm' (u s) a]
  have half : (u s - u e)/2 = (u s - u e) * ((1/2 : ℝ) : ℂ) := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [W]
    rcases sv with h | h
    · rw [h, vv]; norm_num
    · rw [vv, h, ss]; norm_num
  · rw [W, ss, dot_comm' (u s) v]
    rcases sv with h | h
    · rw [h]; norm_num
    · rw [h, ss]; norm_num
  · rw [W, half, dot_real_mul, dot_real_mul, dot_sub_left, dot_sub_left, ss, dot_comm' (u e) (u s)]
    rcases sv with h | h
    · rw [dot_comm' (u s) v, h]
      rcases se with k | k <;> rw [k] <;> linarith [(abs_le.1 ev).2]
    · rw [h]
      rcases se with k | k <;> rw [dot_comm' (u e) (u s), k] <;> norm_num [ss]
  · unfold w1
    rw [← hs, ← hv']
    refine (norm_add_le _ _).trans ?_
    rw [vn, norm_mul, norm_u sh]; norm_num

include small δ0 δ4 in
theorem start_g (j : ℤ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    StrictMonoOn (fun x => dt (g P o δ j x) (mf (w0 P o j) s)) (Icc 0 (2/3)) := by
  refine g_strict P o δ δ0 j _ 0 (2/3) fun x a b => ?_
  obtain ⟨fv, -, fD, fw⟩ := start_facts P o j
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  have z : Ab' δ (1-x) = 0 := Ab'_zero_far δ δ0 (by linarith)
  have mm : ‖mf (w0 P o j) s‖ ≤ 27 := (norm_mf_le _ hs).trans (by linarith)
  have e : dt (g' P o δ j x) (mf (w0 P o j) s) = dt (Dv P o j) (mf (w0 P o j) s) * (beta δ x / Ib δ)
      + dt (vt P o (j-1)) (mf (w0 P o j) s) * Ab' δ x := by
    have : g' P o δ j x = Dv P o j * ((beta δ x / Ib δ : ℝ) : ℂ) + vt P o (j-1) * (Ab' δ x : ℂ) := by
      unfold g' G'; rw [z]; unfold Dv; push_cast; ring
    rw [this, dot_add_left, dot_real_mul, dot_real_mul]; ring
  rw [e]
  have nD : ‖(u (cout P (p P j)) - u (cin P (p P j)))/2‖ ≤ 1 :=
    (axis_facts _ _ (cin_hor P _) (cout_hor P _) (piece_dirs P j)).2
  have big : ∀ a : ℂ, ‖a‖ ≤ 1 → ∀ c : ℝ, c ≤ dt a (w0 P o j) → 8*c - 3 ≤ dt a (mf (w0 P o j) s) := by
    intro a ha c h
    have := mf_ge (s := s) hs h
    have : ‖a‖ * ‖w0 P o j‖ ≤ 1 * 3 := mul_le_mul ha fw (norm_nonneg _) zero_le_one
    linarith
  refine slope_pos P o small δ δ0 δ4 j a (by linarith) (Ab'_bound δ δ0 a.le)
    (fun h => ?_) mm ?_ (fun _ => ?_) (norm_vt P o _)
  · have := Ab'_neg δ δ0 h; exact ⟨this.1, by linarith⟩
  · have := big _ nD _ fD; linarith
  · have := big _ (le_of_eq (norm_vt P o _)) _ fv; linarith

include small δ0 δ4 in
theorem end_g (j : ℤ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    StrictMonoOn (fun x => dt (g P o δ j x) (mf (w1 P o j) s)) (Icc (1/3) 1) := by
  refine g_strict P o δ δ0 j _ (1/3) 1 fun x a b => ?_
  obtain ⟨fv, -, fD, fw⟩ := end_facts P o j
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  have x0 : 0 < x := by linarith
  have z : Ab' δ x = 0 := Ab'_zero_far δ δ0 (by linarith)
  have mm : ‖mf (w1 P o j) s‖ ≤ 27 := (norm_mf_le _ hs).trans (by linarith)
  have e : dt (g' P o δ j x) (mf (w1 P o j) s) = dt (Dv P o j) (mf (w1 P o j) s) * (beta δ x / Ib δ)
      + dt (vt P o j) (mf (w1 P o j) s) * Ab' δ (1-x) := by
    have : g' P o δ j x = Dv P o j * ((beta δ x / Ib δ : ℝ) : ℂ) + vt P o j * (Ab' δ (1-x) : ℂ) := by
      unfold g' G'; rw [z]; unfold Dv; push_cast; ring
    rw [this, dot_add_left, dot_real_mul, dot_real_mul]; ring
  rw [e]
  have nD : ‖(u (cout P (p P j)) - u (cin P (p P j)))/2‖ ≤ 1 :=
    (axis_facts _ _ (cin_hor P _) (cout_hor P _) (piece_dirs P j)).2
  have big : ∀ a : ℂ, ‖a‖ ≤ 1 → ∀ c : ℝ, c ≤ dt a (w1 P o j) → 8*c - 3 ≤ dt a (mf (w1 P o j) s) := by
    intro a ha c h
    have := mf_ge (s := s) hs h
    have : ‖a‖ * ‖w1 P o j‖ ≤ 1 * 3 := mul_le_mul ha fw (norm_nonneg _) zero_le_one
    linarith
  refine slope_pos P o small δ δ0 δ4 j x0 b (Ab'_bound δ δ0 (by linarith))
    (fun h => ?_) mm ?_ (fun _ => ?_) (norm_vt P o _)
  · have := Ab'_neg δ δ0 h; exact ⟨by linarith, by linarith [this.1]⟩
  · have := big _ nD _ fD; linarith
  · have := big _ (le_of_eq (norm_vt P o _)) _ fv; linarith

/-- the axis of the cone in the middle of a piece -/
noncomputable def wm (j : ℤ) : ℂ := u (cout P (p P j)) - u (cin P (p P j))

theorem mid_facts (j : ℤ) : 1 ≤ dt (-u (cin P (p P j))) (wm P j) ∧ 1 ≤ dt (u (cout P (p P j))) (wm P j)
    ∧ 1 ≤ dt ((u (cout P (p P j)) - u (cin P (p P j)))/2) (wm P j) ∧ 1 ≤ ‖wm P j‖ ∧ ‖wm P j‖ ≤ 2 := by
  set e := cin P (p P j) with he
  set s := cout P (p P j) with hs
  have eh : e.val < 4 := cin_hor P _
  have sh : s.val < 4 := cout_hor P _
  have es : e ≠ s := piece_dirs P j
  have ee := dot_u_self eh
  have ss := dot_u_self sh
  obtain ⟨se, -⟩ := axis_facts e s eh sh es
  have W : ∀ a : ℂ, dt a (wm P j) = dt a (u s) - dt a (u e) := by
    intro a
    rw [dot_comm', wm, ← hs, ← he, dot_sub_left, dot_comm' (u s), dot_comm' (u e)]
  have a : 1 ≤ dt (-u e) (wm P j) := by
    rw [W, dot_neg_left, dot_neg_left, ee, dot_comm' (u e)]
    rcases se with k | k <;> rw [k] <;> norm_num
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · rw [W, ss]
    rcases se with k | k <;> rw [k] <;> norm_num
  · have h : (u s - u e)/2 = (u s - u e) * ((1/2 : ℝ) : ℂ) := by push_cast; ring
    rw [W, h, dot_real_mul, dot_real_mul, dot_sub_left, dot_sub_left, ss, ee, dot_comm' (u e) (u s)]
    rcases se with k | k <;> rw [k] <;> norm_num
  · have := dot_le (-u e) (wm P j)
    rw [norm_neg, norm_u eh, one_mul] at this
    exact a.trans ((le_abs_self _).trans this)
  · unfold wm
    rw [← hs, ← he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_u sh, norm_u eh]; norm_num

include small δ0 δ4 in
theorem mid_g (j : ℤ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    StrictMonoOn (fun x => dt (g P o δ j x) (mf (wm P j) s)) (Icc (1/4) (3/4)) := by
  refine g_strict P o δ δ0 j _ (1/4) (3/4) fun x a b => ?_
  obtain ⟨-, -, fD, -, fw⟩ := mid_facts P j
  have x0 : 0 < x := by linarith
  have z : Ab' δ x = 0 := Ab'_zero_far δ δ0 (by linarith)
  have z' : Ab' δ (1-x) = 0 := Ab'_zero_far δ δ0 (by linarith)
  have mm : ‖mf (wm P j) s‖ ≤ 27 := (norm_mf_le _ hs).trans (by linarith)
  have e : dt (g' P o δ j x) (mf (wm P j) s) = dt (Dv P o j) (mf (wm P j) s) * (beta δ x / Ib δ)
      + dt (vt P o j) (mf (wm P j) s) * 0 := by
    have : g' P o δ j x = Dv P o j * ((beta δ x / Ib δ : ℝ) : ℂ) := by
      unfold g' G'; rw [z, z']; unfold Dv; push_cast; ring
    rw [this, dot_real_mul]; ring
  rw [e]
  have nD : ‖(u (cout P (p P j)) - u (cin P (p P j)))/2‖ ≤ 1 :=
    (axis_facts _ _ (cin_hor P _) (cout_hor P _) (piece_dirs P j)).2
  refine slope_pos P o small δ δ0 δ4 j x0 (by linarith) (by norm_num) (fun h => absurd h (lt_irrefl _)) mm ?_
    (fun h => absurd rfl h) (norm_vt P o _)
  have := mf_ge (s := s) hs fD
  have : ‖(u (cout P (p P j)) - u (cin P (p P j)))/2‖ * ‖wm P j‖ ≤ 1 * 2 :=
    mul_le_mul nD fw (norm_nonneg _) zero_le_one
  linarith

end Cut
end Lattice
