/- **`Shape`**: the straight-line homotopy from the lattice polygon to the cut curve is an isotopy. -/
import Lattice.CutIso

open Ropelength Real Set
open scoped RealInnerProductSpace ContDiff

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cc)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### A joint in the level coordinate -/

/-- how much the level coordinate grows along the joint -/
noncomputable def Vj (j : ℤ) : ℝ := sig P j * ((Mc P (p P (j+1)) : ℝ)/2 - (Mc P (p P j) : ℝ)/2)

theorem Vj_nonneg (j : ℤ) : 0 ≤ Vj P j := sig_Mc P j

theorem W_lin (j : ℤ) (x : ℝ) : W P j x = W P j 0 + Vj P j * x := by unfold W zb Vj; ring

theorem W_ends (j : ℤ) : W P j 0 = -(len P (p P j) : ℝ)/2 ∧
    W P j 1 = Lv P j (p P (j+1)) + (len P (p P (j+1)) : ℝ)/2 := by
  have lt := p_succ_lt P j
  have zo : (zin P (p P j + 1) : ℝ) = zin P (p P j) + sig P j * len P (p P j) := by
    rw [zin_succ, ← sg_len P j le_rfl lt.le, mul_comm]; exact_mod_cast zout_eq P _
  have M0 : (Mc P (p P j) : ℝ)/2 = zin P (p P j) + sig P j * len P (p P j) / 2 := by
    have : (Mc P (p P j) : ℝ) = zin P (p P j) + zout P (p P j) := by exact_mod_cast Mc_eq P _
    rw [this, ← zin_succ, zo]; ring
  have M1 : (Mc P (p P (j+1)) : ℝ)/2 = zin P (p P (j+1)) + sig P j * len P (p P (j+1)) / 2 := by
    have : (Mc P (p P (j+1)) : ℝ) = zin P (p P (j+1)) + zout P (p P (j+1)) := by exact_mod_cast Mc_eq P _
    have z : (zout P (p P (j+1)) : ℝ) = zin P (p P (j+1)) + sig P j * len P (p P (j+1)) := by
      rw [← sg_len P j lt.le le_rfl, mul_comm]; exact_mod_cast zout_eq P _
    rw [this, z]; ring
  have s2 := sig_sq P j
  constructor
  · unfold W zb
    rw [M0, zo]; linear_combination (-(len P (p P j) : ℝ)/2) * s2
  · unfold W zb
    rw [M1, zin_joint P j lt le_rfl]
    linear_combination (Lv P j (p P (j+1)) + (len P (p P (j+1)) : ℝ)/2) * s2

/-- a joint with reversals climbs -/
theorem Vj_pos (j : ℤ) (g : p P j + 2 ≤ p P (j+1)) : 0 < Vj P j := by
  have e := W_lin P j 1
  obtain ⟨a, b⟩ := W_ends P j
  have h : p P j + 1 ∈ Finset.Ioo (p P j) (p P (j+1)) := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  have l := len_joint P j h
  have s := Lv_succ P j (show p P j < p P j + 1 by omega)
  rw [Lv_start, zero_add] at s
  have m := Lv_mono P j (show p P j + 1 + 1 ≤ p P (j+1) by omega)
  have l0 : (0:ℝ) ≤ len P (p P j) := Nat.cast_nonneg _
  have l1 : (0:ℝ) ≤ len P (p P (j+1)) := Nat.cast_nonneg _
  linarith

/-- if the joint does not climb, nothing in it moves -/
theorem gap_one (j : ℤ) (z : ¬0 < Vj P j) : p P (j+1) = p P j + 1 := by
  have := p_succ_lt P j
  by_contra h
  exact z (Vj_pos P j (by omega))

theorem joint_empty (j : ℤ) (h : p P (j+1) = p P j + 1) : Finset.Ioo (p P j) (p P (j+1)) = ∅ := by
  ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega

/-- on the reversal `q`, in the level coordinate -/
theorem on_cell (j : ℤ) {q : ℤ} (hq : q ∈ Finset.Ioo (p P j) (p P (j+1))) (x : ℝ)
    (a : Lv P j q ≤ W P j x) (b : W P j x ≤ Lv P j q + len P q) :
    rr P j q x = (W P j x - Lv P j q) / len P q ∧ jz P j x = pz P q (rr P j q x) := by
  have l := len_joint P j hq
  have e : rr P j q x = (W P j x - Lv P j q) / len P q :=
    cl_id (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
  refine ⟨e, (joint_inside P j x hq fun q' hq' ne => ?_).2.1⟩
  have l' := len_joint P j hq'
  rcases lt_or_gt_of_ne ne with c | c
  · rw [if_pos c]
    refine cl_one ((one_le_div (by linarith)).2 ?_)
    have s := Lv_succ P j (Finset.mem_Ioo.1 hq').1
    have := Lv_mono P j (show q'+1 ≤ q by omega)
    linarith
  · rw [if_neg (by omega)]
    refine cl_zero (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
    have s := Lv_succ P j (Finset.mem_Ioo.1 hq).1
    have := Lv_mono P j (show q+1 ≤ q' by omega)
    linarith

/-! ### The two curves, stretch by stretch -/

variable (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100) (δ : ℝ) (δ0 : 0 < δ) (δ4 : δ ≤ 1/100)
  (per : Function.Periodic o (N P))

/-- the cut curve seen from above, and its height -/
noncomputable def c1 : ℝ → ℂ := zig (g P o δ) fun j _ => g P o δ j 1
noncomputable def h1 : ℝ → ℝ :=
  zig (fun j _ => (Mc P (p P j) : ℝ)/2) fun j x => zb P j x

include small δ0 δ4 per in
theorem front_c : (front P o δ small δ0 (δ4.trans (by norm_num)) per 0).c = c1 P o δ := rfl
include small δ0 δ4 per in
theorem front_h : (front P o δ small δ0 (δ4.trans (by norm_num)) per 0).height0 = h1 P := rfl

theorem sh0_piece (j : ℤ) {x : ℝ} (hx : x ∈ Icc (2*j:ℝ) (2*j+1)) :
    sh0 P x = ps P (p P j) (x - 2*j) ∧ hh0 P x = pz P (p P j) (x - 2*j) := by
  have ends : ∀ j, ps P (p P j) 1 = js P j 0 ∧ pz P (p P j) 1 = jz P j 0
      ∧ js P j 1 = ps P (p P (j+1)) 0 ∧ jz P j 1 = pz P (p P (j+1)) 0 := by
    intro j
    have lt := p_succ_lt P j
    obtain ⟨a, b, -⟩ := joint_face P j 0 (m := p P j + 1) (by omega) (by omega) (joint_ends P j).1
    obtain ⟨c, d, -⟩ := joint_face P j 1 (m := p P (j+1)) lt le_rfl (joint_ends P j).2
    have c3 : cl (3 * (1:ℝ) - 2) = 1 ∧ cl (3 * (1:ℝ)) = 1 ∧ cl (3 * (1:ℝ) - 1) = 1
        ∧ cl (3 * (0:ℝ) - 2) = 0 ∧ cl (3 * (0:ℝ)) = 0 ∧ cl (3 * (0:ℝ) - 1) = 0 :=
      ⟨cl_one (by norm_num), cl_one (by norm_num), cl_one (by norm_num),
        cl_zero (by norm_num), cl_zero (by norm_num), cl_zero (by norm_num)⟩
    obtain ⟨c31, c32, c33, c34, c35, c36⟩ := c3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [a]; unfold ps mid; rw [c31, c32]; push_cast; ring
    · rw [b]; unfold pz; rw [c33, mul_one, zin_succ]
      have : (zout P (p P j) : ℝ) = zin P (p P j) + sg P (p P j) * len P (p P j) := by
        rw [mul_comm]; exact_mod_cast zout_eq P _
      exact this.symm
    · rw [c]; unfold ps; rw [c34, c35]
      have e := mid_in P (p P (j+1) - 1)
      rw [sub_add_cancel] at e
      rw [mid_joint P (j := j) (q := p P (j+1) - 1) (by omega) (by omega)] at e
      rw [e]; push_cast; ring
    · rw [d]; unfold pz; rw [c36, mul_zero, add_zero]
  constructor
  · exact zig_even (fun j => (ends j).1) (fun j => (ends j).2.2.1) j hx
  · exact zig_even (fun j => (ends j).2.1) (fun j => (ends j).2.2.2) j hx

theorem sh0_joint (j : ℤ) {x : ℝ} (hx : x ∈ Icc (2*j+1:ℝ) (2*j+2)) :
    sh0 P x = js P j (x - (2*j+1)) ∧ hh0 P x = jz P j (x - (2*j+1)) := by
  have ends : ∀ j, ps P (p P j) 1 = js P j 0 ∧ pz P (p P j) 1 = jz P j 0
      ∧ js P j 1 = ps P (p P (j+1)) 0 ∧ jz P j 1 = pz P (p P (j+1)) 0 := by
    intro j
    have a := sh0_piece P j (x := 2*j+1) ⟨by linarith, le_rfl⟩
    have b := sh0_piece P (j+1) (x := 2*((j+1 : ℤ) : ℝ)) ⟨le_rfl, by linarith⟩
    have lt := p_succ_lt P j
    obtain ⟨u1, u2, -⟩ := joint_face P j 0 (m := p P j + 1) (by omega) (by omega) (joint_ends P j).1
    obtain ⟨u3, u4, -⟩ := joint_face P j 1 (m := p P (j+1)) lt le_rfl (joint_ends P j).2
    have c31 : cl (3 * (1:ℝ) - 2) = 1 := cl_one (by norm_num)
    have c32 : cl (3 * (1:ℝ)) = 1 := cl_one (by norm_num)
    have c33 : cl (3 * (1:ℝ) - 1) = 1 := cl_one (by norm_num)
    have c34 : cl (3 * (0:ℝ) - 2) = 0 := cl_zero (by norm_num)
    have c35 : cl (3 * (0:ℝ)) = 0 := cl_zero (by norm_num)
    have c36 : cl (3 * (0:ℝ) - 1) = 0 := cl_zero (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [u1]; unfold ps mid; rw [c31, c32]; push_cast; ring
    · rw [u2]; unfold pz; rw [c33, mul_one, zin_succ]
      have : (zout P (p P j) : ℝ) = zin P (p P j) + sg P (p P j) * len P (p P j) := by
        rw [mul_comm]; exact_mod_cast zout_eq P _
      exact this.symm
    · rw [u3]; unfold ps; rw [c34, c35]
      have e := mid_in P (p P (j+1) - 1)
      rw [sub_add_cancel] at e
      rw [mid_joint P (j := j) (q := p P (j+1) - 1) (by omega) (by omega)] at e
      rw [e]; push_cast; ring
    · rw [u4]; unfold pz; rw [c36, mul_zero, add_zero]
  constructor
  · exact zig_odd (fun j => (ends j).1) (fun j => (ends j).2.2.1) j hx
  · exact zig_odd (fun j => (ends j).2.1) (fun j => (ends j).2.2.2) j hx

theorem c1_ends (j : ℤ) : (g P o δ j 1 = Fp P o j ∨ True) := Or.inr trivial

include small δ0 δ4 per in
theorem c1_piece (j : ℤ) {x : ℝ} (hx : x ∈ Icc (2*j:ℝ) (2*j+1)) :
    c1 P o δ x = g P o δ j (x - 2*j) ∧ h1 P x = (Mc P (p P j) : ℝ)/2 := by
  set F := front P o δ small δ0 (δ4.trans (by norm_num)) per 0 with hF
  refine ⟨?_, ?_⟩
  · exact zig_even F.g_h1 F.g_h2 j hx
  · have := zig_even F.z_h1 F.z_h2 j hx
    exact this

include small δ0 δ4 per in
theorem c1_joint (j : ℤ) {x : ℝ} (hx : x ∈ Icc (2*j+1:ℝ) (2*j+2)) :
    c1 P o δ x = Fp P o j ∧ h1 P x = zb P j (x - (2*j+1)) := by
  set F := front P o δ small δ0 (δ4.trans (by norm_num)) per 0 with hF
  refine ⟨?_, ?_⟩
  · have := zig_odd F.g_h1 F.g_h2 j hx
    refine this.trans ?_
    show g P o δ j 1 = _
    exact G_one δ0 (δ4.trans (by norm_num))
  · have := zig_odd F.z_h1 F.z_h2 j hx
    exact this

/-! ### The homotopy -/

noncomputable def shH (t x : ℝ) : ℂ := ((1-t : ℝ) : ℂ) * sh0 P x + (t:ℂ) * c1 P o δ x
noncomputable def zzH (t x : ℝ) : ℝ := (1-t) * hh0 P x + t * h1 P x

theorem dt_shH (t x : ℝ) (m : ℂ) : dt (shH P o δ t x) m = (1-t) * dt (sh0 P x) m + t * dt (c1 P o δ x) m := by
  unfold shH; rw [dot_add_left, dot_real_mul', dot_real_mul']

/-- on `[α, β]` neither curve goes back along the cone about `w`, `σ` -/
def Mon (w : ℂ) (σ α β : ℝ) : Prop :=
  (∀ s : ℝ, s = 1 ∨ s = -1 → MonotoneOn (fun x => dt (sh0 P x) (mf w s)) (Icc α β)
      ∧ MonotoneOn (fun x => dt (c1 P o δ x) (mf w s)) (Icc α β))
    ∧ MonotoneOn (fun x => σ * hh0 P x) (Icc α β) ∧ MonotoneOn (fun x => σ * h1 P x) (Icc α β)

theorem mono_union {f : ℝ → ℝ} {α β γ : ℝ} (a : α ≤ β) (b : β ≤ γ) (x : MonotoneOn f (Icc α β))
    (y : MonotoneOn f (Icc β γ)) : MonotoneOn f (Icc α γ) := by
  have := x.union_right y (isGreatest_Icc a) (isLeast_Icc b)
  rwa [Icc_union_Icc_eq_Icc a b] at this

theorem Mon_union {w : ℂ} {σ α β γ : ℝ} (a : α ≤ β) (b : β ≤ γ) (x : Mon P o δ w σ α β)
    (y : Mon P o δ w σ β γ) : Mon P o δ w σ α γ :=
  ⟨fun s hs => ⟨mono_union a b (x.1 s hs).1 (y.1 s hs).1, mono_union a b (x.1 s hs).2 (y.1 s hs).2⟩,
    mono_union a b x.2.1 y.2.1, mono_union a b x.2.2 y.2.2⟩

/-- the vertical direction `σ` serves the piece `j` -/
def Serves (j : ℤ) (σ : ℝ) : Prop := (σ = 1 ∨ σ = -1) ∧ (sg P (p P j) : ℝ) * len P (p P j) = σ * len P (p P j)

theorem serves_start (j : ℤ) : Serves P j (sig P j) :=
  ⟨by rcases sig_cases P j with h | h <;> rw [h] <;> norm_num, sg_len P j le_rfl (p_succ_lt P j).le⟩

theorem serves_end (j : ℤ) : Serves P (j+1) (sig P j) :=
  ⟨(serves_start P j).1, sg_len P j (p_succ_lt P j).le le_rfl⟩

include small δ0 δ4 per in
/-- a stretch `[A, B]` of the piece `j` -/
theorem Mon_piece (j : ℤ) {w : ℂ} {σ A B : ℝ} (hσ : Serves P j σ) (A0 : 0 ≤ A) (B1 : B ≤ 1)
    (down : ∀ s : ℝ, s = 1 ∨ s = -1 → dt (u (cin P (p P j))) (mf w s) ≤ 0 ∨ 1/3 ≤ A)
    (up : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ dt (u (cout P (p P j))) (mf w s) ∨ B ≤ 2/3)
    (front : ∀ s : ℝ, s = 1 ∨ s = -1 → StrictMonoOn (fun x => dt (g P o δ j x) (mf w s)) (Icc A B)) :
    Mon P o δ w σ (2*j+A) (2*j+B) := by
  have mem : ∀ x ∈ Icc (2*(j:ℝ)+A) (2*j+B), x ∈ Icc (2*(j:ℝ)) (2*j+1) := fun x h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨fun s hs => ⟨fun x hx y hy xy => ?_, fun x hx y hy xy => ?_⟩, fun x hx y hy xy => ?_,
    fun x hx y hy xy => ?_⟩
  · simp only
    rw [(sh0_piece P j (mem x hx)).1, (sh0_piece P j (mem y hy)).1]
    exact ps_mono P _ _ A B (by linarith) (by linarith [hx.1]) (by linarith [hy.2]) (down s hs) (up s hs)
  · simp only
    rw [(c1_piece P o small δ δ0 δ4 per j (mem x hx)).1, (c1_piece P o small δ δ0 δ4 per j (mem y hy)).1]
    exact (front s hs).monotoneOn ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  · simp only
    rw [(sh0_piece P j (mem x hx)).2, (sh0_piece P j (mem y hy)).2]
    unfold pz
    have m := cl_mono (show 3*(x - 2*j) - 1 ≤ 3*(y-2*j) - 1 by linarith)
    have k : σ * ((sg P (p P j) : ℝ) * len P (p P j)) = len P (p P j) := by
      rw [hσ.2]; rcases hσ.1 with h | h <;> rw [h] <;> ring
    have l0 : (0:ℝ) ≤ len P (p P j) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left m l0
    have e : ∀ r : ℝ, σ * ((zin P (p P j) : ℝ) + sg P (p P j) * len P (p P j) * r)
        = σ * zin P (p P j) + len P (p P j) * r := fun r => by linear_combination r * k
    rw [e, e]; linarith
  · simp only
    rw [(c1_piece P o small δ δ0 δ4 per j (mem x hx)).2, (c1_piece P o small δ δ0 δ4 per j (mem y hy)).2]

include small δ0 δ4 per in
/-- the start of a piece -/
theorem Mon_start (j : ℤ) {σ : ℝ} (hσ : Serves P j σ) : Mon P o δ (w0 P o j) σ (2*j) (2*j+2/3) := by
  have := Mon_piece P o small δ δ0 δ4 per j (w := w0 P o j) (A := 0) (B := 2/3) hσ le_rfl (by norm_num)
    (fun s hs => Or.inl ?_) (fun s _ => Or.inr le_rfl) (fun s hs => start_g P o small δ δ0 δ4 j hs)
  · rwa [add_zero] at this
  · obtain ⟨-, fe, -, fw⟩ := start_facts P o j
    have := mf_ge (s := s) hs fe
    rw [norm_neg, norm_u (cin_hor P _), one_mul, dot_neg_left] at this
    linarith

include small δ0 δ4 per in
/-- the end of a piece -/
theorem Mon_end (j : ℤ) {σ : ℝ} (hσ : Serves P j σ) : Mon P o δ (w1 P o j) σ (2*j+1/3) (2*j+1) := by
  refine Mon_piece P o small δ δ0 δ4 per j (w := w1 P o j) (A := 1/3) (B := 1) hσ (by norm_num) le_rfl
    (fun s _ => Or.inr le_rfl) (fun s hs => Or.inl ?_) (fun s hs => end_g P o small δ δ0 δ4 j hs)
  obtain ⟨-, fe, -, fw⟩ := end_facts P o j
  have := mf_ge (s := s) hs fe
  rw [norm_u (cout_hor P _), one_mul] at this
  linarith

include small δ0 δ4 per in
/-- the middle of a piece -/
theorem Mon_mid (j : ℤ) {σ : ℝ} (hσ : Serves P j σ) : Mon P o δ (wm P j) σ (2*j+1/4) (2*j+3/4) := by
  obtain ⟨fa, fb, -, -, fw⟩ := mid_facts P j
  refine Mon_piece P o small δ δ0 δ4 per j (w := wm P j) (A := 1/4) (B := 3/4) hσ (by norm_num) (by norm_num)
    (fun s hs => Or.inl ?_) (fun s hs => Or.inl ?_) (fun s hs => mid_g P o small δ δ0 δ4 j hs)
  · have := mf_ge (s := s) hs fa
    rw [norm_neg, norm_u (cin_hor P _), one_mul, dot_neg_left] at this
    linarith
  · have := mf_ge (s := s) hs fb
    rw [norm_u (cout_hor P _), one_mul] at this
    linarith

include small δ0 δ4 per in
/-- a stretch of a joint -/
theorem Mon_joint (j : ℤ) {w : ℂ} {y1 y2 : ℝ} (a : 0 ≤ y1) (b : y2 ≤ 1)
    (cells : ∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), ∀ s : ℝ, s = 1 ∨ s = -1 →
      (W P j y2 ≤ Lv P j q ∨ Lv P j q + len P q ≤ W P j y1) ∨
      (W P j y2 ≤ Lv P j q + 2 * len P q / 3 ∧ dt (u (cout P q)) (mf w s) ≤ 0) ∨
      (Lv P j q + len P q / 3 ≤ W P j y1 ∧ 0 ≤ dt (u (cout P q)) (mf w s))) :
    Mon P o δ w (sig P j) (2*j+1+y1) (2*j+1+y2) := by
  have mem : ∀ x ∈ Icc (2*(j:ℝ)+1+y1) (2*j+1+y2), x ∈ Icc (2*(j:ℝ)+1) (2*j+2) := fun x h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have V := Vj_nonneg P j
  have Wm : Monotone (W P j) := fun u v uv => by
    rw [W_lin P j u, W_lin P j v]
    have := mul_le_mul_of_nonneg_left uv V
    linarith
  refine ⟨fun s hs => ⟨fun x hx y hy xy => ?_, fun x hx y hy _ => ?_⟩, fun x hx y hy xy => ?_,
    fun x hx y hy xy => ?_⟩
  · simp only
    rw [(sh0_joint P j (mem x hx)).1, (sh0_joint P j (mem y hy)).1]
    set u1 := x - (2*(j:ℝ)+1) with hu1
    set u2 := y - (2*(j:ℝ)+1) with hu2
    have l1 : y1 ≤ u1 := by rw [hu1]; linarith [hx.1]
    have l2 : u2 ≤ y2 := by rw [hu2]; linarith [hy.2]
    have l12 : u1 ≤ u2 := by rw [hu1, hu2]; linarith
    have e : ∀ v : ℝ, dt (js P j v) (mf w s) = dt (mid P (p P j)) (mf w s)
        + ∑ q ∈ Finset.Ioo (p P j) (p P (j+1)),
          (cl (3 * rr P j q v - 2) - cl (3 * rr P j q v)) / 2 * dt (u (cout P q)) (mf w s) := by
      intro v
      unfold js
      rw [dot_add_left]
      congr 1
      have lin : ∀ (S : Finset ℤ) (f : ℤ → ℂ), dt (∑ q ∈ S, f q) (mf w s) = ∑ q ∈ S, dt (f q) (mf w s) := by
        intro S f
        unfold dt
        rw [Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      rw [lin]
      exact Finset.sum_congr rfl fun q _ => by rw [dot_real_mul]
    rw [e, e]
    refine add_le_add le_rfl (Finset.sum_le_sum fun q hq => ?_)
    have lq := len_joint P j hq
    have rm := rr_mono P j hq l12
    have W1 := Wm l1
    have W2 := Wm l2
    have W12 := Wm l12
    have rdef : ∀ v, rr P j q v = cl ((W P j v - Lv P j q) / len P q) := fun _ => rfl
    have low : ∀ v, W P j v ≤ Lv P j q → rr P j q v = 0 := fun v h => by
      rw [rdef]; exact cl_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have high : ∀ v, Lv P j q + len P q ≤ W P j v → rr P j q v = 1 := fun v h => by
      rw [rdef]; exact cl_one ((one_le_div (by linarith)).2 (by linarith))
    rcases cells q hq s hs with (c | c) | ⟨c, d⟩ | ⟨c, d⟩
    · rw [low u1 (by linarith), low u2 (by linarith)]
    · rw [high u1 (by linarith), high u2 (by linarith)]
    · have top : rr P j q u2 ≤ 2/3 := by
        rw [rdef]
        refine max_le (by norm_num) (le_trans (min_le_left _ _) ?_)
        rw [div_le_iff₀ (by linarith)]; linarith
      refine mul_le_mul_of_nonpos_right ?_ d
      rw [cl_zero (y := 3 * rr P j q u1 - 2) (by linarith), cl_zero (y := 3 * rr P j q u2 - 2) (by linarith)]
      have := cl_mono (show 3 * rr P j q u1 ≤ 3 * rr P j q u2 by linarith)
      linarith
    · have bot : 1/3 ≤ rr P j q u1 := by
        rw [rdef]
        have : 1/3 ≤ (W P j u1 - Lv P j q) / len P q := by
          rw [le_div_iff₀ (by linarith)]; linarith
        exact le_trans (le_min this (by norm_num)) (le_max_right _ _)
      refine mul_le_mul_of_nonneg_right ?_ d
      rw [cl_one (y := 3 * rr P j q u1) (by linarith), cl_one (y := 3 * rr P j q u2) (by linarith)]
      have := cl_mono (show 3 * rr P j q u1 - 2 ≤ 3 * rr P j q u2 - 2 by linarith)
      linarith
  · simp only
    rw [(c1_joint P o small δ δ0 δ4 per j (mem x hx)).1, (c1_joint P o small δ δ0 δ4 per j (mem y hy)).1]
  · simp only
    rw [(sh0_joint P j (mem x hx)).2, (sh0_joint P j (mem y hy)).2]
    unfold jz
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun q hq => ?_)
    have rm := rr_mono P j hq (show x - (2*(j:ℝ)+1) ≤ y - (2*j+1) by linarith)
    have m := cl_mono (show 3 * rr P j q (x - (2*j+1)) - 1 ≤ 3 * rr P j q (y - (2*j+1)) - 1 by linarith)
    have e : ∀ r : ℝ, (sig P j : ℝ) * (sig P j * len P q * r) = len P q * r := fun r => by
      linear_combination ((len P q : ℝ) * r) * sig_sq P j
    rw [e, e]
    exact mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)
  · simp only
    rw [(c1_joint P o small δ δ0 δ4 per j (mem x hx)).2, (c1_joint P o small δ δ0 δ4 per j (mem y hy)).2]
    have e : ∀ v : ℝ, (sig P j : ℝ) * zb P j v = sig P j * zb P j 0 + Vj P j * v := fun v => by
      unfold zb Vj; ring
    rw [e (x - (2*(j:ℝ)+1)), e (y - (2*(j:ℝ)+1))]
    have := mul_le_mul_of_nonneg_left (show x - (2*(j:ℝ)+1) ≤ y - (2*j+1) by linarith) V
    linarith

/-! ### The joint stretches -/

theorem first_rev (j : ℤ) (g : p P j + 2 ≤ p P (j+1)) : u (cout P (p P j + 1)) = -u (cout P (p P j)) := by
  have r : IsR P (p P j + 1) := between P (j := j) (by omega) (by omega)
  rw [show cout P (p P j + 1) = cin P (p P j + 1) from r.symm, cin_succ, u_opp]

theorem last_rev (j : ℤ) (g : p P j + 2 ≤ p P (j+1)) :
    u (cout P (p P (j+1) - 1)) = -u (cin P (p P (j+1))) := by
  have c := cin_succ P (p P (j+1) - 1)
  rw [sub_add_cancel] at c
  rw [c, u_opp, neg_neg]

include small δ0 δ4 per in
theorem Mon_first (j : ℤ) {y2 : ℝ} (b : y2 ≤ 1) (y0 : 0 ≤ y2)
    (h : p P j + 2 ≤ p P (j+1) → W P j y2 ≤ 2 * len P (p P j + 1) / 3) :
    Mon P o δ (w1 P o j) (sig P j) (2*j+1) (2*j+1+y2) := by
  have := Mon_joint P o small δ δ0 δ4 per j (w := w1 P o j) (y1 := 0) le_rfl b fun q hq s hs => by
    have q1 := Finset.mem_Ioo.1 hq
    have g : p P j + 2 ≤ p P (j+1) := by omega
    have hw := h g
    by_cases c : q = p P j + 1
    · refine Or.inr (Or.inl ⟨by rw [c, Lv_start, zero_add]; exact hw, ?_⟩)
      rw [c, first_rev P j g, dot_neg_left]
      obtain ⟨-, fe, -, fw⟩ := end_facts P o j
      have := mf_ge (s := s) hs fe
      rw [norm_u (cout_hor P _), one_mul] at this
      linarith
    · refine Or.inl (Or.inl ?_)
      have m := Lv_mono P j (show p P j + 1 + 1 ≤ q by omega)
      have e := Lv_succ P j (show p P j < p P j + 1 by omega)
      rw [Lv_start, zero_add] at e
      have l := len_joint P j (q := p P j + 1) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
      linarith
  rwa [add_zero] at this

include small δ0 δ4 per in
theorem Mon_last (j : ℤ) {y1 : ℝ} (a : 0 ≤ y1) (b : y1 ≤ 1) (g : p P j + 2 ≤ p P (j+1))
    (h : Lv P j (p P (j+1) - 1) + len P (p P (j+1) - 1) / 3 ≤ W P j y1) :
    Mon P o δ (w0 P o (j+1)) (sig P j) (2*j+1+y1) (2*j+2) := by
  have := Mon_joint P o small δ δ0 δ4 per j (w := w0 P o (j+1)) (y2 := 1) a le_rfl fun q hq s hs => by
    have q1 := Finset.mem_Ioo.1 hq
    by_cases c : q = p P (j+1) - 1
    · refine Or.inr (Or.inr ⟨by rw [c]; exact h, ?_⟩)
      rw [c, last_rev P j g, dot_neg_left]
      obtain ⟨-, fe, -, fw⟩ := start_facts P o (j+1)
      have := mf_ge (s := s) hs fe
      rw [norm_neg, norm_u (cin_hor P _), one_mul, dot_neg_left] at this
      linarith
    · refine Or.inl (Or.inr ?_)
      have m := Lv_mono P j (show q + 1 ≤ p P (j+1) - 1 by omega)
      have e := Lv_succ P j q1.1
      have l := len_joint P j (q := p P (j+1) - 1) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
      linarith
  rwa [show 2*(j:ℝ)+1+1 = 2*j+2 by ring] at this

include small δ0 δ4 per in
theorem Mon_between (j q : ℤ) (q0 : p P j < q) (q1 : q + 1 < p P (j+1)) {y1 y2 : ℝ} (a : 0 ≤ y1) (b : y2 ≤ 1)
    (h : Lv P j q + len P q / 3 ≤ W P j y1) (h' : W P j y2 ≤ Lv P j (q+1) + 2 * len P (q+1) / 3) :
    Mon P o δ (u (cout P q)) (sig P j) (2*j+1+y1) (2*j+1+y2) := by
  refine Mon_joint P o small δ δ0 δ4 per j a b fun r hr s hs => ?_
  have r1 := Finset.mem_Ioo.1 hr
  have un : ‖u (cout P q)‖ = 1 := norm_u (cout_hor P q)
  have self : 8 * 1 - 1 ≤ dt (u (cout P q)) (mf (u (cout P q)) s) := by
    have := mf_ge (a := u (cout P q)) (w := u (cout P q)) (c := 1) hs (le_of_eq (dot_u_self (cout_hor P q)).symm)
    rwa [un, one_mul] at this
  have nxt : u (cout P (q+1)) = -u (cout P q) := by
    have rv : IsR P (q+1) := between P (by omega) q1
    rw [show cout P (q+1) = cin P (q+1) from rv.symm, cin_succ, u_opp]
  have e := Lv_succ P j q0
  have lq := len_joint P j (q := q) (Finset.mem_Ioo.2 ⟨q0, by omega⟩)
  by_cases c : r = q
  · refine Or.inr (Or.inr ⟨by rw [c]; exact h, ?_⟩)
    rw [c]; linarith
  by_cases c' : r = q+1
  · refine Or.inr (Or.inl ⟨by rw [c']; exact h', ?_⟩)
    rw [c', nxt, dot_neg_left]; linarith
  rcases lt_or_gt_of_ne c with d | d
  · refine Or.inl (Or.inr ?_)
    have m := Lv_mono P j (show r + 1 ≤ q by omega)
    have f := Lv_succ P j r1.1
    linarith
  · refine Or.inl (Or.inl ?_)
    have m := Lv_mono P j (show q + 1 + 1 ≤ r by omega)
    have f := Lv_succ P j (show p P j < q+1 by omega)
    have l := len_joint P j (q := q+1) (Finset.mem_Ioo.2 ⟨by omega, q1⟩)
    linarith

/-! ### Where the homotopy moves -/

include small δ0 δ4 per in
/-- at the two ends of a piece the homotopy never rests -/
theorem piece_end_inj (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (j : ℤ) {a b : ℝ}
    (h : (0 ≤ a ∧ b ≤ 1/3) ∨ (2/3 ≤ a ∧ b ≤ 1)) (ab : a < b) :
    shH P o δ t (2*j+a) ≠ shH P o δ t (2*j+b) := by
  intro e
  have key : ∀ (m : ℂ), dt (ps P (p P j) a) m ≤ dt (ps P (p P j) b) m →
      dt (g P o δ j a) m < dt (g P o δ j b) m → (t = 0 → dt (ps P (p P j) a) m < dt (ps P (p P j) b) m) → False := by
    intro m p1 p2 p3
    have a01 : 0 ≤ a ∧ a ≤ 1 := by rcases h with ⟨x, y⟩ | ⟨x, y⟩ <;> constructor <;> linarith
    have b01 : 0 ≤ b ∧ b ≤ 1 := by rcases h with ⟨x, y⟩ | ⟨x, y⟩ <;> constructor <;> linarith
    have mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*(j:ℝ)+x ∈ Icc (2*(j:ℝ)) (2*j+1) := fun x u v => ⟨by linarith, by linarith⟩
    have val : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → dt (shH P o δ t (2*j+x)) m
        = (1-t) * dt (ps P (p P j) x) m + t * dt (g P o δ j x) m := by
      intro x u v
      rw [dt_shH, (sh0_piece P j (mem x u v)).1, (c1_piece P o small δ δ0 δ4 per j (mem x u v)).1,
        add_sub_cancel_left]
    have E := congrArg (fun z => dt z m) e
    simp only at E
    rw [val a a01.1 a01.2, val b b01.1 b01.2] at E
    rcases eq_or_lt_of_le t0 with z | z
    · have := p3 z.symm
      rw [← z] at E; linarith
    · have x := mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 t1)
      have y := mul_lt_mul_of_pos_left p2 z
      linarith
  have es : cin P (p P j) ≠ cout P (p P j) := piece_dirs P j
  obtain ⟨se, -⟩ := axis_facts _ _ (cin_hor P (p P j)) (cout_hor P (p P j)) es
  have ss := dot_u_self (cout_hor P (p P j))
  have ee := dot_u_self (cin_hor P (p P j))
  rcases h with ⟨a0, b3⟩ | ⟨a3, b1⟩
  · have mon := (start_g P o small δ δ0 δ4 j (s := 1) (Or.inl rfl))
    have g1 := mon ⟨a0, by linarith⟩ ⟨by linarith, by linarith⟩ ab
    have ps1 : dt (ps P (p P j) a) (mf (w0 P o j) 1) ≤ dt (ps P (p P j) b) (mf (w0 P o j) 1) := by
      obtain ⟨-, fe, -, fw⟩ := start_facts P o j
      have := mf_ge (s := 1) (Or.inl rfl) fe
      rw [norm_neg, norm_u (cin_hor P _), one_mul, dot_neg_left] at this
      exact ps_mono P _ _ 0 (2/3) ab.le a0 (by linarith) (Or.inl (by linarith)) (Or.inr le_rfl)
    rcases eq_or_lt_of_le t0 with z | z
    swap
    · exact key _ ps1 g1 fun c => absurd c z.ne'
    · -- the polygon itself
      have strict : dt (ps P (p P j) a) (-u (cin P (p P j))) < dt (ps P (p P j) b) (-u (cin P (p P j))) := by
        rw [dot_ps, dot_ps, cl_id (y := 3*a) (by linarith) (by linarith), cl_id (y := 3*b) (by linarith) (by linarith),
          cl_zero (y := 3*a-2) (by linarith), cl_zero (y := 3*b-2) (by linarith), dot_neg_right, dot_neg_right, ee]
        linarith
      have mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*(j:ℝ)+x ∈ Icc (2*(j:ℝ)) (2*j+1) := fun x u v => ⟨by linarith, by linarith⟩
      have E := congrArg (fun z => dt z (-u (cin P (p P j)))) e
      simp only at E
      rw [dt_shH, dt_shH, ← z, (sh0_piece P j (mem a a0 (by linarith))).1,
        (sh0_piece P j (mem b (by linarith) (by linarith))).1, add_sub_cancel_left, add_sub_cancel_left] at E
      linarith
  · have mon := (end_g P o small δ δ0 δ4 j (s := 1) (Or.inl rfl))
    have g1 := mon ⟨by linarith, by linarith⟩ ⟨by linarith, b1⟩ ab
    have ps1 : dt (ps P (p P j) a) (mf (w1 P o j) 1) ≤ dt (ps P (p P j) b) (mf (w1 P o j) 1) := by
      obtain ⟨-, fe, -, fw⟩ := end_facts P o j
      have := mf_ge (s := 1) (Or.inl rfl) fe
      rw [norm_u (cout_hor P _), one_mul] at this
      exact ps_mono P _ _ (1/3) 1 ab.le (by linarith) b1 (Or.inr le_rfl) (Or.inl (by linarith))
    rcases eq_or_lt_of_le t0 with z | z
    swap
    · exact key _ ps1 g1 fun c => absurd c z.ne'
    · have strict : dt (ps P (p P j) a) (u (cout P (p P j))) < dt (ps P (p P j) b) (u (cout P (p P j))) := by
        rw [dot_ps, dot_ps, cl_one (y := 3*a) (by linarith), cl_one (y := 3*b) (by linarith),
          cl_id (y := 3*a-2) (by linarith) (by linarith), cl_id (y := 3*b-2) (by linarith) (by linarith), ss]
        linarith
      have mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*(j:ℝ)+x ∈ Icc (2*(j:ℝ)) (2*j+1) := fun x u v => ⟨by linarith, by linarith⟩
      have E := congrArg (fun z => dt z (u (cout P (p P j)))) e
      simp only at E
      rw [dt_shH, dt_shH, ← z, (sh0_piece P j (mem a (by linarith) (by linarith))).1,
        (sh0_piece P j (mem b (by linarith) b1)).1, add_sub_cancel_left, add_sub_cancel_left] at E
      linarith

include small δ0 δ4 per in
/-- along a climbing joint: a rest does not get past the next vertical run -/
theorem joint_stop (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (j : ℤ) (g : p P j + 2 ≤ p P (j+1)) {q : ℤ}
    (hq : q ∈ Finset.Ioo (p P j) (p P (j+1))) {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (b1 : b ≤ 1)
    (rest : ∀ x ∈ Icc a b, zzH P t (2*j+1+x) = zzH P t (2*j+1+a))
    (h : W P j a ≤ Lv P j q + len P q / 2) : W P j b ≤ max (W P j a) (Lv P j q + len P q / 3) := by
  have V := Vj_pos P j g
  have lq := len_joint P j hq
  have mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*(j:ℝ)+1+x ∈ Icc (2*(j:ℝ)+1) (2*j+2) := fun x u v =>
    ⟨by linarith, by linarith⟩
  have val : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → zzH P t (2*j+1+x) = (1-t) * jz P j x + t * zb P j x := by
    intro x u v
    unfold zzH
    have c := c1_joint P (fun _ => 0) (by simp) (1/100) (by norm_num) le_rfl (fun _ => rfl) j (mem x u v)
    rw [(sh0_joint P j (mem x u v)).2, c.2, add_sub_cancel_left]
  have Wm : ∀ u v : ℝ, u ≤ v → W P j u ≤ W P j v := fun u v uv => by
    rw [W_lin P j u, W_lin P j v]
    have := mul_le_mul_of_nonneg_left uv V.le
    linarith
  by_contra c
  push_neg at c
  set A := max (W P j a) (Lv P j q + len P q / 3) with hA
  have A1 : A < Lv P j q + 2 * len P q / 3 := by
    rw [hA]; exact max_lt (by linarith) (by linarith)
  set B := min (W P j b) (Lv P j q + 2 * len P q / 3) with hB
  have AB : A < B := lt_min c A1
  set x := (A - W P j 0) / Vj P j with hx
  set y := (B - W P j 0) / Vj P j with hy
  have Wx : W P j x = A := by rw [W_lin, hx]; field_simp; ring
  have Wy : W P j y = B := by rw [W_lin, hy]; field_simp; ring
  have inv : ∀ u v : ℝ, W P j u ≤ W P j v → u ≤ v := fun u v h => by
    rw [W_lin P j u, W_lin P j v] at h
    exact le_of_mul_le_mul_left (by linarith) V
  have ax : a ≤ x := inv _ _ (by rw [Wx]; exact le_max_left _ _)
  have xy : x ≤ y := inv _ _ (by rw [Wx, Wy]; exact AB.le)
  have yb : y ≤ b := inv _ _ (by rw [Wy]; exact min_le_left _ _)
  have ex := rest x ⟨ax, xy.trans yb⟩
  have ey := rest y ⟨ax.trans xy, yb⟩
  have eq := ex.trans ey.symm
  rw [val x (a0.trans ax) (xy.trans (yb.trans b1)), val y (a0.trans (ax.trans xy)) (yb.trans b1)] at eq
  have Al : Lv P j q + len P q / 3 ≤ A := le_max_right _ _
  have Bu : B ≤ Lv P j q + 2 * len P q / 3 := min_le_right _ _
  have cx := on_cell P j hq x (by rw [Wx]; linarith) (by rw [Wx]; linarith)
  have cy := on_cell P j hq y (by rw [Wy]; linarith) (by rw [Wy]; linarith)
  have zbs : (sig P j : ℝ) * zb P j y - sig P j * zb P j x = Vj P j * (y - x) := by unfold zb Vj; ring
  have xy' : x < y := by
    rcases eq_or_lt_of_le xy with e | l
    · rw [e, Wy] at Wx; exact absurd AB (by rw [Wx]; exact lt_irrefl _)
    · exact l
  have jzs : (sig P j : ℝ) * jz P j x < sig P j * jz P j y := by
    rw [cx.2, cy.2]
    unfold pz
    have r : ∀ v : ℝ, (sig P j : ℝ) * ((zin P q : ℝ) + sg P q * len P q * v)
        = sig P j * zin P q + len P q * v := fun v => by
      have q1 := Finset.mem_Ioo.1 hq
      rw [sg_len P j q1.1.le q1.2.le]
      linear_combination ((len P q : ℝ) * v) * sig_sq P j
    rw [r, r]
    have rx : rr P j q x = (A - Lv P j q) / len P q := by rw [cx.1, Wx]
    have ry : rr P j q y = (B - Lv P j q) / len P q := by rw [cy.1, Wy]
    have l0 : (0:ℝ) < len P q := by linarith
    have r1 : 1/3 ≤ rr P j q x := by rw [rx, le_div_iff₀ l0]; linarith
    have r2 : rr P j q x < rr P j q y := by
      rw [rx, ry]; exact div_lt_div_of_pos_right (by linarith) l0
    have r3 : rr P j q y ≤ 2/3 := by rw [ry, div_le_iff₀ l0]; linarith
    rw [cl_id (y := 3 * rr P j q x - 1) (by linarith) (by linarith),
      cl_id (y := 3 * rr P j q y - 1) (by linarith) (by linarith)]
    have := mul_lt_mul_of_pos_left (show 3 * rr P j q x - 1 < 3 * rr P j q y - 1 by linarith) l0
    linarith
  have zbl : (sig P j : ℝ) * zb P j x < sig P j * zb P j y := by
    have := mul_pos V (sub_pos.2 xy')
    linarith
  have E : (1-t) * ((sig P j : ℝ) * jz P j x) + t * (sig P j * zb P j x)
      = (1-t) * (sig P j * jz P j y) + t * (sig P j * zb P j y) := by
    linear_combination (sig P j : ℝ) * eq
  rcases eq_or_lt_of_le t0 with z | z
  · rw [← z] at E; linarith
  · have u1 := mul_le_mul_of_nonneg_left jzs.le (sub_nonneg.2 t1)
    have u2 := mul_lt_mul_of_pos_left zbl z
    linarith

/-! ### A rest lies well inside a stretch -/

theorem nw1 (j : ℤ) : 1 ≤ ‖w1 P o j‖ := by
  have a := (end_facts P o j).2.1
  have := dot_le (u (cout P (p P j))) (w1 P o j)
  rw [norm_u (cout_hor P _), one_mul] at this
  linarith [(le_abs_self _).trans this]

theorem nw0 (j : ℤ) : 1 ≤ ‖w0 P o j‖ := by
  have a := (start_facts P o j).2.1
  have := dot_le (-u (cin P (p P j))) (w0 P o j)
  rw [norm_neg, norm_u (cin_hor P _), one_mul] at this
  linarith [(le_abs_self _).trans this]

/-- the level coordinate takes the value `c` once -/
theorem point (j : ℤ) (g : p P j + 2 ≤ p P (j+1)) (c : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ Lv P j (p P (j+1))) :
    0 ≤ (c - W P j 0) / Vj P j ∧ (c - W P j 0) / Vj P j ≤ 1 ∧ W P j ((c - W P j 0) / Vj P j) = c := by
  have V := Vj_pos P j g
  obtain ⟨e0, e1⟩ := W_ends P j
  have l0 : (0:ℝ) ≤ len P (p P j) := Nat.cast_nonneg _
  have l1 : (0:ℝ) ≤ len P (p P (j+1)) := Nat.cast_nonneg _
  have lin := W_lin P j 1
  refine ⟨div_nonneg (by linarith) V.le, (div_le_one V).2 (by linarith), ?_⟩
  rw [W_lin]; field_simp; ring

theorem W_inv (j : ℤ) (g : p P j + 2 ≤ p P (j+1)) (u v : ℝ) (h : W P j u < W P j v) : u < v := by
  have V := Vj_pos P j g
  rw [W_lin P j u, W_lin P j v] at h
  exact lt_of_mul_lt_mul_left (by linarith) V.le

/-- there is a stretch around `[x0, x1]` -/
def Covered (x0 x1 : ℝ) : Prop :=
  ∃ w : ℂ, ∃ σ α β : ℝ, 1 ≤ ‖w‖ ∧ (σ = 1 ∨ σ = -1) ∧ α < x0 ∧ x1 < β ∧ Mon P o δ w σ α β

include small δ0 δ4 per in
/-- the one stretch around a joint without reversals -/
theorem short (x0 x1 : ℝ) (j : ℤ) (g : p P (j+1) = p P j + 1) (a : 2*(j:ℝ)+1/3 < x0) (b : x1 < 2*j+2+2/3) :
    Covered P o δ x0 x1 := by
  refine ⟨w1 P o j, sig P j, _, _, nw1 P o j, (serves_start P j).1, a, b, ?_⟩
  have A := Mon_end P o small δ δ0 δ4 per j (serves_start P j)
  have B := Mon_first P o small δ δ0 δ4 per j (y2 := 1) le_rfl zero_le_one fun h => by omega
  have C := Mon_start P o small δ δ0 δ4 per (j+1) (serves_end P j)
  have w : w0 P o (j+1) = w1 P o j := by
    have c : cin P (p P (j+1)) = (cout P (p P j)).opp := by rw [g, cin_succ]
    unfold w0 w1
    rw [add_sub_cancel_right, c, u_opp]; ring
  rw [w] at C
  have e1 : 2*(j:ℝ)+1+1 = 2*((j+1 : ℤ) : ℝ) := by push_cast; ring
  have e2 : 2*((j+1 : ℤ) : ℝ) + 2/3 = 2*j+2+2/3 := by push_cast; ring
  rw [e1] at B
  rw [e2] at C
  have e3 : 2*((j+1 : ℤ) : ℝ) = 2*j+2 := by push_cast; ring
  rw [e3] at B C
  exact Mon_union P o δ (by linarith) (by linarith) (Mon_union P o δ (by linarith) (by linarith) A B) C

/-- the curves are constant on `[x0, x1]` at the time `t` -/
def Rest (t x0 x1 : ℝ) : Prop := ∀ x ∈ Icc x0 x1, shH P o δ t x = shH P o δ t x0 ∧ zzH P t x = zzH P t x0

include small δ0 δ4 per in
/-- no rest goes through an end of a piece -/
theorem stop (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (x0 x1 : ℝ) (rest : Rest P o δ t x0 x1) (j : ℤ) (a b : ℝ)
    (h : (0 ≤ a ∧ b ≤ 1/3) ∨ (2/3 ≤ a ∧ b ≤ 1)) (ab : a < b) (l : x0 ≤ 2*j+a) (u : 2*j+b ≤ x1) : False := by
  have p1 := (rest (2*j+a) ⟨l, by linarith⟩).1
  have p2 := (rest (2*j+b) ⟨by linarith, u⟩).1
  exact piece_end_inj P o small δ δ0 δ4 per t t0 t1 j h ab (p1.trans p2.symm)

include small δ0 δ4 per in
theorem cover_piece (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (x0 x1 : ℝ) (le : x0 ≤ x1) (rest : Rest P o δ t x0 x1)
    (j : ℤ) (fl : 2*(j:ℝ) ≤ x0) (fu : x0 < 2*j+1) : Covered P o δ x0 x1 := by
  have stop := stop P o small δ δ0 δ4 per t t0 t1 x0 x1 rest
  have short := short P o small δ δ0 δ4 per x0 x1
  have inv := W_inv P
  set f := x0 - 2*(j:ℝ) with hf
  have f0 : 0 ≤ f := by rw [hf]; linarith
  have f1 : f < 1 := by rw [hf]; linarith
  have x0f : x0 = 2*j+f := by rw [hf]; ring
  by_cases low : f < 3/10
  · have top : x1 < 2*(j:ℝ)+1/3 := by
      by_contra c
      exact stop j f (1/3) (Or.inl ⟨f0, le_rfl⟩) (by linarith) (by linarith) (by linarith)
    obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by ring⟩
    have ei : 2*((i+1 : ℤ) : ℝ) = 2*i+2 := by push_cast; ring
    rw [ei] at x0f top
    by_cases g : p P i + 2 ≤ p P (i+1)
    swap
    · have g' : p P (i+1) = p P i + 1 := by have := p_succ_lt P i; omega
      exact short i g' (by linarith) (by linarith)
    have lb := len_joint P i (q := p P (i+1) - 1) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
    have sL := Lv_succ P i (show p P i < p P (i+1) - 1 by omega)
    rw [sub_add_cancel] at sL
    have L0 : 0 ≤ Lv P i (p P (i+1) - 1) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    set c := Lv P i (p P (i+1) - 1) + len P (p P (i+1) - 1) / 3 with hc
    obtain ⟨y0, y1, Wy⟩ := point P i g c (by linarith) (by rw [hc]; linarith)
    set y := (c - W P i 0) / Vj P i with hy
    have y1' : y < 1 := by
      refine inv i g y 1 ?_
      rw [Wy, (W_ends P i).2]
      have : (0:ℝ) ≤ len P (p P (i+1)) := Nat.cast_nonneg _
      linarith
    refine ⟨w0 P o (i+1), sig P i, 2*i+1+y, 2*i+2+2/3, nw0 P o _, (serves_start P i).1, by linarith, by linarith, ?_⟩
    have A := Mon_last P o small δ δ0 δ4 per i y0 y1'.le g (le_of_eq Wy.symm)
    have B := Mon_start P o small δ δ0 δ4 per (i+1) (serves_end P i)
    rw [ei] at B
    exact Mon_union P o δ (by linarith) (by linarith) A B
  by_cases high : 7/10 < f
  · have top : x1 ≤ 2*(j:ℝ)+1 := by
      by_contra c
      exact stop j f 1 (Or.inr ⟨by linarith, le_rfl⟩) f1 (by linarith) (by linarith)
    by_cases g : p P j + 2 ≤ p P (j+1)
    swap
    · have g' : p P (j+1) = p P j + 1 := by have := p_succ_lt P j; omega
      exact short j g' (by linarith) (by linarith)
    have l1 := len_joint P j (q := p P j + 1) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
    have s1 := Lv_succ P j (show p P j < p P j + 1 by omega)
    rw [Lv_start, zero_add] at s1
    have m1 := Lv_mono P j (show p P j + 1 + 1 ≤ p P (j+1) by omega)
    set c := 2 * (len P (p P j + 1) : ℝ) / 3 with hc
    obtain ⟨y0, y1, Wy⟩ := point P j g c (by rw [hc]; linarith) (by rw [hc]; linarith)
    set y := (c - W P j 0) / Vj P j with hy
    have yp : 0 < y := by
      refine inv j g 0 y ?_
      rw [Wy, (W_ends P j).1]
      have : (0:ℝ) ≤ len P (p P j) := Nat.cast_nonneg _
      linarith
    refine ⟨w1 P o j, sig P j, 2*j+1/3, 2*j+1+y, nw1 P o _, (serves_start P j).1, by linarith, by linarith, ?_⟩
    have A := Mon_end P o small δ δ0 δ4 per j (serves_start P j)
    have B := Mon_first P o small δ δ0 δ4 per j y1 y0 fun _ => le_of_eq Wy
    exact Mon_union P o δ (by linarith) (by linarith) A B
  · push_neg at low high
    have top : x1 ≤ 2*(j:ℝ)+7/10 := by
      by_contra c
      push_neg at c
      rcases le_or_gt f (2/3) with k | k
      · exact stop j (2/3) (7/10) (Or.inr ⟨le_rfl, by norm_num⟩) (by norm_num) (by linarith) c.le
      · exact stop j f (min (x1 - 2*j) 1) (Or.inr ⟨k.le, min_le_right _ _⟩)
          (lt_min (by linarith) f1) (by linarith) (by linarith [min_le_left (x1 - 2*(j:ℝ)) 1])
    have wn : 1 ≤ ‖wm P j‖ := (mid_facts P j).2.2.2.1
    exact ⟨wm P j, sig P j, 2*j+1/4, 2*j+3/4, wn, (serves_start P j).1, by linarith, by linarith,
      Mon_mid P o small δ δ0 δ4 per j (serves_start P j)⟩

include small δ0 δ4 per in
theorem cover_joint (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (x0 x1 : ℝ) (le : x0 ≤ x1) (rest : Rest P o δ t x0 x1)
    (j : ℤ) (fl : 2*(j:ℝ)+1 ≤ x0) (fu : x0 < 2*j+2) : Covered P o δ x0 x1 := by
  have stop := stop P o small δ δ0 δ4 per t t0 t1 x0 x1 rest
  have short := short P o small δ δ0 δ4 per x0 x1
  have inv := W_inv P
  set y0 := x0 - (2*(j:ℝ)+1) with hy0
  have y00 : 0 ≤ y0 := by rw [hy0]; linarith
  have y01 : y0 < 1 := by rw [hy0]; linarith
  have x0y : x0 = 2*j+1+y0 := by rw [hy0]; ring
  have top : x1 ≤ 2*(j:ℝ)+2 := by
    by_contra c
    push_neg at c
    have e2 : 2*((j+1 : ℤ) : ℝ) = 2*j+2 := by push_cast; ring
    refine stop (j+1) 0 (min (x1 - (2*j+2)) (1/3)) (Or.inl ⟨le_rfl, min_le_right _ _⟩)
      (lt_min (by linarith) (by norm_num)) (by rw [e2]; linarith) ?_
    rw [e2]; linarith [min_le_left (x1 - (2*(j:ℝ)+2)) (1/3)]
  by_cases g : p P j + 2 ≤ p P (j+1)
  swap
  · have g' : p P (j+1) = p P j + 1 := by have := p_succ_lt P j; omega
    exact short j g' (by linarith) (by linarith)
  set yy := x1 - (2*(j:ℝ)+1) with hyy
  have yy0 : y0 ≤ yy := by rw [hy0, hyy]; linarith
  have yy1 : yy ≤ 1 := by rw [hyy]; linarith
  have x1y : x1 = 2*j+1+yy := by rw [hyy]; ring
  have zr : ∀ x ∈ Icc y0 yy, zzH P t (2*j+1+x) = zzH P t (2*j+1+y0) := by
    intro x hx
    rw [← x0y]
    exact (rest _ ⟨by rw [x0y]; linarith [hx.1], by rw [x1y]; linarith [hx.2]⟩).2
  have halt : ∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), W P j y0 ≤ Lv P j q + len P q / 2 →
      W P j yy ≤ max (W P j y0) (Lv P j q + len P q / 3) := fun q hq h =>
    joint_stop P o small δ δ0 δ4 per t t0 t1 j g hq y00 yy0 yy1 zr h
  set a1 := p P j + 1 with ha1
  set b1 := p P (j+1) - 1 with hb1
  have m1 : a1 ∈ Finset.Ioo (p P j) (p P (j+1)) := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  have m2 : b1 ∈ Finset.Ioo (p P j) (p P (j+1)) := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  have l1 := len_joint P j m1
  have l2 := len_joint P j m2
  have sa : Lv P j (a1+1) = len P a1 := by
    rw [Lv_succ P j (by omega), ha1, Lv_start, zero_add]
  have sb : Lv P j (p P (j+1)) = Lv P j b1 + len P b1 := by
    have := Lv_succ P j (show p P j < b1 by omega)
    rwa [show b1 + 1 = p P (j+1) by omega] at this
  have Lpos : ∀ q, 0 ≤ Lv P j q := fun q => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ma := Lv_mono P j (show a1+1 ≤ p P (j+1) by omega)
  by_cases first : W P j y0 < len P a1 / 2
  · set c := 2 * (len P a1 : ℝ) / 3 with hc
    obtain ⟨z0, z1, Wz⟩ := point P j g c (by rw [hc]; linarith) (by rw [hc]; linarith)
    set y := (c - W P j 0) / Vj P j with hy
    have ylt : yy < y := by
      refine inv j g yy y ?_
      rw [Wz]
      have := halt a1 m1 (by rw [ha1, Lv_start, zero_add, ← ha1]; linarith)
      rw [show Lv P j a1 = 0 by rw [ha1, Lv_start], zero_add] at this
      exact lt_of_le_of_lt this (max_lt (by rw [hc]; linarith) (by rw [hc]; linarith))
    refine ⟨w1 P o j, sig P j, 2*j+1/3, 2*j+1+y, nw1 P o _, (serves_start P j).1, by linarith, by linarith, ?_⟩
    have A := Mon_end P o small δ δ0 δ4 per j (serves_start P j)
    have B := Mon_first P o small δ δ0 δ4 per j z1 z0 fun _ => le_of_eq Wz
    exact Mon_union P o δ (by linarith) (by linarith) A B
  push_neg at first
  by_cases lst : Lv P j b1 + len P b1 / 2 ≤ W P j y0
  · set c := Lv P j b1 + len P b1 / 3 with hc
    obtain ⟨z0, z1, Wz⟩ := point P j g c (by have := Lpos b1; rw [hc]; linarith) (by rw [hc]; linarith)
    set y := (c - W P j 0) / Vj P j with hy
    have ylt : y < y0 := inv j g y y0 (by rw [Wz]; linarith)
    refine ⟨w0 P o (j+1), sig P j, 2*j+1+y, 2*j+2+2/3, nw0 P o _, (serves_start P j).1, by linarith, by linarith, ?_⟩
    have A := Mon_last P o small δ δ0 δ4 per j z0 z1 g (le_of_eq Wz.symm)
    have B := Mon_start P o small δ δ0 δ4 per (j+1) (serves_end P j)
    have e2 : 2*((j+1 : ℤ) : ℝ) = 2*j+2 := by push_cast; ring
    rw [e2] at B
    exact Mon_union P o δ (by linarith) (by linarith) A B
  push_neg at lst
  classical
  set T := (Finset.Ico a1 b1).filter fun q => Lv P j q + len P q / 2 ≤ W P j y0 with hT
  have ab : a1 < b1 := by
    rcases lt_trichotomy a1 b1 with h | h | h
    · exact h
    · have z : Lv P j b1 = 0 := by rw [← h, ha1, Lv_start]
      rw [← h] at lst z; rw [z, zero_add] at lst; linarith
    · omega
  have ne : T.Nonempty := ⟨a1, by
    rw [hT, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨le_rfl, ab⟩, ?_⟩
    rw [ha1, Lv_start, zero_add, ← ha1]; exact first⟩
  set q := T.max' ne with hq
  have qT := T.max'_mem ne
  rw [← hq, hT, Finset.mem_filter, Finset.mem_Ico] at qT
  obtain ⟨⟨qa, qb⟩, qw⟩ := qT
  have mq : q ∈ Finset.Ioo (p P j) (p P (j+1)) := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  have mq' : q+1 ∈ Finset.Ioo (p P j) (p P (j+1)) := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  have lq := len_joint P j mq
  have lq' := len_joint P j mq'
  have sq := Lv_succ P j (show p P j < q by omega)
  have next : W P j y0 < Lv P j (q+1) + len P (q+1) / 2 := by
    rcases eq_or_lt_of_le (show q+1 ≤ b1 by omega) with h | h
    · rw [h]; exact lst
    · by_contra c
      push_neg at c
      have : q+1 ∈ T := by
        rw [hT, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, h⟩, c⟩
      have := T.le_max' _ this
      omega
  have top' : Lv P j (q+1) + len P (q+1) ≤ Lv P j (p P (j+1)) := by
    rw [← Lv_succ P j (show p P j < q+1 by omega)]
    exact Lv_mono P j (by omega)
  set c := Lv P j q + len P q / 3 with hc
  set d := Lv P j (q+1) + 2 * len P (q+1) / 3 with hd
  have L0 := Lpos q
  have L1 := Lpos (q+1)
  obtain ⟨z0, z1, Wz⟩ := point P j g c (by rw [hc]; linarith) (by rw [hc]; linarith)
  obtain ⟨u0, u1, Wu⟩ := point P j g d (by rw [hd]; linarith) (by rw [hd]; linarith)
  set y := (c - W P j 0) / Vj P j with hy
  set v := (d - W P j 0) / Vj P j with hv'
  have ylt : y < y0 := inv j g y y0 (by rw [Wz]; linarith)
  have vlt : yy < v := by
    refine inv j g yy v ?_
    rw [Wu]
    have := halt (q+1) mq' next.le
    exact lt_of_le_of_lt this (max_lt (by rw [hd]; linarith) (by rw [hd]; linarith))
  have un : 1 ≤ ‖u (cout P q)‖ := (norm_u (cout_hor P q)).ge
  exact ⟨u (cout P q), sig P j, 2*j+1+y, 2*j+1+v, un, (serves_start P j).1, by linarith, by linarith,
    Mon_between P o small δ δ0 δ4 per j q (by omega) (by omega) z0 u1 (le_of_eq Wz.symm) (le_of_eq Wu)⟩

include small δ0 δ4 per in
theorem cover (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (x0 x1 : ℝ) (le : x0 ≤ x1) (rest : Rest P o δ t x0 x1) :
    Covered P o δ x0 x1 := by
  obtain ⟨j, hj⟩ := parity ⌊x0⌋
  have fl := Int.floor_le x0
  have fu := Int.lt_floor_add_one x0
  rcases hj with e | e
  · have e' : (⌊x0⌋ : ℝ) = 2*(j:ℝ) := by rw [e]; push_cast; ring
    rw [e'] at fl fu
    exact cover_piece P o small δ δ0 δ4 per t t0 t1 x0 x1 le rest j fl fu
  · have e' : (⌊x0⌋ : ℝ) = 2*(j:ℝ)+1 := by rw [e]; push_cast; ring
    rw [e'] at fl fu
    exact cover_joint P o small δ δ0 δ4 per t t0 t1 x0 x1 le rest j fl (by linarith)

end Cut
end Lattice
