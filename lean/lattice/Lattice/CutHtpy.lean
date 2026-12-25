/- **`Shape`, the end**: the homotopy is simple, has cones at its rests, and is piecewise regular at the end. -/
import Lattice.CutShape

open Ropelength Real Set
open scoped RealInnerProductSpace ContDiff

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cc pt_inj cont_pt)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n)

variable (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100) (δ : ℝ) (δ0 : 0 < δ) (δ4 : δ ≤ 1/100)
  (per : Function.Periodic o (N P))

/-! ### Where a point of the homotopy is -/

/-- strictly inside the cube of the cell `q` -/
def InCell (t x : ℝ) (q : ℤ) : Prop :=
  Inside P q (shH P o δ t x) ∧ (P.lo (cell P q) : ℝ) ≤ zzH P t x ∧ zzH P t x ≤ P.hi (cell P q)

/-- on the face of the joint `j` -/
def OnFace (t x : ℝ) (j : ℤ) : Prop :=
  (∃ c : ℝ, |c| ≤ 1/100 ∧ shH P o δ t x = mid P (p P j) + (c:ℂ) * tau (cout P (p P j)))
    ∧ zzH P t x ∈ uIcc ((Mc P (p P j) : ℝ)/2) ((Mc P (p P (j+1)) : ℝ)/2)

theorem convex_between {a b lo hi t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (a0 : lo ≤ a) (a1 : a ≤ hi) (b0 : lo ≤ b)
    (b1 : b ≤ hi) : lo ≤ (1-t) * a + t * b ∧ (1-t) * a + t * b ≤ hi := by
  have x := mul_le_mul_of_nonneg_left a0 (sub_nonneg.2 t1)
  have y := mul_le_mul_of_nonneg_left b0 t0
  have z := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 t1)
  have w := mul_le_mul_of_nonneg_left b1 t0
  constructor <;> linarith

theorem lo_le (q : ℤ) : (P.lo (cell P q) : ℝ) ≤ zin P q ∧ (P.lo (cell P q) : ℝ) ≤ zout P q
    ∧ (zin P q : ℝ) ≤ P.hi (cell P q) ∧ (zout P q : ℝ) ≤ P.hi (cell P q) := by
  have a := zin_mem P q
  have b := zout_mem P q
  exact ⟨by exact_mod_cast a.1, by exact_mod_cast b.1, by exact_mod_cast a.2, by exact_mod_cast b.2⟩

/-- the level of a point of the run of a cell -/
theorem pz_mem (q : ℤ) (r : ℝ) : (P.lo (cell P q) : ℝ) ≤ pz P q r ∧ pz P q r ≤ P.hi (cell P q) := by
  obtain ⟨a, b, c, d⟩ := lo_le P q
  have e : pz P q r = (1 - cl (3*r-1)) * (zin P q : ℝ) + cl (3*r-1) * zout P q := by
    unfold pz
    have : (zout P q : ℝ) = zin P q + sg P q * len P q := by
      rw [mul_comm]; exact_mod_cast zout_eq P q
    rw [this]; ring
  rw [e]
  exact convex_between (cl_nonneg _) (cl_le _) a c b d

include small δ0 δ4 per in
theorem piece_in (t : ℝ) (t0 : 0 < t) (t1 : t ≤ 1) (j : ℤ) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    InCell P o δ t (2*j+r) (p P j) := by
  have mem : 2*(j:ℝ)+r ∈ Icc (2*(j:ℝ)) (2*j+1) := ⟨by linarith, by linarith⟩
  obtain ⟨a, b⟩ := sh0_piece P j mem
  obtain ⟨c, d⟩ := c1_piece P o small δ δ0 δ4 per j mem
  rw [add_sub_cancel_left] at a b c
  refine ⟨fun e he => ?_, ?_⟩
  · have g1 := g_inside P o small δ δ0 δ4 j r0 r1 e he
    have p1 : dt (ps P (p P j) r - S P (p P j)) (u e) ≤ 1/2 := by
      have x0 := cl_nonneg (3*r)
      have x1 := cl_le (3*r)
      have y0 := cl_nonneg (3*r-2)
      have y1 := cl_le (3*r-2)
      have one : cl (3*r) = 1 ∨ cl (3*r-2) = 0 := by
        rcases le_total r (1/3) with k | k
        · exact Or.inr (cl_zero (by linarith))
        · exact Or.inl (cl_one (by linarith))
      have v : ∀ s : Step, s.val < 4 → dt (u s) (u e) ≤ 1 := fun s hs => by
        refine (le_abs_self _).trans ((dot_le _ _).trans ?_)
        rw [norm_u hs, norm_u he, one_mul]
      have va := v _ (cin_hor P (p P j))
      have vb := v _ (cout_hor P (p P j))
      rw [dot_sub_left, dot_ps]
      rcases one with k | k <;> rw [k]
      · have := mul_le_mul_of_nonneg_left vb (show 0 ≤ cl (3*r-2) / 2 by linarith)
        rw [sub_self, zero_div, zero_mul]; linarith
      · have := mul_le_mul_of_nonneg_left va (show 0 ≤ (1 - cl (3*r)) / 2 by linarith)
        rw [zero_div, zero_mul]; linarith
    have e' : shH P o δ t (2*j+r) - S P (p P j)
        = (ps P (p P j) r - S P (p P j)) * ((1-t : ℝ) : ℂ) + (g P o δ j r - S P (p P j)) * ((t : ℝ) : ℂ) := by
      unfold shH; rw [a, c]; push_cast; ring
    have i : dt (g P o δ j r - S P (p P j)) (u e) < 1/2 := g1
    rw [e', dot_add_left, dot_real_mul, dot_real_mul]
    have x := mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 t1)
    have y := mul_lt_mul_of_pos_left i t0
    linarith
  · have e : zzH P t (2*j+r) = (1-t) * pz P (p P j) r + t * ((Mc P (p P j) : ℝ)/2) := by
      unfold zzH; rw [b, d]
    rw [e]
    obtain ⟨u1, u2⟩ := pz_mem P (p P j) r
    obtain ⟨la, lb, lc, ld⟩ := lo_le P (p P j)
    have M : (Mc P (p P j) : ℝ) = zin P (p P j) + zout P (p P j) := by exact_mod_cast Mc_eq P _
    exact convex_between t0.le t1 u1 u2 (by rw [M]; linarith) (by rw [M]; linarith)

/-- the tangent of the face is the same for all edges of a joint -/
theorem tau_joint (j : ℤ) {q : ℤ} (a : p P j ≤ q) (b : q < p P (j+1)) : tau (cout P q) = tau (cout P (p P j)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = p P j + k := ⟨(q - p P j).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have e : p P j + ((k+1 : ℕ) : ℤ) = (p P j + k) + 1 := by push_cast; ring
    rw [e] at b ⊢
    have r : IsR P (p P j + k + 1) := between P (j := j) (by omega) b
    rw [show cout P (p P j + k + 1) = cin P (p P j + k + 1) from r.symm, cin_succ, tau_opp]
    exact ih (by omega) (by omega)

/-- `c(3r-2) - c(3r)` inside a run -/
theorem run_coeff {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    -(1/2) ≤ (cl (3*r-2) - cl (3*r)) / 2 ∧ (cl (3*r-2) - cl (3*r)) / 2 < 0 := by
  have a : 0 < cl (3*r) := lt_of_lt_of_le (lt_min (by linarith) one_pos) (le_max_right _ _)
  have b : cl (3*r-2) < cl (3*r) := by
    rcases le_total r (2/3) with k | k
    · rw [cl_zero (y := 3*r-2) (by linarith)]; exact a
    · rw [cl_one (y := 3*r) (by linarith)]
      exact max_lt one_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have c := cl_nonneg (3*r-2)
  have d := cl_le (3*r)
  constructor <;> linarith

include small δ0 δ4 per in
/-- a point of a joint is on its face, or strictly inside one of its reversals -/
theorem joint_where (t : ℝ) (t0 : 0 < t) (t1 : t ≤ 1) (j : ℤ) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    OnFace P o δ t (2*j+1+y) j ∨
      ∃ m ∈ Finset.Ioo (p P j) (p P (j+1)), InCell P o δ t (2*j+1+y) m := by
  have mem : 2*(j:ℝ)+1+y ∈ Icc (2*(j:ℝ)+1) (2*j+2) := ⟨by linarith, by linarith⟩
  obtain ⟨a, b⟩ := sh0_joint P j mem
  obtain ⟨c, d⟩ := c1_joint P o small δ δ0 δ4 per j mem
  have ey : 2*(j:ℝ)+1+y - (2*j+1) = y := by ring
  rw [ey] at a b d
  have z : zzH P t (2*j+1+y) = (1-t) * jz P j y + t * zb P j y := by unfold zzH; rw [b, d]
  have s : shH P o δ t (2*j+1+y) = ((1-t : ℝ):ℂ) * js P j y + (t:ℂ) * Fp P o j := by unfold shH; rw [a, c]
  -- the levels along the joint
  have zbm : (sig P j : ℝ) * ((Mc P (p P j) : ℝ)/2) ≤ sig P j * zb P j y
      ∧ (sig P j : ℝ) * zb P j y ≤ sig P j * ((Mc P (p P (j+1)) : ℝ)/2) := by
    have e : (sig P j : ℝ) * zb P j y = sig P j * ((Mc P (p P j) : ℝ)/2) + Vj P j * y := by unfold zb Vj; ring
    have f : (sig P j : ℝ) * ((Mc P (p P (j+1)) : ℝ)/2) = sig P j * ((Mc P (p P j) : ℝ)/2) + Vj P j := by
      unfold Vj; ring
    have V := Vj_nonneg P j
    have := mul_le_of_le_one_right V y1
    have := mul_nonneg V y0
    rw [e, f]; constructor <;> linarith
  have hull : ∀ z : ℝ, (sig P j : ℝ) * ((Mc P (p P j) : ℝ)/2) ≤ sig P j * z →
      (sig P j : ℝ) * z ≤ sig P j * ((Mc P (p P (j+1)) : ℝ)/2) →
      z ∈ uIcc ((Mc P (p P j) : ℝ)/2) ((Mc P (p P (j+1)) : ℝ)/2) := by
    intro z h1 h2
    rw [mem_uIcc]
    rcases (serves_start P j).1 with k | k <;> rw [k] at h1 h2
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have face : ∀ c' : ℝ, |c'| ≤ 1/100 → shH P o δ t (2*j+1+y) = mid P (p P j) + (c':ℂ) * tau (cout P (p P j)) →
      (sig P j : ℝ) * ((Mc P (p P j) : ℝ)/2) ≤ sig P j * jz P j y →
      (sig P j : ℝ) * jz P j y ≤ sig P j * ((Mc P (p P (j+1)) : ℝ)/2) → OnFace P o δ t (2*j+1+y) j := by
    intro c' hc e1 h1 h2
    refine ⟨⟨c', hc, e1⟩, ?_⟩
    rw [z]
    have s2 := sig_sq P j
    refine hull _ ?_ ?_
    · have := (convex_between t0.le t1 h1 h2 zbm.1 zbm.2).1
      linear_combination this
    · have := (convex_between t0.le t1 h1 h2 zbm.1 zbm.2).2
      linear_combination this
  have tob : |t * o j| ≤ 1/100 := by
    rw [abs_mul, abs_of_pos t0]
    exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans (small j)
  -- the bounds of `jz`
  have lt := p_succ_lt P j
  have W0 : W P j 0 ≤ 0 := by
    rw [(W_ends P j).1]
    have : (0:ℝ) ≤ len P (p P j) := Nat.cast_nonneg _
    linarith
  have W1 : Lv P j (p P (j+1)) ≤ W P j 1 := by
    rw [(W_ends P j).2]
    have : (0:ℝ) ≤ len P (p P (j+1)) := Nat.cast_nonneg _
    linarith
  have ends : ∀ m, p P j < m → m ≤ p P (j+1) →
      (sig P j : ℝ) * ((Mc P (p P j) : ℝ)/2) ≤ sig P j * (zin P m : ℝ)
      ∧ (sig P j : ℝ) * (zin P m : ℝ) ≤ sig P j * ((Mc P (p P (j+1)) : ℝ)/2) := by
    intro m am mb
    have e : (sig P j : ℝ) * (zin P m : ℝ) = sig P j * zin P (p P j + 1) + Lv P j m := by
      rw [zin_joint P j am mb]; linear_combination (Lv P j m) * sig_sq P j
    have l0 : 0 ≤ Lv P j m := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have l1 := Lv_mono P j mb
    have a0 : W P j 0 = sig P j * ((Mc P (p P j) : ℝ)/2) - sig P j * zin P (p P j + 1) := by
      unfold W zb; ring
    have a1 : W P j 1 = sig P j * ((Mc P (p P (j+1)) : ℝ)/2) - sig P j * zin P (p P j + 1) := by
      unfold W zb; ring
    have W1' : Lv P j (p P (j+1)) ≤ W P j 1 := W1
    rw [e]; constructor <;> linarith
  rcases joint_cases P j y with ⟨m, am, mb, h⟩ | ⟨m, mm, r0, r1, h⟩
  · obtain ⟨e1, e2, -⟩ := joint_face P j y am mb h
    refine Or.inl (face (t * o j) tob ?_ (by rw [e2]; exact (ends m am mb).1) (by rw [e2]; exact (ends m am mb).2))
    rw [s, e1]; unfold Fp; push_cast; ring
  obtain ⟨e1, e2, -⟩ := joint_inside P j y mm h
  have am := (Finset.mem_Ioo.1 mm).1
  have mb := (Finset.mem_Ioo.1 mm).2
  set r := rr P j m y with hr
  have lm := len_joint P j mm
  have sm := Lv_succ P j am
  -- the level coordinate is `Lv m + len m · r`
  have Wm : W P j y = Lv P j m + len P m * r := by
    have rdef : r = cl ((W P j y - Lv P j m) / len P m) := hr
    have d0 : 0 < (W P j y - Lv P j m) / len P m := by
      by_contra k
      rw [rdef, cl_zero (not_lt.1 k)] at r0; exact lt_irrefl _ r0
    have d1 : (W P j y - Lv P j m) / len P m < 1 := by
      by_contra k
      rw [rdef, cl_one (not_lt.1 k)] at r1; exact lt_irrefl _ r1
    rw [rdef, cl_id d0.le d1.le]; field_simp; ring
  have zbm' : zb P j y = zin P m + sg P m * len P m * r := by
    have a1 : (sig P j : ℝ) * (zb P j y - zin P (p P j + 1)) = Lv P j m + len P m * r := Wm
    rw [sg_len P j am.le mb.le, zin_joint P j am mb.le]
    linear_combination (sig P j : ℝ) * a1 - (zb P j y - zin P (p P j + 1)) * sig_sq P j
  have mz : (P.lo (cell P m) : ℝ) ≤ zb P j y ∧ zb P j y ≤ P.hi (cell P m) := by
    obtain ⟨la, lb, lc, ld⟩ := lo_le P m
    have : zb P j y = (1-r) * (zin P m : ℝ) + r * zout P m := by
      have zz : (zout P m : ℝ) = zin P m + sg P m * len P m := by
        rw [mul_comm]; exact_mod_cast zout_eq P m
      rw [zbm', zz]; ring
    rw [this]
    exact convex_between r0.le r1.le la lc lb ld
  rcases eq_or_lt_of_le t1 with k | k
  · -- at the end the joint is a segment in its face
    have j1 : (sig P j : ℝ) * ((Mc P (p P j) : ℝ)/2) ≤ sig P j * zb P j y := zbm.1
    refine Or.inl ⟨⟨o j, small j, ?_⟩, ?_⟩
    · rw [s, k]; unfold Fp; push_cast; ring
    · rw [z, k]
      have e : (1-1) * jz P j y + 1 * zb P j y = zb P j y := by ring
      rw [e]
      exact hull _ zbm.1 zbm.2
  refine Or.inr ⟨m, mm, ?_, ?_⟩
  swap
  · rw [z, e2]
    exact convex_between t0.le t1 (pz_mem P m r).1 (pz_mem P m r).2 mz.1 mz.2
  intro e he
  obtain ⟨f0, f1⟩ := run_coeff r0 r1
  set f := (cl (3*r-2) - cl (3*r)) / 2 with hf
  have cm : cin P m = cout P m := cout_rev P j mm
  have mh := cout_hor P m
  have pv : ps P m r = S P m + u (cout P m) * (((1/2 : ℝ) + f : ℝ) : ℂ) := by
    unfold ps; rw [cm, hf]; push_cast; ring
  have mdv : mid P (p P j) = S P m + u (cout P m) * ((1/2 : ℝ) : ℂ) := by
    rw [← mid_joint P (j := j) am.le mb]; unfold mid; push_cast; ring
  have e' : shH P o δ t (2*j+1+y) - S P m
      = u (cout P m) * (((1/2 : ℝ) + (1-t) * f : ℝ) : ℂ) + ((t * o j : ℝ) : ℂ) * tau (cout P m) := by
    rw [s, e1, pv]
    have : Fp P o j = S P m + u (cout P m) * ((1/2 : ℝ) : ℂ) + (o j : ℂ) * tau (cout P m) := by
      unfold Fp; rw [mdv, tau_joint P j am.le mb]
    rw [this]; push_cast; ring
  rw [e', dot_add_left, dot_real_mul, dot_real_mul']
  set h' := 1/2 + (1-t) * f with hh
  have h0 : 0 ≤ h' := by
    have := mul_le_mul_of_nonneg_left f0 (sub_nonneg.2 t1)
    rw [hh]; linarith
  have h1 : h' < 1/2 := by
    have := mul_neg_of_pos_of_neg (sub_pos.2 k) f1
    rw [hh]; linarith
  have tb : t * o j * dt (tau (cout P m)) (u e) ≤ 1/100 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (dot_tau_le _ he)) tob
  by_cases q : e = cout P m
  · rw [q, dot_u_self mh, dot_tau_self mh]; linarith
  · have : dt (u (cout P m)) (u e) ≤ 0 := by
      rcases dot_u_ne mh he q with v | v <;> rw [v] <;> norm_num
    have := mul_nonpos_of_nonneg_of_nonpos h0 this
    linarith

/-! ### Simple -/

include small δ0 δ4 per in
theorem piece_inj (t : ℝ) (t0 : 0 < t) (t1 : t ≤ 1) (j : ℤ) {a b : ℝ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1)
    (es : shH P o δ t (2*j+a) = shH P o δ t (2*j+b)) : False := by
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  have mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*(j:ℝ)+x ∈ Icc (2*(j:ℝ)) (2*j+1) := fun x u v => ⟨by linarith, by linarith⟩
  have val : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ m, dt (shH P o δ t (2*j+x)) m
      = (1-t) * dt (ps P (p P j) x) m + t * dt (g P o δ j x) m := by
    intro x u v m
    rw [dt_shH, (sh0_piece P j (mem x u v)).1, (c1_piece P o small δ δ0 δ4 per j (mem x u v)).1,
      add_sub_cancel_left]
  have key : ∀ m : ℂ, dt (ps P (p P j) a) m ≤ dt (ps P (p P j) b) m →
      dt (g P o δ j a) m < dt (g P o δ j b) m → False := by
    intro m p1 p2
    have E := congrArg (fun z => dt z m) es
    simp only at E
    rw [val a a0 (ab.le.trans b1), val b (a0.trans ab.le) b1] at E
    have x := mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 t1)
    have y := mul_lt_mul_of_pos_left p2 t0
    linarith
  obtain ⟨se, -⟩ := axis_facts _ _ (cin_hor P (p P j)) (cout_hor P (p P j)) (piece_dirs P j)
  have eh := cin_hor P (p P j)
  have sh := cout_hor P (p P j)
  by_cases lo : b ≤ 2/3
  · obtain ⟨-, fe, -, fw⟩ := start_facts P o j
    have := mf_ge (s := 1) (Or.inl rfl) fe
    rw [norm_neg, norm_u eh, one_mul, dot_neg_left] at this
    exact key _ (ps_mono P _ _ 0 (2/3) ab.le a0 lo (Or.inl (by linarith)) (Or.inr le_rfl))
      (start_g P o small δ δ0 δ4 j (s := 1) (Or.inl rfl) ⟨a0, by linarith⟩ ⟨by linarith, lo⟩ ab)
  by_cases hi : 1/3 ≤ a
  · obtain ⟨-, fe, -, fw⟩ := end_facts P o j
    have := mf_ge (s := 1) (Or.inl rfl) fe
    rw [norm_u sh, one_mul] at this
    exact key _ (ps_mono P _ _ (1/3) 1 ab.le hi b1 (Or.inr le_rfl) (Or.inl (by linarith)))
      (end_g P o small δ δ0 δ4 j (s := 1) (Or.inl rfl) ⟨hi, by linarith⟩ ⟨by linarith, b1⟩ ab)
  push_neg at lo hi
  -- far apart: compare along the exit direction
  set d := cout P (p P j) with hd
  refine key (u d) ?_ ?_
  · rw [dot_ps, dot_ps, ← hd]
    have x := cl_mono (show 3*a ≤ 3*b by linarith)
    have y := cl_mono (show 3*a-2 ≤ 3*b-2 by linarith)
    have t2 : (1 - cl (3*a)) / 2 * dt (u (cin P (p P j))) (u d)
        ≤ (1 - cl (3*b)) / 2 * dt (u (cin P (p P j))) (u d) := by
      refine mul_le_mul_of_nonpos_right (by linarith) ?_
      rw [dot_comm']
      rcases se with k | k <;> rw [k] <;> norm_num
    rw [dot_u_self sh]; linarith
  · obtain ⟨-, -, -, -, F0⟩ := Fp_entry P o j
    have F1 : Fp P o j = S P (p P j) + u d / 2 + (o j : ℂ) * tau d := rfl
    set e := cin P (p P j) with he
    set A0 := dt (u e / 2 + (o (j-1) : ℂ) * tau e) (u d) with hA0
    have val' : ∀ x : ℝ, dt (g P o δ j x) (u d) = dt (S P (p P j)) (u d) + ((1 - Bb δ x) * A0 + Bb δ x * (1/2))
        + Ab δ x * dt (vt P o (j-1)) (u d) - Ab δ (1-x) * dt (vt P o j) (u d) := by
      intro x
      have : g P o δ j x = S P (p P j) + ((u e / 2 + (o (j-1) : ℂ) * tau e) * ((1 - Bb δ x : ℝ) : ℂ)
          + (u d / 2 + (o j : ℂ) * tau d) * ((Bb δ x : ℝ) : ℂ))
          + vt P o (j-1) * (Ab δ x : ℂ) - vt P o j * (Ab δ (1-x) : ℂ) := by
        unfold g G; rw [F0, F1]; push_cast; ring
      have half : dt (u d / 2 + (o j : ℂ) * tau d) (u d) = 1/2 := by
        have e2 : u d / 2 = u d * ((1/2 : ℝ) : ℂ) := by push_cast; ring
        rw [dot_add_left, e2, dot_real_mul, dot_real_mul', dot_u_self sh, dot_tau_self sh]; ring
      rw [this, dot_sub_left, dot_add_left, dot_add_left, dot_add_left, dot_real_mul, dot_real_mul,
        dot_real_mul, dot_real_mul, half]
    have A0le : A0 ≤ 1/100 := by
      have e2 : u e / 2 = u e * ((1/2 : ℝ) : ℂ) := by push_cast; ring
      rw [hA0, dot_add_left, e2, dot_real_mul, dot_real_mul']
      have x : dt (u e) (u d) ≤ 0 := by
        rw [dot_comm']
        rcases se with k | k <;> rw [k] <;> norm_num
      have y : o (j-1) * dt (tau e) (u d) ≤ 1/100 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (dot_tau_le _ sh)) (small _)
      linarith
    have I := Ib_pos δ0 d4
    have I1 := (Ib_bounds δ0 d4).2
    have rise : 1/3 ≤ Bb δ (2/3) - Bb δ (1/3) := by
      have s1 := intervalIntegral.integral_interval_sub_left (beta_int δ 0 (2/3)) (beta_int δ 0 (1/3))
      have m : ∫ u in (1/3:ℝ)..(2/3), beta δ u = 1/3 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun u hu => ?_]
        · norm_num
        · rw [uIcc_of_le (by norm_num)] at hu
          exact beta_mid δ0 (by linarith [hu.1]) (by linarith [hu.2])
      unfold Bb
      rw [← sub_div, s1, m, le_div_iff₀ I]; linarith
    have mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → Bb δ x ≤ Bb δ y := fun x y x0 xy y1 => by
      rcases eq_or_lt_of_le xy with k | k
      · rw [k]
      · exact (Bb_strict δ0 d4 x0 k y1).le
    have Ba := mono a (1/3) a0 hi.le (by norm_num)
    have Bc := mono (2/3) b (by norm_num) lo.le b1
    have unit : ∀ v : ℂ, ‖v‖ = 1 → |dt v (u d)| ≤ 1 := fun v h => by
      refine (dot_le _ _).trans ?_
      rw [h, norm_u sh, one_mul]
    have z1 : Ab δ (1-a) = 0 := Ab_far δ0 (by linarith)
    have z2 : Ab δ b = 0 := Ab_far δ0 (by linarith)
    have q1 : Ab δ a * dt (vt P o (j-1)) (u d) ≤ 1/100 := by
      have x := mul_le_mul_of_nonneg_left (abs_le.1 (unit _ (norm_vt P o (j-1)))).2 (Ab_nonneg δ0 a0)
      have := Ab_le δ0 a0
      linarith
    have q2 : Ab δ (1-b) * dt (vt P o j) (u d) ≤ 1/100 := by
      have x := mul_le_mul_of_nonneg_left (abs_le.1 (unit _ (norm_vt P o j))).2 (Ab_nonneg δ0 (sub_nonneg.2 b1))
      have := Ab_le δ0 (sub_nonneg.2 b1)
      linarith
    rw [val' a, val' b, z1, z2, zero_mul, zero_mul, sub_zero, add_zero]
    have big : 49/100 * (1/3) ≤ (Bb δ b - Bb δ a) * (1/2 - A0) := by
      rw [mul_comm]
      exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    nlinarith

/-- along a climbing joint the height is strictly monotone for `t > 0` -/
theorem joint_inj (t : ℝ) (t0 : 0 < t) (t1 : t ≤ 1) (j : ℤ) (V : 0 < Vj P j) {a b : ℝ} (a0 : 0 ≤ a) (ab : a < b)
    (b1 : b ≤ 1) (ez : zzH P t (2*j+1+a) = zzH P t (2*j+1+b)) : False := by
  have mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*(j:ℝ)+1+x ∈ Icc (2*(j:ℝ)+1) (2*j+2) := fun x u v =>
    ⟨by linarith, by linarith⟩
  have val : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → zzH P t (2*j+1+x) = (1-t) * jz P j x + t * zb P j x := by
    intro x u v
    unfold zzH
    have c := c1_joint P (fun _ => 0) (by simp) (1/100) (by norm_num) le_rfl (fun _ => rfl) j (mem x u v)
    rw [(sh0_joint P j (mem x u v)).2, c.2, add_sub_cancel_left]
  have jm : (sig P j : ℝ) * jz P j a ≤ sig P j * jz P j b := by
    unfold jz
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun q hq => ?_)
    have rm := rr_mono P j hq ab.le
    have m := cl_mono (show 3 * rr P j q a - 1 ≤ 3 * rr P j q b - 1 by linarith)
    have e : ∀ r : ℝ, (sig P j : ℝ) * (sig P j * len P q * r) = len P q * r := fun r => by
      linear_combination ((len P q : ℝ) * r) * sig_sq P j
    rw [e, e]
    exact mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)
  have zbl : (sig P j : ℝ) * zb P j a < sig P j * zb P j b := by
    have e : (sig P j : ℝ) * zb P j b - sig P j * zb P j a = Vj P j * (b - a) := by unfold zb Vj; ring
    have := mul_pos V (sub_pos.2 ab)
    linarith
  rw [val a a0 (ab.le.trans b1), val b (a0.trans ab.le) b1] at ez
  have E : (1-t) * ((sig P j : ℝ) * jz P j a) + t * (sig P j * zb P j a)
      = (1-t) * (sig P j * jz P j b) + t * (sig P j * zb P j b) := by
    linear_combination (sig P j : ℝ) * ez
  have x := mul_le_mul_of_nonneg_left jm (sub_nonneg.2 t1)
  have y := mul_lt_mul_of_pos_left zbl t0
  linarith

/-! ### Two joints on one face -/

theorem p_shift_mul (w i : ℤ) : p P (i + w * N P) = p P i + w * K P := by
  have q : Function.Periodic (fun i => p P i - i / (N P:ℤ) * K P) (N P : ℤ) := fun x => by
    have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
    simp only [p_per]
    rw [show x + (N P:ℤ) = x + 1 * (N P:ℤ) by ring, Int.add_mul_ediv_right _ _ N0]; ring
  have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
  have := q.int_mul w i
  simp only [Int.cast_id] at this
  rw [Int.add_mul_ediv_right _ _ N0, add_mul] at this
  omega

/-- a piece is not at the same place as any other cell -/
theorem piece_cell_ne {j q : ℤ} (h : ¬IsR P q ∧ ∀ i, p P i = q → ¬(N P : ℤ) ∣ i - j) : cell P (p P j) ≠ cell P q := by
  intro e
  obtain ⟨i, hi⟩ := p_surj P h.1
  refine h.2 i hi ?_
  rw [← hi] at e
  have := p_cell P e
  exact this

/-- the two faces of a piece are different -/
theorem two_faces (j : ℤ) : mid P (p P (j-1)) ≠ mid P (p P j) := by
  intro e
  rw [mid_entry] at e
  unfold mid at e
  have h : u (cin P (p P j)) = u (cout P (p P j)) := by
    have := add_left_cancel e
    linear_combination 2 * this
  have a := dot_u_self (cin_hor P (p P j))
  have b := dot_u (cin_hor P (p P j)) (cout_hor P (p P j))
  rw [← h, a] at b
  split at b
  next k => exact piece_dirs P j k.symm
  next k =>
    split at b <;> norm_num at b

/-- a piece of one joint and a piece of another joint on the same face are different cells -/
theorem pieces_apart {j k a b : ℤ} (m : mid P (p P j) = mid P (p P k)) (ne : ¬(N P : ℤ) ∣ k - j)
    (ha : a = j ∨ a = j+1) (hb : b = k ∨ b = k+1) : cell P (p P a) ≠ cell P (p P b) := by
  intro e
  have d := p_cell P e
  obtain ⟨w, hw⟩ := d
  have mper : ∀ i, mid P (p P (i + w * N P)) = mid P (p P i) := fun i => by
    rw [p_shift_mul]
    have q : Function.Periodic (mid P) (K P) := mid_per P
    have := q.int_mul w (p P i)
    simpa using this
  have eb : b = a + w * N P := by rw [mul_comm]; omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at eb
  · exact ne ⟨w, by rw [mul_comm]; omega⟩
  · have : k = (j - 1) + w * N P := by omega
    rw [this, mper] at m
    exact two_faces P j m.symm
  · have : k = (j + 1) + w * N P := by omega
    rw [this, mper] at m
    have := two_faces P (j+1)
    rw [add_sub_cancel_right] at this
    exact this m
  · exact ne ⟨w, by rw [mul_comm]; omega⟩

/-- on one face, the levels of one joint are all below those of the other -/
theorem hull_below {j k : ℤ} (m : mid P (p P j) = mid P (p P k)) (ne : ¬(N P : ℤ) ∣ k - j)
    (lt : zout P (p P j) < zout P (p P k)) {a b : ℤ} (ha : a = j ∨ a = j+1) (hb : b = k ∨ b = k+1) :
    Mc P (p P a) < Mc P (p P b) := by
  -- an edge of the joint `i` in the column of its piece `a`
  have edge : ∀ i a : ℤ, (a = i ∨ a = i+1) → ∃ q, p P i ≤ q ∧ q < p P (i+1) ∧
      P.lo (cell P (p P a)) ≤ zout P q ∧ zout P q ≤ P.hi (cell P (p P a)) := by
    intro i a h
    have l := p_succ_lt P i
    rcases h with h | h <;> rw [h]
    · exact ⟨p P i, le_rfl, l, (zout_mem P _).1, (zout_mem P _).2⟩
    · refine ⟨p P (i+1) - 1, by omega, by omega, ?_⟩
      have z := zin_succ P (p P (i+1) - 1)
      rw [sub_add_cancel] at z
      rw [← z]; exact zin_mem P _
  obtain ⟨qa, a1, a2, a3, a4⟩ := edge j a ha
  obtain ⟨qb, b1, b2, b3, b4⟩ := edge k b hb
  have order : zout P qa < zout P qb :=
    joint_order P m ne (q := p P j) (q' := p P k) le_rfl (p_succ_lt P j) le_rfl (p_succ_lt P k) a1 a2 b1 b2 lt
  -- a cell of the other joint over the same square as a piece
  have overc : ∀ i a i' q : ℤ, (a = i ∨ a = i+1) → mid P (p P i) = mid P (p P i') → p P i' ≤ q → q < p P (i'+1) →
      ∃ r, (r = q ∨ r = q+1) ∧ site P r = site P (p P a) := by
    intro i a i' q h mm q1 q2
    have fa : ∃ s : Step, s.val < 4 ∧ mid P (p P i) = S P (p P a) + u s / 2 := by
      rcases h with h | h <;> rw [h]
      · exact ⟨_, cout_hor P _, rfl⟩
      · have e := mid_entry P (i+1)
        rw [add_sub_cancel_right] at e
        exact ⟨_, cin_hor P _, e⟩
    obtain ⟨s, sh, fs⟩ := fa
    have mq : mid P q = S P (p P a) + u s / 2 := by
      rw [mid_joint P q1 q2, ← mm, fs]
    have mq' : mid P q = S P q + u (cout P q) / 2 := rfl
    rw [mq'] at mq
    unfold S at mq
    rcases faces (cout_hor P q) sh mq with ⟨c, -⟩ | ⟨c, -⟩
    · exact ⟨q, Or.inl rfl, c.symm⟩
    · refine ⟨q+1, Or.inr rfl, ?_⟩
      rw [site_succ]; exact c.symm
  have zcol : ∀ r q : ℤ, (r = q ∨ r = q+1) → P.lo (cell P r) ≤ zout P q ∧ zout P q ≤ P.hi (cell P r) := by
    intro r q h
    rcases h with h | h <;> rw [h]
    · exact zout_mem P q
    · rw [← zin_succ]; exact zin_mem P _
  -- such a cell is a cell of the other joint, so it is not the piece
  have other : ∀ i a i' q r : ℤ, (a = i ∨ a = i+1) → mid P (p P i) = mid P (p P i') → ¬(N P : ℤ) ∣ i' - i →
      p P i' ≤ q → q < p P (i'+1) → (r = q ∨ r = q+1) → cell P (p P a) ≠ cell P r := by
    intro i a i' q r h mm nd q1 q2 hr e
    have rr : p P i' ≤ r ∧ r ≤ p P (i'+1) := by omega
    by_cases pc : r = p P i' ∨ r = p P (i'+1)
    · rcases pc with c | c <;> rw [c] at e
      · exact pieces_apart P mm nd h (Or.inl rfl) e
      · exact pieces_apart P mm nd h (Or.inr rfl) e
    · have rv : IsR P r := between P (j := i') (by omega) (by omega)
      apply p_piece P a
      have : IsR P (p P a) := by
        unfold IsR cin cout at rv ⊢; rwa [e]
      exact this
  have ne' : ¬(N P : ℤ) ∣ j - k := fun h => ne (by rw [← neg_sub]; exact h.neg_right)
  obtain ⟨r, hr, sr⟩ := overc j a k qb ha m b1 b2
  obtain ⟨r', hr', sr'⟩ := overc k b j qa hb m.symm a1 a2
  -- the column of `a` is below the edge `qb`, the column of `b` above the edge `qa`
  have A : P.hi (cell P (p P a)) < zout P qb := by
    have c := zcol r qb hr
    have d := other j a k qb r ha m ne b1 b2 hr
    rcases P.disjoint_columns _ _ d sr.symm with x | x
    · omega
    · omega
  have B : zout P qa < P.lo (cell P (p P b)) := by
    have c := zcol r' qa hr'
    have d := other k b j qa r' hb m.symm ne' a1 a2 hr'
    rcases P.disjoint_columns _ _ d sr'.symm with x | x
    · omega
    · omega
  have Ma : Mc P (p P a) = P.lo (cell P (p P a)) + P.hi (cell P (p P a)) := by
    rw [Mc_eq]; unfold Polygon.lo Polygon.hi; exact (min_add_max _ _).symm
  have Mb : Mc P (p P b) = P.lo (cell P (p P b)) + P.hi (cell P (p P b)) := by
    rw [Mc_eq]; unfold Polygon.lo Polygon.hi; exact (min_add_max _ _).symm
  rw [Ma, Mb]; omega

theorem hulls_apart {j k : ℤ} (m : mid P (p P j) = mid P (p P k)) (ne : ¬(N P : ℤ) ∣ k - j) {z : ℝ}
    (a : z ∈ uIcc ((Mc P (p P j) : ℝ)/2) ((Mc P (p P (j+1)) : ℝ)/2))
    (b : z ∈ uIcc ((Mc P (p P k) : ℝ)/2) ((Mc P (p P (k+1)) : ℝ)/2)) : False := by
  have main : ∀ j k : ℤ, mid P (p P j) = mid P (p P k) → ¬(N P : ℤ) ∣ k - j → zout P (p P j) < zout P (p P k) →
      z ∈ uIcc ((Mc P (p P j) : ℝ)/2) ((Mc P (p P (j+1)) : ℝ)/2) →
      z ∈ uIcc ((Mc P (p P k) : ℝ)/2) ((Mc P (p P (k+1)) : ℝ)/2) → False := by
    intro j k m ne lt a b
    have h : ∀ x y : ℤ, (x = j ∨ x = j+1) → (y = k ∨ y = k+1) → (Mc P (p P x) : ℝ) < Mc P (p P y) :=
      fun x y hx hy => by exact_mod_cast hull_below P m ne lt hx hy
    have h1 := h j k (Or.inl rfl) (Or.inl rfl)
    have h2 := h j (k+1) (Or.inl rfl) (Or.inr rfl)
    have h3 := h (j+1) k (Or.inr rfl) (Or.inl rfl)
    have h4 := h (j+1) (k+1) (Or.inr rfl) (Or.inr rfl)
    rw [mem_uIcc] at a b
    rcases a with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases b with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith
  rcases lt_trichotomy (zout P (p P j)) (zout P (p P k)) with c | c | c
  · exact main j k m ne c a b
  · have e := edge_unique P m c
    exact pieces_apart P m ne (Or.inl rfl) (Or.inl rfl) e
  · exact main k j m.symm (fun h => ne (by rw [← neg_sub]; exact h.neg_right)) c b a

end Cut
end Lattice
