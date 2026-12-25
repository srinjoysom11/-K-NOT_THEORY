/- **The lattice polygon on the parameter of the cut curve** (file 10, Lemma 1). The piece `j` of the parameter,
`[2j, 2j+1]`, runs along the polygon through the cell `p j`: in by the edge, up or down the vertical run (seen from
above the point rests at the centre of the square), out by the edge. The joint `[2j+1, 2j+2]` runs through the
reversals between two pieces, at the level of the front curve. -/
import Lattice.CutEnd

open Ropelength Real Set

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cc)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### Cutting off -/

def cl (y : ℝ) : ℝ := max 0 (min y 1)

theorem cl_mono : Monotone cl := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
theorem cl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
theorem cl_nonneg (y : ℝ) : 0 ≤ cl y := le_max_left _ _
theorem cl_le (y : ℝ) : cl y ≤ 1 := max_le zero_le_one (min_le_right _ _)
theorem cl_zero {y : ℝ} (h : y ≤ 0) : cl y = 0 := max_eq_left (le_trans (min_le_left _ _) h)
theorem cl_one {y : ℝ} (h : 1 ≤ y) : cl y = 1 := by unfold cl; rw [min_eq_right h]; exact max_eq_right zero_le_one
theorem cl_id {y : ℝ} (a : 0 ≤ y) (b : y ≤ 1) : cl y = y := by
  unfold cl; rw [min_eq_left b, max_eq_right a]

/-! ### One cell -/

/-- the parameter along the polygon: a half edge, the vertical run, a half edge -/
noncomputable def xi (q : ℤ) (r : ℝ) : ℝ := cl (3*r) / 2 + len P q * cl (3*r-1) + cl (3*r-2) / 2
/-- the point seen from above -/
noncomputable def ps (q : ℤ) (r : ℝ) : ℂ :=
  S P q + u (cin P q) * (((1 - cl (3*r)) / 2 : ℝ) : ℂ) + u (cout P q) * ((cl (3*r-2) / 2 : ℝ) : ℂ)
/-- the height -/
noncomputable def pz (q : ℤ) (r : ℝ) : ℝ := zin P q + sg P q * len P q * cl (3*r-1)

theorem cl3 (r : ℝ) : (r ≤ 1/3 ∧ cl (3*r-1) = 0 ∧ cl (3*r-2) = 0) ∨ (1/3 ≤ r ∧ r ≤ 2/3 ∧ cl (3*r) = 1 ∧ cl (3*r-2) = 0)
    ∨ (2/3 ≤ r ∧ cl (3*r) = 1 ∧ cl (3*r-1) = 1) := by
  rcases le_total r (1/3) with a | a
  · exact Or.inl ⟨a, cl_zero (by linarith), cl_zero (by linarith)⟩
  rcases le_total r (2/3) with b | b
  · exact Or.inr (Or.inl ⟨a, b, cl_one (by linarith), cl_zero (by linarith)⟩)
  · exact Or.inr (Or.inr ⟨b, cl_one (by linarith), cl_one (by linarith)⟩)

theorem xi_mono (q : ℤ) : Monotone (xi P q) := fun a b h => by
  have m : ∀ c : ℝ, cl (3*a-c) ≤ cl (3*b-c) := fun c => cl_mono (by linarith)
  have x := cl_mono (show 3*a ≤ 3*b by linarith)
  have l : (0:ℝ) ≤ len P q := Nat.cast_nonneg _
  unfold xi
  have := mul_le_mul_of_nonneg_left (m 1) l
  linarith [m 2]

theorem xi_cont (q : ℤ) : Continuous (xi P q) := by
  have h : ∀ c : ℝ, Continuous fun r : ℝ => cl (3*r - c) := fun c =>
    cl_cont.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have h0 : Continuous fun r : ℝ => cl (3*r) := cl_cont.comp (continuous_const.mul continuous_id)
  exact ((h0.div_const _).add (continuous_const.mul (h 1))).add ((h 2).div_const _)

theorem xi_zero (q : ℤ) {r : ℝ} (h : r ≤ 0) : xi P q r = 0 := by
  unfold xi
  rw [cl_zero (by linarith), cl_zero (by linarith), cl_zero (by linarith)]; ring

theorem xi_one (q : ℤ) {r : ℝ} (h : 1 ≤ r) : xi P q r = 1 + len P q := by
  unfold xi
  rw [cl_one (by linarith), cl_one (by linarith), cl_one (by linarith)]; ring

theorem S_sharp (q : ℤ) : Sharp.S P q = S P q := by
  unfold Sharp.S S site; apply Complex.ext <;> simp

theorem U_cout (q : ℤ) : Sharp.U P (q+1) = u (cout P q) := by
  have h := Sharp.S_succ P q
  rw [S_sharp, S_sharp, S_succ] at h
  exact (add_left_cancel h).symm

theorem U_cin (q : ℤ) : Sharp.U P q = -u (cin P q) := by
  have h := U_cout P (q-1)
  have c := cin_succ P (q-1)
  rw [sub_add_cancel] at h c
  rw [h, c, u_opp, neg_neg]

variable {e1 e2 v : E3} (C : Closed n) (hv : ∀ i : ZMod n, toE (vertex C.w i)
  = pt e1 e2 v ⟨(P.xy i).1, (P.xy i).2⟩ (P.z i))
include hv

/-- the polygon through one cell -/
theorem path_cell_cut (q : ℤ) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    C.path ((Sharp.E P q : ℝ) + 1/2 + xi P q r) = pt e1 e2 v (ps P q r) (pz P q r) := by
  have l0 : (0:ℝ) ≤ len P q := Nat.cast_nonneg _
  have zo : (zout P q : ℝ) = zin P q + len P q * sg P q := by exact_mod_cast zout_eq P q
  unfold xi ps pz
  rcases cl3 r with ⟨a, c1, c2⟩ | ⟨a, b, c0, c2⟩ | ⟨a, c0, c1⟩
  · have c0 : cl (3*r) = 3*r := cl_id (by linarith) (by linarith)
    rw [c0, c1, c2]
    have e : (Sharp.E P q : ℝ) + 1/2 + (3*r/2 + len P q * 0 + 0/2) = (Sharp.E P q : ℝ) + (1/2 + 3*r/2) := by ring
    rw [e, Sharp.path_in P C hv q (1/2 + 3*r/2) (by linarith) (by linarith), S_sharp, U_cin]
    congr 1
    · push_cast; ring
    · show (zin P q : ℝ) = _
      ring
  · have c1 : cl (3*r-1) = 3*r-1 := cl_id (by linarith) (by linarith)
    rw [c0, c1, c2]
    have e : (Sharp.E P q : ℝ) + 1/2 + (1/2 + len P q * (3*r-1) + 0/2)
        = (Sharp.E P q : ℝ) + (1 + len P q * (3*r-1)) := by ring
    have s0 : (0:ℝ) ≤ len P q * (3*r-1) := mul_nonneg l0 (by linarith)
    have s1 : (len P q : ℝ) * (3*r-1) ≤ len P q := mul_le_of_le_one_right l0 (by linarith)
    rw [e, Sharp.path_col P C hv q _ s0 s1, S_sharp]
    congr 1
    · push_cast; ring
    · show (zin P q : ℝ) + (sg P q : ℝ) * (len P q * (3*r-1)) = _
      ring
  · have c2 : cl (3*r-2) = 3*r-2 := cl_id (by linarith) (by linarith)
    rw [c0, c1, c2]
    have e : (Sharp.E P q : ℝ) + 1/2 + (1/2 + len P q * 1 + (3*r-2)/2)
        = (Sharp.E P q : ℝ) + (1 + (Sharp.len P q : ℝ) + (3*r-2)/2) := by
      rw [show ((Sharp.len P q : ℕ) : ℝ) = len P q from rfl]; ring
    rw [e, Sharp.path_out P C hv q _ (by linarith) (by linarith), S_sharp, U_cout]
    congr 1
    · push_cast; ring
    · show (zout P q : ℝ) = _
      rw [zo]; ring

omit hv

/-! ### A joint -/

/-- every joint has one vertical direction, shared with the runs of the pieces on its two sides -/
theorem joint_sign (j : ℤ) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    ∀ q, p P j ≤ q → q ≤ p P (j+1) → len P q ≠ 0 → sg P q = σ := by
  by_cases g : p P j + 2 ≤ p P (j+1)
  · exact run P j g
  have e : p P (j+1) = p P j + 1 := by have := p_succ_lt P j; omega
  by_cases l : len P (p P j) ≠ 0
  · refine ⟨sg P (p P j), sg_cases P _, fun q a b ne => ?_⟩
    rcases (show q = p P j ∨ q = p P j + 1 by omega) with h | h
    · rw [h]
    · rw [h] at ne ⊢
      exact sg_succ P _ (by omega) (by omega)
  · refine ⟨sg P (p P j + 1), sg_cases P _, fun q a b ne => ?_⟩
    rcases (show q = p P j ∨ q = p P j + 1 by omega) with h | h
    · rw [h] at ne; exact absurd ne l
    · rw [h]

noncomputable def sig (j : ℤ) : ℤ := Classical.choose (joint_sign P j)
theorem sig_cases (j : ℤ) : sig P j = 1 ∨ sig P j = -1 := (Classical.choose_spec (joint_sign P j)).1
theorem sig_run (j : ℤ) {q : ℤ} (a : p P j ≤ q) (b : q ≤ p P (j+1)) (ne : len P q ≠ 0) : sg P q = sig P j :=
  (Classical.choose_spec (joint_sign P j)).2 q a b ne
theorem sig_sq (j : ℤ) : (sig P j : ℝ) * sig P j = 1 := by
  rcases sig_cases P j with h | h <;> rw [h] <;> norm_num

theorem sg_len (j : ℤ) {q : ℤ} (a : p P j ≤ q) (b : q ≤ p P (j+1)) :
    (sg P q : ℝ) * len P q = sig P j * len P q := by
  by_cases z : len P q = 0
  · rw [z]; simp
  · rw [sig_run P j a b z]

/-- the lengths of the reversals of the joint before the cell `m` -/
noncomputable def Lv (j m : ℤ) : ℝ := ∑ q ∈ Finset.Ioo (p P j) m, (len P q : ℝ)

theorem Ioo_succ {a m : ℤ} (h : a < m) : Finset.Ioo a (m+1) = insert m (Finset.Ioo a m) := by
  ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega

theorem Lv_start (j : ℤ) : Lv P j (p P j + 1) = 0 := by
  unfold Lv
  rw [show Finset.Ioo (p P j) (p P j + 1) = ∅ by ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega,
    Finset.sum_empty]

theorem Lv_succ (j : ℤ) {m : ℤ} (h : p P j < m) : Lv P j (m+1) = Lv P j m + len P m := by
  unfold Lv
  rw [Ioo_succ h, Finset.sum_insert (by simp), add_comm]

theorem Lv_mono (j : ℤ) : Monotone (Lv P j) := fun a b h => by
  unfold Lv
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioo_subset_Ioo le_rfl h) fun _ _ _ => Nat.cast_nonneg _

/-- levels along the joint -/
theorem zin_joint (j : ℤ) {m : ℤ} (a : p P j < m) (b : m ≤ p P (j+1)) :
    (zin P m : ℝ) = zin P (p P j + 1) + sig P j * Lv P j m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = p P j + 1 + k := ⟨(m - p P j - 1).toNat, by omega⟩
  clear a
  induction k with
  | zero => simp [Lv_start]
  | succ k ih =>
    have e : p P j + 1 + ((k+1 : ℕ) : ℤ) = (p P j + 1 + k) + 1 := by push_cast; ring
    rw [e] at b ⊢
    have h := ih (by omega)
    have z : (zin P (p P j + 1 + k + 1) : ℝ) = zin P (p P j + 1 + k)
        + sg P (p P j + 1 + k) * len P (p P j + 1 + k) := by
      rw [zin_succ, mul_comm]; exact_mod_cast zout_eq P _
    rw [z, Lv_succ P j (by omega), h, sg_len P j (by omega) (by omega)]; ring

theorem E_joint (j : ℤ) {m : ℤ} (a : p P j < m) :
    (Sharp.E P m : ℝ) = Sharp.E P (p P j + 1) + ∑ q ∈ Finset.Ioo (p P j) m, (1 + (len P q : ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = p P j + 1 + k := ⟨(m - p P j - 1).toNat, by omega⟩
  clear a
  induction k with
  | zero =>
    rw [show Finset.Ioo (p P j) (p P j + 1 + ((0:ℕ):ℤ)) = ∅ by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; push_cast; omega]
    simp
  | succ k ih =>
    have e : p P j + 1 + ((k+1 : ℕ) : ℤ) = (p P j + 1 + k) + 1 := by push_cast; ring
    have s : (Sharp.E P (p P j + 1 + k + 1) : ℝ) = Sharp.E P (p P j + 1 + k) + 1 + len P (p P j + 1 + k) := by
      rw [Sharp.E_succ]; push_cast; rfl
    rw [e, s, ih, Ioo_succ (by omega), Finset.sum_insert (by simp)]; ring

/-- the level of the front curve along the joint -/
noncomputable def zb (j : ℤ) (x : ℝ) : ℝ := (1-x) * ((Mc P (p P j) : ℝ)/2) + x * ((Mc P (p P (j+1)) : ℝ)/2)
/-- the same, counted from the first edge, upwards along the joint -/
noncomputable def W (j : ℤ) (x : ℝ) : ℝ := sig P j * (zb P j x - zin P (p P j + 1))
/-- how far the reversal `q` of the joint has been passed -/
noncomputable def rr (j q : ℤ) (x : ℝ) : ℝ := cl ((W P j x - Lv P j q) / len P q)

noncomputable def js (j : ℤ) (x : ℝ) : ℂ := mid P (p P j)
  + ∑ q ∈ Finset.Ioo (p P j) (p P (j+1)), u (cout P q) * (((cl (3 * rr P j q x - 2) - cl (3 * rr P j q x)) / 2 : ℝ) : ℂ)
noncomputable def jz (j : ℤ) (x : ℝ) : ℝ := zin P (p P j + 1)
  + ∑ q ∈ Finset.Ioo (p P j) (p P (j+1)), sig P j * len P q * cl (3 * rr P j q x - 1)
noncomputable def jt (j : ℤ) (x : ℝ) : ℝ := Sharp.E P (p P j + 1) + 1/2
  + ∑ q ∈ Finset.Ioo (p P j) (p P (j+1)), xi P q (rr P j q x)

theorem len_joint (j : ℤ) {q : ℤ} (h : q ∈ Finset.Ioo (p P j) (p P (j+1))) : (2:ℝ) ≤ len P q := by
  rw [Finset.mem_Ioo] at h
  exact_mod_cast rev_len P (between P h.1 h.2)

theorem cout_rev (j : ℤ) {q : ℤ} (h : q ∈ Finset.Ioo (p P j) (p P (j+1))) : cin P q = cout P q := by
  rw [Finset.mem_Ioo] at h; exact between P h.1 h.2

/-- **Where the joint is**: at a face, or inside one of its reversals. -/
theorem joint_cases (j : ℤ) (x : ℝ) :
    (∃ m, p P j < m ∧ m ≤ p P (j+1) ∧ (∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), rr P j q x = if q < m then 1 else 0))
    ∨ (∃ m ∈ Finset.Ioo (p P j) (p P (j+1)), 0 < rr P j m x ∧ rr P j m x < 1 ∧
        ∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), q ≠ m → rr P j q x = if q < m then 1 else 0) := by
  have lt := p_succ_lt P j
  set a := p P j with ha
  set b := p P (j+1) with hb
  set w := W P j x with hw
  have lenpos : ∀ q ∈ Finset.Ioo a b, (0:ℝ) < len P q := fun q h => by
    have := len_joint P j h; linarith
  have zero : ∀ q ∈ Finset.Ioo a b, w ≤ Lv P j q → rr P j q x = 0 := fun q h l => by
    refine cl_zero (div_nonpos_of_nonpos_of_nonneg (by rw [← hw]; linarith) (lenpos q h).le)
  have one : ∀ q ∈ Finset.Ioo a b, Lv P j (q+1) ≤ w → rr P j q x = 1 := fun q h l => by
    have s := Lv_succ P j (Finset.mem_Ioo.1 h).1
    refine cl_one ((one_le_div (lenpos q h)).2 (by rw [← hw]; linarith))
  by_cases neg : w < 0
  · refine Or.inl ⟨a+1, by omega, by omega, fun q h => ?_⟩
    have q1 := (Finset.mem_Ioo.1 h).1
    rw [if_neg (by omega), zero q h]
    have := Lv_mono P j (show a+1 ≤ q by omega)
    rw [Lv_start] at this; linarith
  push_neg at neg
  classical
  set T := (Finset.Ioc a b).filter fun m => Lv P j m ≤ w with hT
  have ne : T.Nonempty := ⟨a+1, by
    rw [hT, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨by omega, by rw [ha, Lv_start]; exact neg⟩⟩
  set m := T.max' ne with hm
  have mT := T.max'_mem ne
  rw [← hm, hT, Finset.mem_filter, Finset.mem_Ioc] at mT
  obtain ⟨⟨am, mb⟩, mw⟩ := mT
  have below : ∀ q ∈ Finset.Ioo a b, q < m → rr P j q x = 1 := fun q h l =>
    one q h (le_trans (Lv_mono P j (show q+1 ≤ m by omega)) mw)
  have next : m < b → w < Lv P j (m+1) := fun l => by
    by_contra c
    have : m+1 ∈ T := by
      rw [hT, Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨by omega, by omega⟩, not_lt.1 c⟩
    have := T.le_max' _ this
    omega
  have above : ∀ q ∈ Finset.Ioo a b, m < q → rr P j q x = 0 := fun q h l => by
    have q2 := (Finset.mem_Ioo.1 h).2
    refine zero q h (le_of_lt (lt_of_lt_of_le (next (by omega)) (Lv_mono P j (show m+1 ≤ q by omega))))
  rcases eq_or_lt_of_le mb with e | l
  · refine Or.inl ⟨m, am, mb, fun q h => ?_⟩
    have q2 := (Finset.mem_Ioo.1 h).2
    rw [if_pos (by omega), below q h (by omega)]
  have mm : m ∈ Finset.Ioo a b := Finset.mem_Ioo.2 ⟨am, l⟩
  have others : ∀ q ∈ Finset.Ioo a b, q ≠ m → rr P j q x = if q < m then 1 else 0 := by
    intro q h ne
    rcases lt_or_gt_of_ne ne with c | c
    · rw [if_pos c, below q h c]
    · rw [if_neg (by omega), above q h c]
  have r0 := cl_nonneg ((w - Lv P j m) / len P m)
  have r1 : rr P j m x < 1 := by
    have s := Lv_succ P j am
    have n' := next l
    have lp := lenpos m mm
    have d : (w - Lv P j m) / len P m < 1 := (div_lt_one lp).2 (by linarith)
    have d0 : 0 ≤ (w - Lv P j m) / len P m := div_nonneg (by linarith) lp.le
    unfold rr; rw [← hw, cl_id d0 d.le]; exact d
  rcases eq_or_lt_of_le (show 0 ≤ rr P j m x from r0) with z | pos
  · refine Or.inl ⟨m, am, mb, fun q h => ?_⟩
    by_cases c : q = m
    · rw [c, if_neg (lt_irrefl _), ← z]
    · exact others q h c
  · exact Or.inr ⟨m, mm, pos, r1, others⟩

/-- the face case, evaluated -/
theorem joint_face (j : ℤ) (x : ℝ) {m : ℤ} (am : p P j < m) (mb : m ≤ p P (j+1))
    (h : ∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), rr P j q x = if q < m then 1 else 0) :
    js P j x = mid P (p P j) ∧ jz P j x = zin P m ∧ jt P j x = Sharp.E P m + 1/2 := by
  have sub : Finset.Ioo (p P j) m ⊆ Finset.Ioo (p P j) (p P (j+1)) := Finset.Ioo_subset_Ioo le_rfl mb
  have split : ∀ f : ℤ → ℝ, (∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), ¬q < m → f q = 0) →
      ∑ q ∈ Finset.Ioo (p P j) (p P (j+1)), f q = ∑ q ∈ Finset.Ioo (p P j) m, f q := by
    intro f z
    refine (Finset.sum_subset sub fun q hq nq => z q hq fun c => nq ?_).symm
    exact Finset.mem_Ioo.2 ⟨(Finset.mem_Ioo.1 hq).1, c⟩
  have up : ∀ q ∈ Finset.Ioo (p P j) m, rr P j q x = 1 := fun q hq => by
    rw [h q (sub hq), if_pos (Finset.mem_Ioo.1 hq).2]
  have down : ∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), ¬q < m → rr P j q x = 0 := fun q hq c => by
    rw [h q hq, if_neg c]
  have c3 : cl (3 * (1:ℝ) - 2) = 1 ∧ cl (3 * (1:ℝ)) = 1 ∧ cl (3 * (1:ℝ) - 1) = 1
      ∧ cl (3 * (0:ℝ) - 2) = 0 ∧ cl (3 * (0:ℝ)) = 0 ∧ cl (3 * (0:ℝ) - 1) = 0 :=
    ⟨cl_one (by norm_num), cl_one (by norm_num), cl_one (by norm_num),
      cl_zero (by norm_num), cl_zero (by norm_num), cl_zero (by norm_num)⟩
  obtain ⟨a, b, c, d, e, f⟩ := c3
  refine ⟨?_, ?_, ?_⟩
  · unfold js
    rw [Finset.sum_eq_zero fun q hq => ?_, add_zero]
    by_cases k : q < m
    · rw [h q hq, if_pos k, a, b]; simp
    · rw [down q hq k, d, e]; simp
  · unfold jz
    rw [split _ fun q hq k => by rw [down q hq k, f, mul_zero], zin_joint P j am mb]
    congr 1
    unfold Lv
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q hq => by rw [up q hq, c, mul_one]
  · unfold jt
    rw [split _ fun q hq k => by rw [down q hq k]; exact xi_zero P q le_rfl, E_joint P j am,
      Finset.sum_congr rfl fun q hq => by rw [up q hq, xi_one P q le_rfl]]
    ring

/-- the inside case, evaluated -/
theorem joint_inside (j : ℤ) (x : ℝ) {m : ℤ} (mm : m ∈ Finset.Ioo (p P j) (p P (j+1)))
    (h : ∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), q ≠ m → rr P j q x = if q < m then 1 else 0) :
    js P j x = ps P m (rr P j m x) ∧ jz P j x = pz P m (rr P j m x)
      ∧ jt P j x = Sharp.E P m + 1/2 + xi P m (rr P j m x) := by
  have am := (Finset.mem_Ioo.1 mm).1
  have mb := (Finset.mem_Ioo.1 mm).2
  set r := rr P j m x with hr
  have sub : insert m (Finset.Ioo (p P j) m) ⊆ Finset.Ioo (p P j) (p P (j+1)) := by
    intro q hq
    rcases Finset.mem_insert.1 hq with e | e
    · rw [e]; exact mm
    · exact Finset.Ioo_subset_Ioo le_rfl mb.le e
  have split : ∀ f : ℤ → ℝ, (∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), m < q → f q = 0) →
      ∑ q ∈ Finset.Ioo (p P j) (p P (j+1)), f q = f m + ∑ q ∈ Finset.Ioo (p P j) m, f q := by
    intro f z
    rw [← Finset.sum_insert (show m ∉ Finset.Ioo (p P j) m by simp)]
    refine (Finset.sum_subset sub fun q hq nq => z q hq ?_).symm
    rw [Finset.mem_insert, not_or, Finset.mem_Ioo, not_and] at nq
    have := nq.2 (Finset.mem_Ioo.1 hq).1
    have := nq.1
    omega
  have up : ∀ q ∈ Finset.Ioo (p P j) m, rr P j q x = 1 := fun q hq => by
    have l := (Finset.mem_Ioo.1 hq).2
    rw [h q (sub (Finset.mem_insert_of_mem hq)) (by omega), if_pos l]
  have down : ∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), m < q → rr P j q x = 0 := fun q hq c => by
    rw [h q hq (by omega), if_neg (by omega)]
  have c3 : cl (3 * (1:ℝ) - 2) = 1 ∧ cl (3 * (1:ℝ)) = 1 ∧ cl (3 * (1:ℝ) - 1) = 1
      ∧ cl (3 * (0:ℝ) - 2) = 0 ∧ cl (3 * (0:ℝ)) = 0 ∧ cl (3 * (0:ℝ) - 1) = 0 :=
    ⟨cl_one (by norm_num), cl_one (by norm_num), cl_one (by norm_num),
      cl_zero (by norm_num), cl_zero (by norm_num), cl_zero (by norm_num)⟩
  obtain ⟨a, b, c, d, e, f⟩ := c3
  refine ⟨?_, ?_, ?_⟩
  · have others : ∑ q ∈ Finset.Ioo (p P j) (p P (j+1)),
        u (cout P q) * (((cl (3 * rr P j q x - 2) - cl (3 * rr P j q x)) / 2 : ℝ) : ℂ)
        = u (cout P m) * (((cl (3 * r - 2) - cl (3 * r)) / 2 : ℝ) : ℂ) := by
      refine Finset.sum_eq_single m (fun q hq ne => ?_) fun k => absurd mm k
      by_cases k : q < m
      · rw [h q hq ne, if_pos k, a, b]; simp
      · rw [h q hq ne, if_neg k, d, e]; simp
    have md : mid P (p P j) = S P m + u (cout P m) / 2 := by
      rw [← mid_joint P (j := j) am.le mb]; rfl
    unfold js ps
    rw [others, md, cout_rev P j mm]
    push_cast; ring
  · unfold jz pz
    rw [split _ fun q hq k => by rw [down q hq k, f, mul_zero], zin_joint P j am mb.le, ← hr,
      sg_len P j am.le mb.le]
    have : ∑ q ∈ Finset.Ioo (p P j) m, (sig P j : ℝ) * len P q * cl (3 * rr P j q x - 1)
        = sig P j * Lv P j m := by
      unfold Lv; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q hq => by rw [up q hq, c, mul_one]
    rw [this]; ring
  · unfold jt
    rw [split _ fun q hq k => by rw [down q hq k]; exact xi_zero P q le_rfl, E_joint P j am, ← hr,
      Finset.sum_congr rfl fun q hq => by rw [up q hq, xi_one P q le_rfl]]
    ring

include hv in
/-- **The joint runs along the polygon.** -/
theorem path_joint (j : ℤ) (x : ℝ) : C.path (jt P j x) = pt e1 e2 v (js P j x) (jz P j x) := by
  rcases joint_cases P j x with ⟨m, am, mb, h⟩ | ⟨m, mm, r0, r1, h⟩
  · obtain ⟨a, b, c⟩ := joint_face P j x am mb h
    rw [a, b, c]
    have x0 := path_cell_cut P C hv m (r := 0) le_rfl zero_le_one
    rw [xi_zero P m le_rfl, add_zero] at x0
    have md : mid P (p P j) = S P m + u (cin P m) / 2 := by
      have e := mid_in P (m-1)
      rw [sub_add_cancel] at e
      rw [← e]; exact (mid_joint P (j := j) (by omega) (by omega)).symm
    have z1 : ps P m 0 = mid P (p P j) := by
      unfold ps
      rw [cl_zero (y := 3*0) (by norm_num), cl_zero (y := 3*0-2) (by norm_num), md]
      push_cast; ring
    have z2 : pz P m 0 = zin P m := by
      unfold pz
      rw [cl_zero (y := 3*0-1) (by norm_num), mul_zero, add_zero]
    rw [x0, z1, z2]
  · obtain ⟨a, b, c⟩ := joint_inside P j x mm h
    rw [a, b, c]
    exact path_cell_cut P C hv m r0.le r1.le

/-! ### The whole polygon -/

noncomputable def tE : ℤ → ℝ → ℝ := fun j x => Sharp.E P (p P j) + 1/2 + xi P (p P j) x
noncomputable def tau0 : ℝ → ℝ := zig (tE P) (jt P)
noncomputable def sh0 : ℝ → ℂ := zig (fun j => ps P (p P j)) (js P)
noncomputable def hh0 : ℝ → ℝ := zig (fun j => pz P (p P j)) (jz P)

/-- at the two ends of a joint -/
theorem joint_ends (j : ℤ) :
    (∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), rr P j q 0 = if q < p P j + 1 then 1 else 0)
    ∧ (∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), rr P j q 1 = if q < p P (j+1) then 1 else 0) := by
  have lt := p_succ_lt P j
  have zo : (zin P (p P j + 1) : ℝ) = zin P (p P j) + sig P j * len P (p P j) := by
    rw [zin_succ, ← sg_len P j le_rfl lt.le, mul_comm]; exact_mod_cast zout_eq P _
  have l0 : (0:ℝ) ≤ len P (p P j) := Nat.cast_nonneg _
  have l1 : (0:ℝ) ≤ len P (p P (j+1)) := Nat.cast_nonneg _
  have M0 : (Mc P (p P j) : ℝ)/2 = zin P (p P j) + sig P j * len P (p P j) / 2 := by
    have : (Mc P (p P j) : ℝ) = zin P (p P j) + zout P (p P j) := by exact_mod_cast Mc_eq P _
    rw [this, ← zin_succ, zo]; ring
  have M1 : (Mc P (p P (j+1)) : ℝ)/2 = zin P (p P (j+1)) + sig P j * len P (p P (j+1)) / 2 := by
    have : (Mc P (p P (j+1)) : ℝ) = zin P (p P (j+1)) + zout P (p P (j+1)) := by exact_mod_cast Mc_eq P _
    have z : (zout P (p P (j+1)) : ℝ) = zin P (p P (j+1)) + sig P j * len P (p P (j+1)) := by
      rw [← sg_len P j lt.le le_rfl, mul_comm]; exact_mod_cast zout_eq P _
    rw [this, z]; ring
  have zb1 := zin_joint P j lt le_rfl
  have s2 := sig_sq P j
  constructor
  · intro q hq
    have q1 := (Finset.mem_Ioo.1 hq).1
    have lp := len_joint P j hq
    rw [if_neg (by omega)]
    refine cl_zero (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
    have w : W P j 0 = -(len P (p P j) : ℝ)/2 := by
      unfold W zb
      rw [M0, zo]; linear_combination (-(len P (p P j) : ℝ)/2) * s2
    have := Lv_mono P j (show p P j + 1 ≤ q by omega)
    rw [Lv_start] at this
    rw [w]; linarith
  · intro q hq
    have q2 := (Finset.mem_Ioo.1 hq).2
    have lp := len_joint P j hq
    rw [if_pos q2]
    refine cl_one ((one_le_div (by linarith)).2 ?_)
    have w : W P j 1 = Lv P j (p P (j+1)) + (len P (p P (j+1)) : ℝ)/2 := by
      unfold W zb
      rw [M1, zb1]; linear_combination (Lv P j (p P (j+1)) + (len P (p P (j+1)) : ℝ)/2) * s2
    have s := Lv_succ P j (Finset.mem_Ioo.1 hq).1
    have := Lv_mono P j (show q+1 ≤ p P (j+1) by omega)
    rw [w]; linarith

theorem jt_zero (j : ℤ) : jt P j 0 = tE P j 1 := by
  have lt := p_succ_lt P j
  rw [(joint_face P j 0 (m := p P j + 1) (by omega) (by omega) (joint_ends P j).1).2.2]
  unfold tE
  rw [xi_one P _ le_rfl, Sharp.E_succ]
  push_cast
  show _ = (Sharp.E P (p P j) : ℝ) + 1/2 + (1 + (len P (p P j) : ℝ))
  have : ((Sharp.len P (p P j) : ℕ) : ℝ) = len P (p P j) := rfl
  rw [this]; ring

theorem jt_one (j : ℤ) : jt P j 1 = tE P (j+1) 0 := by
  have lt := p_succ_lt P j
  rw [(joint_face P j 1 (m := p P (j+1)) lt le_rfl (joint_ends P j).2).2.2]
  unfold tE
  rw [xi_zero P _ le_rfl, add_zero]

include hv in
theorem path_tau (x : ℝ) : C.path (tau0 P x) = pt e1 e2 v (sh0 P x) (hh0 P x) := by
  unfold tau0 sh0 hh0 zig zcell
  split
  · have f := Int.floor_le x
    have g := Int.lt_floor_add_one x
    have e : ⌊x⌋ = 2*(⌊x⌋/2) := by omega
    have c : ((⌊x⌋:ℤ):ℝ) = 2*((⌊x⌋/2 : ℤ):ℝ) := by exact_mod_cast e
    exact path_cell_cut P C hv _ (by linarith) (by linarith)
  · exact path_joint P C hv _ _

/-! ### Continuity, monotonicity, period -/

theorem W_cont (j : ℤ) : Continuous (W P j) := by
  unfold W zb
  exact continuous_const.mul ((((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)).sub continuous_const)

theorem rr_cont (j q : ℤ) : Continuous (rr P j q) := cl_cont.comp (((W_cont P j).sub continuous_const).div_const _)

theorem jt_cont (j : ℤ) : Continuous (jt P j) :=
  continuous_const.add (continuous_finset_sum _ fun q _ => (xi_cont P q).comp (rr_cont P j q))

theorem tE_cont (j : ℤ) : Continuous (tE P j) := continuous_const.add (xi_cont P _)

theorem cont_zig {X : Type*} [TopologicalSpace X] (E O : ℤ → ℝ → X) (h1 : ∀ k, E k 1 = O k 0) (h2 : ∀ k, O k 1 = E (k+1) 0)
    (cE : ∀ k, Continuous (E k)) (cO : ∀ k, Continuous (O k)) : Continuous (zig E O) := by
  refine continuous_of_cells fun m => ?_
  have eq : EqOn (zig E O) (fun x => zcell E O m x) (Icc (m:ℝ) (m+1)) := fun x hx => zig_eq h1 h2 m hx
  refine (Continuous.continuousOn ?_).congr eq
  unfold zcell
  split
  · exact (cE _).comp (continuous_id.sub continuous_const)
  · exact (cO _).comp (continuous_id.sub continuous_const)

theorem tau0_cont : Continuous (tau0 P) :=
  cont_zig _ _ (jt_zero P · |>.symm) (jt_one P) (tE_cont P) (jt_cont P)

/-- through a joint the level of the front curve moves in the direction `sig` -/
theorem sig_Mc (j : ℤ) : 0 ≤ (sig P j : ℝ) * ((Mc P (p P (j+1)) : ℝ)/2 - (Mc P (p P j) : ℝ)/2) := by
  have lt := p_succ_lt P j
  have l0 : (0:ℝ) ≤ len P (p P j) := Nat.cast_nonneg _
  have l1 : (0:ℝ) ≤ len P (p P (j+1)) := Nat.cast_nonneg _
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
  have Lp : 0 ≤ Lv P j (p P (j+1)) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have e : (sig P j : ℝ) * ((Mc P (p P (j+1)) : ℝ)/2 - (Mc P (p P j) : ℝ)/2)
      = Lv P j (p P (j+1)) + len P (p P j)/2 + len P (p P (j+1))/2 := by
    rw [M0, M1, zin_joint P j lt le_rfl, zo]
    linear_combination (Lv P j (p P (j+1)) + (len P (p P j) : ℝ)/2 + (len P (p P (j+1)) : ℝ)/2) * sig_sq P j
  rw [e]; positivity

theorem rr_mono (j : ℤ) {q : ℤ} (h : q ∈ Finset.Ioo (p P j) (p P (j+1))) : Monotone (rr P j q) := by
  have s := sig_Mc P j
  intro a b ab
  refine cl_mono (div_le_div_of_nonneg_right ?_ (by have := len_joint P j h; linarith))
  have e : W P j b - W P j a = sig P j * ((Mc P (p P (j+1)) : ℝ)/2 - (Mc P (p P j) : ℝ)/2) * (b - a) := by
    unfold W zb; ring
  have := mul_nonneg s (sub_nonneg.2 ab)
  linarith

theorem jt_mono (j : ℤ) : Monotone (jt P j) := fun a b ab =>
  add_le_add le_rfl (Finset.sum_le_sum fun q h => xi_mono P q (rr_mono P j h ab))

theorem tau0_mono : Monotone (tau0 P) := by
  intro x y xy
  refine monotone_of_cells (f := tau0 P) (A := x) (B := y) (fun m a b _ _ ha ab hb => ?_) x y le_rfl xy le_rfl
  have ma : a ∈ Icc (m:ℝ) (m+1) := ⟨ha, ab.trans hb⟩
  have mb : b ∈ Icc (m:ℝ) (m+1) := ⟨ha.trans ab, hb⟩
  have eq : ∀ z ∈ Icc (m:ℝ) (m+1), tau0 P z = zcell (tE P) (jt P) m z := fun z hz =>
    zig_eq (jt_zero P · |>.symm) (jt_one P) m hz
  rw [eq a ma, eq b mb]
  unfold zcell
  split
  · exact add_le_add le_rfl (xi_mono P _ (by linarith))
  · exact jt_mono P _ (by linarith)

/-! ### The period -/

theorem sum_Ioo_shift {M : Type*} [AddCommMonoid M] (f : ℤ → M) (a b k : ℤ) :
    ∑ q ∈ Finset.Ioo (a+k) (b+k), f q = ∑ q ∈ Finset.Ioo a b, f (q+k) := by
  rw [← Finset.map_add_right_Ioo, Finset.sum_map]; rfl

theorem p_shift (j : ℤ) : p P (j + N P + 1) = p P (j+1) + K P := by rw [shift_add, p_per]

theorem sharpE_shift (q : ℤ) : (Sharp.E P (q + K P) : ℝ) = Sharp.E P q + n := by
  rw [Sharp.E_per]; push_cast; rfl

theorem tau0_per (x : ℝ) : tau0 P (x + (2 * N P : ℕ)) = tau0 P x + n := by
  have e : ((2 * N P : ℕ) : ℝ) = 2 * ((N P : ℤ) : ℝ) := by push_cast; ring
  unfold tau0
  rw [e]
  refine Ropelength.zig_shift (fun y => y) (fun y => y + (n:ℝ)) (N P : ℤ) (fun j x => ?_) (fun j x => ?_) x
  · unfold tE
    have xi_per : xi P (p P j + K P) = xi P (p P j) := by
      funext r; unfold xi; rw [len_per]
    rw [p_per, sharpE_shift, xi_per]; ring
  · have Mper : ∀ j, Mc P (p P (j + N P)) = Mc P (p P j) := fun j => by rw [p_per, Mc_per]
    have Msucc : Mc P (p P (j + N P + 1)) = Mc P (p P (j+1)) := by rw [p_shift, Mc_per]
    have s : sig P (j + N P) * 1 = sig P j ∨ True := Or.inr trivial
    have zq : zin P (p P (j + N P) + 1) = zin P (p P j + 1) := by
      rw [p_per, show p P j + K P + 1 = (p P j + 1) + K P by ring, zin_per]
    have L : ∀ q, Lv P (j + N P) (q + K P) = Lv P j q := fun q => by
      unfold Lv
      rw [p_per, sum_Ioo_shift]
      exact Finset.sum_congr rfl fun r _ => by rw [len_per]
    have rrp : ∀ q ∈ Finset.Ioo (p P j) (p P (j+1)), rr P (j + N P) (q + K P) x = rr P j q x := by
      intro q hq
      have g : p P (j+1) ≠ p P j + 1 := by have := Finset.mem_Ioo.1 hq; omega
      have sg' : sig P (j + N P) = sig P j := by
        have a : p P j + 1 ≤ p P (j+1) := p_succ_lt P j
        have ne : len P (p P j + 1) ≠ 0 := by
          have := rev_len P (between P (j := j) (q := p P j + 1) (by omega) (by have := p_succ_lt P j; omega))
          omega
        have h1 := sig_run P j (q := p P j + 1) (by omega) a ne
        have h2 := sig_run P (j + N P) (q := p P j + 1 + K P) (by rw [p_per]; omega)
          (by rw [p_shift]; omega) (by rwa [len_per])
        rw [sg_per] at h2
        rw [← h1, ← h2]
      unfold rr W zb
      rw [sg', Mper, Msucc, zq, L, len_per]
    unfold jt
    have E1 : (Sharp.E P (p P (j + N P) + 1) : ℝ) = Sharp.E P (p P j + 1) + n := by
      rw [p_per, show p P j + K P + 1 = (p P j + 1) + K P by ring, sharpE_shift]
    have sumq : ∑ q ∈ Finset.Ioo (p P (j + N P)) (p P (j + N P + 1)), xi P q (rr P (j + N P) q x)
        = ∑ q ∈ Finset.Ioo (p P j) (p P (j+1)), xi P q (rr P j q x) := by
      rw [p_per, p_shift, sum_Ioo_shift]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [rrp q hq]
      unfold xi; rw [len_per]
    rw [E1, sumq]; ring

end Cut
end Lattice
