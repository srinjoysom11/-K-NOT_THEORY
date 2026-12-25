/- **All corners sharp: `6 alpha <= n + corners`.** The isotopy, the bound seen along one axis, and the sum over the
three axes. -/
import Lattice.SharpReg
import Lattice.WordSums
import Ropelength.Examples

open Ropelength Real Set
open scoped RealInnerProductSpace

namespace Lattice
namespace Sharp

variable {n : ℕ} [NeZero n] (P : Polygon n) {e1 e2 v : E3} (C : Closed n)

/-! ### The family is regular -/

variable (hv : ∀ i : ZMod n, toE (vertex C.w i) = pt e1 e2 v ⟨(P.xy i).1, (P.xy i).2⟩ (P.z i))

include hv in
theorem simple_zero (x y : ℝ) (e : Gc P e1 e2 v 0 x = Gc P e1 e2 v 0 y) :
    ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * (2 * NN P : ℕ)), Gc P e1 e2 v 0 w = Gc P e1 e2 v 0 x := by
  rw [Gc0_path P C hv x, Gc0_path P C hv y] at e
  obtain ⟨k, hk⟩ := C.path_simple _ _ e
  refine ⟨-k, fun w hw => ?_⟩
  set y' := y + (-k : ℤ) * (2 * NN P : ℕ) with hy'
  have per : rtime P y' = rtime P x := by
    have p : ∀ z : ℝ, rtime P (z + (2 * NN P : ℕ)) - (z + (2 * NN P : ℕ)) * (n / (2 * NN P : ℕ) : ℝ)
        = rtime P z - z * (n / (2 * NN P : ℕ) : ℝ) := fun z => by
      have N0 : ((2 * NN P : ℕ) : ℝ) ≠ 0 := by
        have := NN_pos P
        positivity
      rw [rtime_per, add_mul, mul_div_cancel₀ _ N0]; ring
    have q := (show Function.Periodic (fun z => rtime P z - z * (n / (2 * NN P : ℕ) : ℝ)) ((2 * NN P : ℕ) : ℝ)
      from p).int_mul (-k) y
    simp only at q
    rw [← hy'] at q
    have N0 : ((2 * NN P : ℕ) : ℝ) ≠ 0 := by
      have := NN_pos P
      positivity
    have s : (y' - y) * ((n:ℝ) / (2 * NN P : ℕ)) = -(k:ℝ) * n := by
      rw [hy', add_sub_cancel_left, mul_assoc, mul_div_cancel₀ _ N0]; push_cast; ring
    linear_combination q + hk + s
  have eq : rtime P w = rtime P x := by
    have m := rtime_mono P
    rcases le_total x y' with h | h
    · rw [uIcc_of_le h] at hw
      exact le_antisymm ((m hw.2).trans per.le) (m hw.1)
    · rw [uIcc_of_ge h] at hw
      exact le_antisymm (m hw.2) (per.symm.le.trans (m hw.1))
  rw [Gc0_path P C hv w, Gc0_path P C hv x, eq]

/-! ### Near a rest -/

/-- in a unit cell where the curve always moves, no two points agree -/
theorem piece_moves (F : Frame e1 e2 v) (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) (j : ℤ) (h : ¬Arc P j) (c : ¬Conn P j)
    (a b : ℝ) (ha : a ∈ Icc (2*j:ℝ) (2*j+1)) (hb : b ∈ Icc (2*j:ℝ) (2*j+1))
    (e : Gc P e1 e2 v d a = Gc P e1 e2 v d b) : a = b := by
  have s := (pt_inj F e).1
  rw [cd_cell P d j ha, cd_cell P d j hb] at s
  have z := (sj_zero P j).2 h
  obtain ⟨r, -, rp, -, st⟩ := straight_mono P d d0 d1 j h
  unfold g at s
  rw [if_pos z, if_pos z, st] at s
  have r0 : (r:ℂ) ≠ 0 := by exact_mod_cast (rp c).ne'
  have dn : dir ((Hj P j : ℝ) / 2) ≠ 0 := by unfold dir; exact Complex.exp_ne_zero _
  have := mul_right_cancel₀ (mul_ne_zero r0 dn) (add_left_cancel s)
  have : a - 2*j = b - 2*j := by exact_mod_cast this
  linarith

theorem joint_moves (F : Frame e1 e2 v) (d : ℝ) (j : ℤ) (h : Mj P j ≠ Mj P (j+1))
    (a b : ℝ) (ha : a ∈ Icc (2*j+1:ℝ) (2*j+2)) (hb : b ∈ Icc (2*j+1:ℝ) (2*j+2))
    (e : Gc P e1 e2 v d a = Gc P e1 e2 v d b) : a = b := by
  have s := (pt_inj F e).2
  rw [ht_joint P j ha, ht_joint P j hb] at s
  have : (a - b) * ((Mj P (j+1) : ℝ) / 2 - (Mj P j : ℝ) / 2) = 0 := by linear_combination s
  have ne : (Mj P (j+1) : ℝ) / 2 - (Mj P j : ℝ) / 2 ≠ 0 := by
    intro k
    have : (Mj P j : ℝ) = Mj P (j+1) := by linarith
    exact h (by exact_mod_cast this)
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ne)

/-- a rest cannot reach across the middle of a cell that moves -/
theorem stop (G : ℝ → E3) (m x0 x1 : ℝ) (mv : ∀ a b, a ∈ Icc m (m+1) → b ∈ Icc m (m+1) → G a = G b → a = b)
    (rest : ∀ w ∈ Icc x0 x1, G w = G x0) (h01 : x0 ≤ x1) (h0 : x0 < m + 1/2) : x1 < m + 1/2 := by
  by_contra h
  push_neg at h
  set a := max x0 m with ha
  set b := min x1 (m+1) with hb
  have a1 : a < m + 1/2 := max_lt h0 (by linarith)
  have b1 : m + 1/2 ≤ b := le_min h (by linarith)
  have am : a ∈ Icc x0 x1 := ⟨le_max_left _ _, max_le h01 (by linarith)⟩
  have bm : b ∈ Icc x0 x1 := ⟨le_min h01 (by linarith [le_max_left x0 m]), min_le_left _ _⟩
  have := mv a b ⟨le_max_right _ _, by linarith⟩ ⟨by linarith, min_le_right _ _⟩
    ((rest a am).trans (rest b bm).symm)
  linarith

/-- increments add up over the unit cells -/
theorem cone_chain (G : ℝ → E3) (H0 H1 s A : ℤ) (K : ℕ)
    (cell : ∀ i : ℕ, i < K → ∀ x y : ℝ, ((A + i : ℤ) : ℝ) ≤ x → x ≤ y → y ≤ (A + i : ℤ) + 1 →
      Cone e1 e2 v H0 H1 s (G y - G x))
    (x y : ℝ) (x0 : (A:ℝ) ≤ x) (xy : x ≤ y) (y1 : y ≤ A + K) : Cone e1 e2 v H0 H1 s (G y - G x) := by
  induction K generalizing y with
  | zero =>
    have : y = x := by simp at y1; linarith
    rw [this, sub_self]; exact cone_zero
  | succ K ih =>
    have ih' := ih fun i hi => cell i (by omega)
    by_cases h : y ≤ A + K
    · exact ih' y xy h
    push_neg at h
    push_cast at y1
    by_cases hx : x ≤ A + K
    · have a := ih' ((A:ℝ) + K) hx le_rfl
      have b := cell K (by omega) ((A:ℝ) + K) y (by push_cast; exact le_rfl) h.le (by push_cast; linarith)
      have := cone_add b a
      rwa [sub_add_sub_cancel] at this
    · push_neg at hx
      exact cell K (by omega) x y (by push_cast; exact hx.le) xy (by push_cast; linarith)

/-- the region around a cell in which all increments lie in one cone -/
theorem region (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) (H0 H1 s A : ℤ) (K : ℕ)
    (piece : ∀ j : ℤ, A ≤ 2*j → 2*j < A + K →
      (dir ((Hj P j : ℝ)/2) = dir ((H0:ℝ)/2) ∨ dir ((Hj P j : ℝ)/2) = dir ((H1:ℝ)/2)) ∧
      (Arc P j → (dir ((Hj P j : ℝ)/2) = dir ((H0:ℝ)/2) ∧ dir (((Hj P j + sj P j : ℤ) : ℝ)/2) = dir ((H1:ℝ)/2)) ∨
        (dir ((Hj P j : ℝ)/2) = dir ((H1:ℝ)/2) ∧ dir (((Hj P j + sj P j : ℤ) : ℝ)/2) = dir ((H0:ℝ)/2))))
    (joint : ∀ j : ℤ, A ≤ 2*j+1 → 2*j+1 < A + K → ∃ k : ℤ, 0 ≤ k ∧ Mj P (j+1) - Mj P j = k * s)
    (x y : ℝ) (x0 : (A:ℝ) ≤ x) (xy : x ≤ y) (y1 : y ≤ A + K) :
    Cone e1 e2 v H0 H1 s (Gc P e1 e2 v d y - Gc P e1 e2 v d x) := by
  refine cone_chain (Gc P e1 e2 v d) H0 H1 s A K (fun i hi x y a b c => ?_) x y x0 xy y1
  obtain ⟨j, h | h⟩ := parity (A + i)
  · have e : ((A + i : ℤ) : ℝ) = 2*(j:ℝ) := by rw [h]; push_cast; ring
    rw [e] at a c
    obtain ⟨p, q⟩ := piece j (by omega) (by omega)
    exact piece_cone P d d0 d1 j H0 H1 s p q x y a b c
  · have e : ((A + i : ℤ) : ℝ) = 2*(j:ℝ)+1 := by rw [h]; push_cast; ring
    rw [e] at a c
    exact joint_cone P d j H0 H1 s (joint j (by omega) (by omega)) x y a b (by linarith)

/-! ### The data around one cell -/

theorem idx (q p : ℤ) (p0 : 0 ≤ p) (p6 : p < 6) : (6*q+p)/6 = q ∧ (6*q+p) % 6 = p := by omega

theorem Hj_at (q : ℤ) (p : ℕ) (p6 : p < 6) : Hj P (6*q+p) = Hp P q p := by
  unfold Hj; rw [(idx q p (by omega) (by omega)).1, (idx q p (by omega) (by omega)).2, Int.toNat_natCast]
theorem sj_at (q : ℤ) (p : ℕ) (p6 : p < 6) : sj P (6*q+p) = sp P q p := by
  unfold sj; rw [(idx q p (by omega) (by omega)).1, (idx q p (by omega) (by omega)).2, Int.toNat_natCast]
theorem Mj_at (q : ℤ) (p : ℕ) (p6 : p < 6) : Mj P (6*q+p) = Mp P q p := by
  unfold Mj; rw [(idx q p (by omega) (by omega)).1, (idx q p (by omega) (by omega)).2, Int.toNat_natCast]
theorem Arc_at (q : ℤ) (p : ℕ) (p6 : p < 6) : Arc P (6*q+p) ↔
    ((τ P q = 1 ∨ τ P q = -1) ∧ p = 1) ∨ ((τ P q = 2 ∨ τ P q = -2) ∧ (p = 1 ∨ p = 3)) := by
  unfold Arc; rw [(idx q p (by omega) (by omega)).1, (idx q p (by omega) (by omega)).2]
  omega

/-- the last piece of the cell before -/
theorem before (q : ℤ) : ¬Arc P (6*q-1) ∧ Hj P (6*q-1) = H P q ∧ Mj P (6*q-1) = Mj P (6*q) := by
  have e : 6*q-1 = 6*(q-1) + ((5:ℕ):ℤ) := by push_cast; ring
  have na : ¬Arc P (6*q-1) := by rw [e, Arc_at P _ _ (by omega)]; omega
  have s0 := (sj_zero P _).2 na
  refine ⟨na, ?_, ?_⟩
  · have h := Hj_next P (6*q-1)
    rw [sub_add_cancel, s0, add_zero] at h
    have z : 6*q = 6*q + ((0:ℕ):ℤ) := by simp
    rw [← h, z, Hj_at P q 0 (by omega)]; rfl
  · have z : 6*q = 6*q + ((0:ℕ):ℤ) := by simp
    conv_rhs => rw [z]
    rw [e, Mj_at P _ _ (by omega), Mj_at P q 0 (by omega)]
    have n := zin_next P (q-1)
    rw [sub_add_cancel] at n
    unfold Mp
    rw [if_neg (by omega), if_neg (fun h => by omega), if_pos rfl, n]

/-- the directions and parities of the pieces of one cell -/
theorem Hp_values (q : ℤ) (p : ℕ) (p6 : p < 6) :
    (τ P q = 0 → Hp P q p = H P q) ∧
    (τ P q = 1 ∨ τ P q = -1 → Hp P q p = if p ≤ 1 then H P q else H P (q+1)) ∧
    (τ P q = 2 ∨ τ P q = -2 → Hp P q p = if p ≤ 1 then H P q else if p ≤ 3 then H P q + τ P q / 2 else H P (q+1)) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · unfold Hp; split_ifs <;> rfl
  · have t0 : τ P q ≠ 0 := by omega
    unfold Hp
    rw [if_neg t0, if_pos t]
    split_ifs <;> first | rfl | omega
  · have t0 : τ P q ≠ 0 := by omega
    have t1 : ¬(τ P q = 1 ∨ τ P q = -1) := by omega
    unfold Hp
    rw [if_neg t0, if_neg t1]
    split_ifs <;> first | rfl | omega

/-- the level changes of the joints of one cell go one way -/
theorem joints_of (q : ℤ) (p : ℕ) (p5 : p < 5) : ∃ k : ℤ, 0 ≤ k ∧
    Mj P (6*q+p+1) - Mj P (6*q+p) = k * P.sg (cell P q).1 := by
  have e : 6*q+(p:ℤ)+1 = 6*q + ((p+1 : ℕ):ℤ) := by push_cast; ring
  rw [e, Mj_at P q _ (by omega), Mj_at P q p (by omega)]
  have z := zdiff P q
  have l : (0:ℤ) ≤ len P q := Int.natCast_nonneg _
  have c : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  by_cases t : τ P q = 2 ∨ τ P q = -2
  · rcases c with c | c | c | c | c <;> subst c
    · exact ⟨len P q, l, by simp [Mp, t, z]; ring⟩
    · exact ⟨0, le_rfl, by simp [Mp, t]⟩
    · exact ⟨len P q, l, by simp [Mp, t, z]; ring⟩
    · exact ⟨0, le_rfl, by simp [Mp, t]⟩
    · exact ⟨0, le_rfl, by simp [Mp, t]⟩
  · rcases c with c | c | c | c | c <;> subst c
    · exact ⟨2 * len P q, by omega, by simp [Mp, t, z]; ring⟩
    all_goals exact ⟨0, le_rfl, by simp [Mp, t]⟩

/-- the pieces of the cell (and the last one before), with their directions -/
theorem piece_dirs (q j : ℤ) (a : 6*q-1 ≤ j) (b : j < 6*q+6) :
    (j = 6*q-1 ∧ ¬Arc P j ∧ Hj P j = H P q) ∨ ∃ p : ℕ, p < 6 ∧ j = 6*q+p := by
  by_cases h : j = 6*q-1
  · exact Or.inl ⟨h, h ▸ (before P q).1, h ▸ (before P q).2.1⟩
  · exact Or.inr ⟨(j - 6*q).toNat, by omega, by omega⟩

theorem joint_dirs (q j : ℤ) (a : 6*q-1 ≤ j) (b : j < 6*q+5) :
    ∃ k : ℤ, 0 ≤ k ∧ Mj P (j+1) - Mj P j = k * P.sg (cell P q).1 := by
  by_cases h : j = 6*q-1
  · refine ⟨0, le_rfl, ?_⟩
    rw [h, sub_add_cancel, (before P q).2.2, sub_self, zero_mul]
  · obtain ⟨p, p5, e⟩ : ∃ p : ℕ, p < 5 ∧ j = 6*q+p := ⟨(j - 6*q).toNat, by omega, by omega⟩
    rw [e]; exact joints_of P q p p5

theorem loc (F : Frame e1 e2 v) (t0 : ℝ) (t00 : 0 ≤ t0) (t01 : t0 ≤ 1) (x0 x1 : ℝ) (h01 : x0 ≤ x1)
    (rest : ∀ w ∈ Icc x0 x1, Gc P e1 e2 v t0 w = Gc P e1 e2 v t0 x0) :
    ∃ l : E3, ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∀ x y, x0 - 1/4 < x → x ≤ y → y < x1 + 1/4 →
      (1:ℝ) * ‖Gc P e1 e2 v d y - Gc P e1 e2 v d x‖ ≤ ⟪l, Gc P e1 e2 v d y - Gc P e1 e2 v d x⟫ := by
  set q : ℤ := ⌊(x0 + 3/2) / 12⌋ with hq
  have qa : 12*(q:ℝ) - 3/2 ≤ x0 := by
    have := Int.floor_le ((x0 + 3/2) / 12); rw [← hq] at this; linarith
  have qb : x0 < 12*(q:ℝ) + 21/2 := by
    have := Int.lt_floor_add_one ((x0 + 3/2) / 12); rw [← hq] at this; linarith
  have sgs := P.sg_cases (cell P q).1
  set sg := P.sg (cell P q).1 with hsg
  have Hs := H_succ P q
  have t := τ_cases P q
  -- the last piece of the cell always moves
  have e5 : 6*q+5 = 6*q + ((5:ℕ):ℤ) := by simp
  have na5 : ¬Arc P (6*q+5) := by rw [e5, Arc_at P q 5 (by omega)]; omega
  have nc5 : ¬Conn P (6*q+5) := fun k => by
    have := k.2
    omega
  have last : x0 < 12*(q:ℝ) + 21/2 → x1 < 12*(q:ℝ) + 21/2 := by
    intro h
    have := stop (Gc P e1 e2 v t0) (2*((6*q+5 : ℤ) : ℝ)) x0 x1
      (fun a b ha hb e => piece_moves P F t0 t00 t01 (6*q+5) na5 nc5 a b ha hb e) rest h01
      (by push_cast; linarith)
    push_cast at this; linarith
  -- a region with its cone
  have finish : ∀ (H0 H1 A : ℤ) (K : ℕ), (H1 - H0) % 2 = 1 →
      (∀ j : ℤ, A ≤ 2*j → 2*j < A + K →
        (dir ((Hj P j : ℝ)/2) = dir ((H0:ℝ)/2) ∨ dir ((Hj P j : ℝ)/2) = dir ((H1:ℝ)/2)) ∧
        (Arc P j → (dir ((Hj P j : ℝ)/2) = dir ((H0:ℝ)/2) ∧ dir (((Hj P j + sj P j : ℤ) : ℝ)/2) = dir ((H1:ℝ)/2)) ∨
          (dir ((Hj P j : ℝ)/2) = dir ((H1:ℝ)/2) ∧ dir (((Hj P j + sj P j : ℤ) : ℝ)/2) = dir ((H0:ℝ)/2)))) →
      (∀ j : ℤ, A ≤ 2*j+1 → 2*j+1 < A + K → ∃ k : ℤ, 0 ≤ k ∧ Mj P (j+1) - Mj P j = k * sg) →
      (A:ℝ) ≤ x0 - 1/4 → x1 + 1/4 ≤ A + K →
      ∃ l : E3, ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∀ x y, x0 - 1/4 < x → x ≤ y → y < x1 + 1/4 →
        (1:ℝ) * ‖Gc P e1 e2 v d y - Gc P e1 e2 v d x‖ ≤ ⟪l, Gc P e1 e2 v d y - Gc P e1 e2 v d x⟫ := by
    intro H0 H1 A K odd piece joint lo hi
    obtain ⟨l, hl⟩ := cone_graph F H0 H1 sg odd sgs
    exact ⟨l, fun d d0 d1 x y a b c => hl _ (region P d d0 d1 H0 H1 sg A K piece joint x y
      (by linarith) b (by linarith))⟩
  by_cases rev : τ P q = 2 ∨ τ P q = -2
  swap
  · -- a straight cell or a corner
    have x1b := last qb
    have span : ∀ (H0 H1 : ℤ), (H1 - H0) % 2 = 1 →
        (∀ j : ℤ, 6*q-1 ≤ j → j < 6*q+6 →
          (dir ((Hj P j : ℝ)/2) = dir ((H0:ℝ)/2) ∨ dir ((Hj P j : ℝ)/2) = dir ((H1:ℝ)/2)) ∧
          (Arc P j → (dir ((Hj P j : ℝ)/2) = dir ((H0:ℝ)/2) ∧ dir (((Hj P j + sj P j : ℤ) : ℝ)/2) = dir ((H1:ℝ)/2)) ∨
            (dir ((Hj P j : ℝ)/2) = dir ((H1:ℝ)/2) ∧ dir (((Hj P j + sj P j : ℤ) : ℝ)/2) = dir ((H0:ℝ)/2)))) →
        ∃ l : E3, ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∀ x y, x0 - 1/4 < x → x ≤ y → y < x1 + 1/4 →
          (1:ℝ) * ‖Gc P e1 e2 v d y - Gc P e1 e2 v d x‖ ≤ ⟪l, Gc P e1 e2 v d y - Gc P e1 e2 v d x⟫ := by
      intro H0 H1 odd piece
      refine finish H0 H1 (12*q-2) 13 odd (fun j a b => piece j (by omega) (by omega))
        (fun j a b => joint_dirs P q j (by omega) (by omega)) (by push_cast; linarith) (by push_cast; linarith)
    by_cases s : τ P q = 0
    · refine span (H P q) (H P q + 1) (by omega) fun j a b => ?_
      have key : ¬Arc P j ∧ Hj P j = H P q := by
        rcases piece_dirs P q j a b with ⟨-, na, h⟩ | ⟨p, p6, e⟩
        · exact ⟨na, h⟩
        · rw [e, Arc_at P q p p6, Hj_at P q p p6, (Hp_values P q p p6).1 s]
          exact ⟨by omega, rfl⟩
      exact ⟨Or.inl (by rw [key.2]), fun h => absurd h key.1⟩
    have co : τ P q = 1 ∨ τ P q = -1 := by omega
    refine span (H P q) (H P (q+1)) (by omega) fun j a b => ?_
    rcases piece_dirs P q j a b with ⟨-, na, h⟩ | ⟨p, p6, e⟩
    · exact ⟨Or.inl (by rw [h]), fun k => absurd k na⟩
    have hv := (Hp_values P q p p6).2.1 co
    rw [e, Arc_at P q p p6, Hj_at P q p p6, sj_at P q p p6, hv]
    refine ⟨?_, fun k => Or.inl ?_⟩
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have p1 : p = 1 := by omega
      have s1 : sp P q p = τ P q := by unfold sp; rw [if_pos co, if_pos p1]
      rw [if_pos (by omega), s1, ← Hs]; exact ⟨rfl, rfl⟩
  -- a reversal: the connector cuts the cell in two
  have nrm : ¬(τ P q = 1 ∨ τ P q = -1) := by omega
  have l2 := rev_len P q rev
  have k2 : 6*q+2 = 6*q + ((2:ℕ):ℤ) := by simp
  have k3 : 6*q+2+1 = 6*q + ((3:ℕ):ℤ) := by push_cast; ring
  have jm : Mj P (6*q+2) ≠ Mj P (6*q+2+1) := by
    rw [k3, k2, Mj_at P q 2 (by omega), Mj_at P q 3 (by omega)]
    have z := zdiff P q
    rw [← hsg] at z
    have m2 : Mp P q 2 = zin P q + zout P q := by
      unfold Mp; rw [if_neg (by omega), if_pos ⟨rev, by omega⟩]
    have m3 : Mp P q 3 = 2 * zout P q := by
      unfold Mp; rw [if_neg (by omega), if_neg (fun h => by omega)]
    rw [m2, m3, z]
    rcases sgs with s | s <;> rw [s] <;> omega
  have half : (τ P q / 2) % 2 = 1 := by omega
  have dbl : H P q + τ P q / 2 + τ P q / 2 = H P (q+1) := by omega
  by_cases side : x0 < 12*(q:ℝ) + 11/2
  · have x1b : x1 < 12*(q:ℝ) + 11/2 := by
      have mv : ∀ a b : ℝ, a ∈ Icc (2*((6*q+2 : ℤ) : ℝ) + 1) (2*((6*q+2 : ℤ) : ℝ) + 1 + 1) →
          b ∈ Icc (2*((6*q+2 : ℤ) : ℝ) + 1) (2*((6*q+2 : ℤ) : ℝ) + 1 + 1) →
          Gc P e1 e2 v t0 a = Gc P e1 e2 v t0 b → a = b := fun a b ha hb e => by
        have k : 2*((6*q+2 : ℤ) : ℝ) + 1 + 1 = 2*((6*q+2 : ℤ) : ℝ) + 2 := by ring
        rw [k] at ha hb
        exact joint_moves P F t0 (6*q+2) jm a b ha hb e
      have := stop (Gc P e1 e2 v t0) (2*((6*q+2 : ℤ) : ℝ) + 1) x0 x1 mv rest h01 (by push_cast; linarith)
      push_cast at this; linarith
    refine finish (H P q) (H P q + τ P q / 2) (12*q-2) 8 (by omega) (fun j a b => ?_)
      (fun j a b => joint_dirs P q j (by omega) (by omega)) (by push_cast; linarith) (by push_cast; linarith)
    rcases piece_dirs P q j (by omega) (by omega) with ⟨-, na, h⟩ | ⟨p, p6, e⟩
    · exact ⟨Or.inl (by rw [h]), fun k => absurd k na⟩
    have p3 : p < 3 := by omega
    have hv := (Hp_values P q p p6).2.2 rev
    rw [e, Arc_at P q p p6, Hj_at P q p p6, sj_at P q p p6, hv]
    refine ⟨?_, fun k => Or.inl ?_⟩
    · split
      · exact Or.inl rfl
      · rw [if_pos (by omega)]; exact Or.inr rfl
    · have p1 : p = 1 := by omega
      have s1 : sp P q p = τ P q / 2 := by unfold sp; rw [if_neg nrm, if_pos rev, if_pos (Or.inl p1)]
      rw [if_pos (by omega), s1]; exact ⟨rfl, rfl⟩
  · push_neg at side
    have x1b := last qb
    refine finish (H P q + τ P q / 2) (H P (q+1)) (12*q+5) 6 (by omega) (fun j a b => ?_)
      (fun j a b => joint_dirs P q j (by omega) (by omega)) (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨p, p6, e, p3⟩ : ∃ p : ℕ, p < 6 ∧ j = 6*q+p ∧ 3 ≤ p := ⟨(j - 6*q).toNat, by omega, by omega, by omega⟩
    have hv := (Hp_values P q p p6).2.2 rev
    rw [e, Arc_at P q p p6, Hj_at P q p p6, sj_at P q p p6, hv, if_neg (show ¬p ≤ 1 by omega)]
    refine ⟨?_, fun k => Or.inl ?_⟩
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have p1 : p = 3 := by omega
      have s1 : sp P q p = τ P q / 2 := by unfold sp; rw [if_neg nrm, if_pos rev, if_pos (Or.inr p1)]
      rw [if_pos (by omega), s1, dbl]; exact ⟨rfl, rfl⟩

include hv in
theorem regular (F : Frame e1 e2 v) :
    RegularFamily (fun _ : Fin 1 => ((2 * NN P : ℕ) : ℝ)) (fun d _ => Gc P e1 e2 v d) where
  pos _ := Nat.cast_pos.2 (by have := NN_pos P; omega)
  cont _ := Gc_cont P
  per d _ := Gc_per P d
  simple d hd i j x y e := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    rcases eq_or_lt_of_le hd.1 with h | h
    · rw [← h] at e ⊢; exact simple_zero P C hv x y e
    · exact simple_pos P F d h hd.2 x y e
  loc t0 ht0 side _ _ x0 x1 h01 rest := by
    obtain ⟨l, hl⟩ := loc P F t0 ht0.1 ht0.2 x0 x1 h01 rest
    exact ⟨l, 1, one_pos, 1/4, by norm_num, fun t ht _ _ x y a b c => hl t ht.1 ht.2 x y a b c⟩

theorem piece_reg (F : Frame e1 e2 v) : PieceReg ((2 * NN P : ℕ) : ℝ) (Gc P e1 e2 v 1) := by
  refine pieceReg_of_cells fun m => ?_
  obtain ⟨j, h | h⟩ := parity m
  · right
    have e : (m:ℝ) = 2*(j:ℝ) := by rw [h]; push_cast; ring
    rw [e]
    refine ⟨fun x => pt e1 e2 v (deriv (g P 1 j) (x - 2*j)) 0, ?_, fun x hx => ⟨?_, ?_⟩⟩
    · have c : Continuous fun x : ℝ => deriv (g P 1 j) (x - 2*j) :=
        ((smooth_g P 1 j).continuous_deriv (by simp)).comp (continuous_id.sub continuous_const)
      exact (cont_pt _ _ c continuous_const).continuousOn
    · have d : HasDerivAt (fun x : ℝ => g P 1 j (x - 2*j)) (deriv (g P 1 j) (x - 2*j)) x := by
        have a := (((smooth_g P 1 j).differentiable (by simp)) (x - 2*j)).hasDerivAt
        exact a.comp_sub_const x (2*(j:ℝ))
      have p := hasDerivWithinAt_pt (e1 := e1) (e2 := e2) (v := v) d.hasDerivWithinAt
        (hasDerivWithinAt_const x (Icc (2*(j:ℝ)) (2*j+1)) ((Mj P j : ℝ)/2))
      have eq : ∀ y ∈ Icc (2*(j:ℝ)) (2*j+1), Gc P e1 e2 v 1 y = pt e1 e2 v (g P 1 j (y - 2*j)) ((Mj P j : ℝ)/2) :=
        fun y hy => by unfold Gc; rw [cd_cell P 1 j hy, ht_cell P j hy]
      exact p.congr eq (eq x hx)
    · intro z
      have z0 : pt e1 e2 v (0:ℂ) 0 = 0 := by unfold pt; simp
      rw [← z0] at z
      obtain ⟨r, r0, d⟩ := tangent P j (x - 2*j)
      rw [(pt_inj F z).1] at d
      have dn : dir (a P j (x - 2*j)) ≠ 0 := by unfold dir; exact Complex.exp_ne_zero _
      exact mul_ne_zero (by exact_mod_cast r0.ne') dn d.symm
  · have e : (m:ℝ) = 2*(j:ℝ)+1 := by rw [h]; push_cast; ring
    rw [e]
    have e' : 2*(j:ℝ)+1+1 = 2*j+2 := by ring
    rw [e']
    set z0 : ℝ := (Mj P j : ℝ)/2 with hz0
    set z1 : ℝ := (Mj P (j+1) : ℝ)/2 with hz1
    have eq : ∀ y ∈ Icc (2*(j:ℝ)+1) (2*j+2), Gc P e1 e2 v 1 y
        = pt e1 e2 v (g P 1 j 1) ((1 - (y - (2*j+1))) * z0 + (y - (2*j+1)) * z1) := fun y hy => by
      unfold Gc; rw [cd_joint P 1 j hy, ht_joint P j hy]
    have first : (2*(j:ℝ)+1) ∈ Icc (2*(j:ℝ)+1) (2*j+2) := ⟨le_rfl, by linarith⟩
    by_cases same : z0 = z1
    · left
      intro x hx
      rw [eq x hx, eq _ first, same]; congr 1; ring
    right
    refine ⟨fun _ => pt e1 e2 v 0 (z1 - z0), continuousOn_const, fun x hx => ⟨?_, ?_⟩⟩
    · have dh : HasDerivAt (fun y : ℝ => (1 - (y - (2*j+1))) * z0 + (y - (2*j+1)) * z1) (z1 - z0) x := by
        have a := (hasDerivAt_id x).sub_const (2*(j:ℝ)+1)
        have := ((a.const_sub 1).mul_const z0).add (a.mul_const z1)
        exact this.congr_deriv (by ring)
      have p := hasDerivWithinAt_pt (e1 := e1) (e2 := e2) (v := v)
        (hasDerivWithinAt_const x (Icc (2*(j:ℝ)+1) (2*j+2)) (g P 1 j 1)) dh.hasDerivWithinAt
      exact p.congr eq (eq x hx)
    · intro z
      have o : pt e1 e2 v (0:ℂ) 0 = 0 := by unfold pt; simp
      have z' := z.trans o.symm
      exact same (by linarith [(pt_inj F z').2])

include hv in
/-- **The all-sharp curve has the knot type of the polygon.** -/
theorem has_type (IE : IsotopyExtensionThm) (F : Frame e1 e2 v) :
    HasType C.link (fun _ : Fin 1 => ((2 * NN P : ℕ) : ℝ)) fun _ => (front P 0).curve e1 e2 v := by
  have zero : HasType C.link (fun _ : Fin 1 => ((2 * NN P : ℕ) : ℝ)) fun _ => Gc P e1 e2 v 0 := by
    refine ⟨C.link, Link.equiv_refl _, Equiv.refl _, fun i => ?_⟩
    exact ⟨rtime P, rtime_cont P, rtime_mono P, rtime_per P, fun x => Gc0_path P C hv x⟩
  exact isotopyExtension_of_thm IE 1 _ (fun d _ => Gc P e1 e2 v d) (regular P C hv F)
    (fun _ => piece_reg P F) C.link zero

/-! ### The bound along one axis -/

/-- the cost of the six joints of one cell -/
theorem cell_cost (q : ℤ) : ∑ p ∈ Finset.range 6, cost P (6*q+p)
    ≤ (len P q : ℝ) / 2 + if (τ P q = 1 ∨ τ P q = -1) ∧ len P q = 0 then 1/2 else 0 := by
  have z : (zout P q : ℝ) - zin P q = len P q * P.sg (cell P q).1 := by
    have := zdiff P q
    have : zout P q - zin P q = len P q * P.sg (cell P q).1 := by omega
    exact_mod_cast this
  have az : |(zout P q : ℝ) - zin P q| = len P q := by
    rw [z, abs_mul, Nat.abs_cast]
    rcases P.sg_cases (cell P q).1 with s | s <;> rw [s] <;> simp
  have l0 : (0:ℝ) ≤ len P q := Nat.cast_nonneg _
  have e : ∀ p : ℕ, p < 5 → cost P (6*q+p)
      = max (|(Mp P q (p+1) : ℝ) - Mp P q p| / 4) (|(sp P q (p+1) : ℝ)| / 2) := fun p hp => by
    have c : 6*q+(p:ℤ)+1 = 6*q + ((p+1 : ℕ):ℤ) := by push_cast; ring
    unfold cost
    rw [c, Mj_at P q _ (by omega), Mj_at P q p (by omega), sj_at P q _ (by omega)]
  have e5 : cost P (6*q+5) = 0 := by
    have c : 6*q+5+1 = 6*(q+1) + ((0:ℕ):ℤ) := by push_cast; ring
    have c5 : 6*q+5 = 6*q + ((5:ℕ):ℤ) := by simp
    unfold cost
    rw [c, c5, Mj_at P _ 0 (by omega), sj_at P _ 0 (by omega), Mj_at P q 5 (by omega)]
    have s0 : sp P (q+1) 0 = 0 := by simp [sp]
    have m : Mp P (q+1) 0 = Mp P q 5 := by
      unfold Mp
      rw [if_pos rfl, if_neg (by omega), if_neg (fun h => by omega), zin_next]
    rw [s0, m]; simp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    show (((5:ℕ)):ℤ) = 5 by rfl, e5, add_zero]
  have t := τ_cases P q
  by_cases rev : τ P q = 2 ∨ τ P q = -2
  · have l2 : (2:ℝ) ≤ len P q := by exact_mod_cast rev_len P q rev
    have nrm : ¬(τ P q = 1 ∨ τ P q = -1) := by omega
    have h : |((τ P q / 2 : ℤ) : ℝ)| = 1 := by
      have : τ P q / 2 = 1 ∨ τ P q / 2 = -1 := by omega
      rcases this with k | k <;> rw [k] <;> simp
    have m0 : Mp P q 0 = 2 * zin P q := by simp [Mp]
    have m1 : Mp P q 1 = zin P q + zout P q := by simp [Mp, rev]
    have m2 : Mp P q 2 = zin P q + zout P q := by simp [Mp, rev]
    have m3 : Mp P q 3 = 2 * zout P q := by simp [Mp, rev]
    have m4 : Mp P q 4 = 2 * zout P q := by simp [Mp, rev]
    have m5 : Mp P q 5 = 2 * zout P q := by simp [Mp, rev]
    have s1 : sp P q 1 = τ P q / 2 := by unfold sp; rw [if_neg nrm, if_pos rev, if_pos (Or.inl rfl)]
    have s2 : sp P q 2 = 0 := by unfold sp; rw [if_neg nrm, if_pos rev, if_neg (by omega)]
    have s3 : sp P q 3 = τ P q / 2 := by unfold sp; rw [if_neg nrm, if_pos rev, if_pos (Or.inr rfl)]
    have s4 : sp P q 4 = 0 := by unfold sp; rw [if_neg nrm, if_pos rev, if_neg (by omega)]
    have s5 : sp P q 5 = 0 := by unfold sp; rw [if_neg nrm, if_pos rev, if_neg (by omega)]
    rw [if_neg (fun k => nrm k.1), add_zero, m0, m1, m2, m3, m4, m5, s1, s2, s3, s4, s5]
    have d1 : ((zin P q + zout P q : ℤ) : ℝ) - ((2 * zin P q : ℤ) : ℝ) = (zout P q : ℝ) - zin P q := by
      push_cast; ring
    have d3 : ((2 * zout P q : ℤ) : ℝ) - ((zin P q + zout P q : ℤ) : ℝ) = (zout P q : ℝ) - zin P q := by
      push_cast; ring
    rw [d1, d3, az, h]
    simp only [sub_self, abs_zero, zero_div, Int.cast_zero, max_self]
    have : max ((len P q : ℝ)/4) (1/2) = (len P q : ℝ)/4 := max_eq_left (by linarith)
    rw [this]; linarith
  have m0 : Mp P q 0 = 2 * zin P q := by simp [Mp]
  have mk : ∀ p : ℕ, p ≠ 0 → Mp P q p = 2 * zout P q := fun p p0 => by
    unfold Mp; rw [if_neg p0, if_neg (fun h => rev h.1)]
  have sk : ∀ p : ℕ, p ≠ 1 → sp P q p = 0 := fun p p1 => by
    unfold sp; split_ifs <;> omega
  rw [m0, mk 1 (by omega), mk 2 (by omega), mk 3 (by omega), mk 4 (by omega), mk 5 (by omega),
    sk 2 (by omega), sk 3 (by omega), sk 4 (by omega), sk 5 (by omega)]
  have d : ((2 * zout P q : ℤ) : ℝ) - ((2 * zin P q : ℤ) : ℝ) = 2 * ((zout P q : ℝ) - zin P q) := by
    push_cast; ring
  rw [d, abs_mul, az, abs_two]
  simp only [sub_self, abs_zero, zero_div, Int.cast_zero, max_self, add_zero]
  have q4 : 2 * (len P q : ℝ) / 4 = (len P q : ℝ)/2 := by ring
  rw [q4]
  rcases (show τ P q = 0 ∨ (τ P q = 1 ∨ τ P q = -1) by omega) with s | s
  · have s1 : sp P q 1 = 0 := by unfold sp; rw [if_neg (by omega), if_neg (by omega)]
    rw [s1, if_neg (fun k => by omega), add_zero]
    simp only [Int.cast_zero, abs_zero, zero_div]
    exact (max_eq_left (by linarith)).le
  · have s1 : sp P q 1 = τ P q := by unfold sp; rw [if_pos s, if_pos rfl]
    have h : |((τ P q : ℤ) : ℝ)| = 1 := by rcases s with k | k <;> rw [k] <;> simp
    rw [s1, h]
    by_cases l : len P q = 0
    · rw [if_pos ⟨s, l⟩, l]; norm_num
    · rw [if_neg (fun k => l k.2), add_zero]
      have : (1:ℝ) ≤ len P q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 l
      exact max_le le_rfl (by linarith)

theorem sum_six (f : ℕ → ℝ) (K : ℕ) : ∑ j ∈ Finset.range (6*K), f j = ∑ q ∈ Finset.range K, ∑ p ∈ Finset.range 6, f (6*q+p) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ (n := K), ← ih, Nat.mul_succ, Finset.sum_range_add]

/-- whether the cell is a corner without vertical edges -/
def Flat (c : P.Cell') : Prop := P.w (P.next c).1 ≠ P.w c.1 ∧ P.len c.1 = 0

instance : DecidablePred (Flat P) := fun c => by unfold Flat; infer_instance

theorem cost_cells : ∑ j ∈ Finset.range (NN P), cost P j
    ≤ ∑ c : P.Cell', ((P.len c.1 : ℝ)/2 + if Flat P c then 1/2 else 0) := by
  have N : NN P = 6 * (K P).toNat := by
    have := NN_cast P
    unfold Nn at this
    have := K_pos P
    omega
  rw [N, sum_six (fun j => cost P j), ← sum_cells P]
  refine Finset.sum_le_sum fun q _ => ?_
  have c := cell_cost P q
  have e : ∑ p ∈ Finset.range 6, cost P ((6 * q + p : ℕ) : ℤ) = ∑ p ∈ Finset.range 6, cost P (6*(q:ℤ)+p) :=
    Finset.sum_congr rfl fun p _ => by push_cast; rfl
  rw [e]
  refine c.trans (add_le_add le_rfl ?_)
  by_cases h : (τ P q = 1 ∨ τ P q = -1) ∧ len P q = 0
  · have f : Flat P (cell P q) := by
      refine ⟨fun k => ?_, h.2⟩
      have s : step P (q+1) = step P q := by rw [next_step]; exact k
      have : τ P q = 0 := by unfold τ; rw [if_pos s]
      omega
    rw [if_pos h, if_pos f]
  · rw [if_neg h]; split <;> norm_num

include C hv in
/-- the arc index of the polygon, seen along the vertical axis -/
theorem view_bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) (F : Frame e1 e2 v) :
    (C.link.arcIndex : ℝ) ≤ ∑ c : P.Cell', ((P.len c.1 : ℝ)/2 + if Flat P c then 1/2 else 0) :=
  (bound P IE DP F C.link (has_type P C hv IE F)).trans (cost_cells P)

/-! ### The three axes -/

/-- the frame in which the polygon seen along the axis `A` is the polygon itself -/
theorem view_frame (P : Polygon n) (A : Fin 3) : ∃ e1 e2 v : E3, Frame e1 e2 v ∧ ∀ i : ZMod n,
    toE (vertex P.closed.w i) = pt e1 e2 v ⟨((P.rot A).xy i).1, ((P.rot A).xy i).2⟩ ((P.rot A).z i) := by
  have vr : ∀ i : ZMod n, (P.rot A).v i = Polygon.perm A (P.v i) := fun i => by
    show vertex (fun k => Cells.rot A.val (P.w k)) i = Polygon.perm A (vertex P.w i)
    unfold vertex
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => Polygon.vec_rot A _
  -- the three unit vectors
  have frame : ∀ a b c : Int × Int × Int, (a = (1,0,0) ∧ b = (0,1,0) ∧ c = (0,0,1)) ∨
      (a = (0,1,0) ∧ b = (0,0,1) ∧ c = (1,0,0)) ∨ (a = (0,0,1) ∧ b = (1,0,0) ∧ c = (0,1,0)) →
      Frame (toE a) (toE b) (toE c) := by
    intro a b c h
    have nrm : ∀ u : Int × Int × Int, u = (1,0,0) ∨ u = (0,1,0) ∨ u = (0,0,1) → ‖toE u‖ = 1 := by
      intro u hu
      rcases hu with h | h | h <;> subst h <;> simp [toE, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have orth : ∀ u w : Int × Int × Int, u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2 = 0 → ⟪toE u, toE w⟫ = 0 := by
      intro u w h
      simp only [toE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.toLp_apply]
      have : (w.1:ℝ) * u.1 + w.2.1 * u.2.1 + w.2.2 * u.2.2 = 0 := by
        have h' : w.1 * u.1 + w.2.1 * u.2.1 + w.2.2 * u.2.2 = 0 := by linear_combination h
        exact_mod_cast h'
      exact this
    refine ⟨nrm a ?_, nrm b ?_, nrm c ?_, orth a b ?_, orth a c ?_, orth b c ?_, ?_⟩
    all_goals rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    all_goals subst h1 h2 h3
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | decide
      | (unfold cross toE; ext k; fin_cases k <;> simp [crossProduct])
  -- coordinates
  have coords : ∀ (a b c : Int × Int × Int) (x y z : ℤ),
      pt (toE a) (toE b) (toE c) ⟨x, y⟩ z
        = toE (x * a.1 + y * b.1 + z * c.1, x * a.2.1 + y * b.2.1 + z * c.2.1, x * a.2.2 + y * b.2.2 + z * c.2.2) := by
    intro a b c x y z
    unfold pt toE
    ext k; fin_cases k <;> simp
  have A3 : A = 0 ∨ A = 1 ∨ A = 2 := by omega
  have main : ∀ a b c : Int × Int × Int, ((a = (1,0,0) ∧ b = (0,1,0) ∧ c = (0,0,1)) ∨
      (a = (0,1,0) ∧ b = (0,0,1) ∧ c = (1,0,0)) ∨ (a = (0,0,1) ∧ b = (1,0,0) ∧ c = (0,1,0))) →
      (∀ u : Int × Int × Int, u = ((Polygon.perm A u).1 * a.1 + (Polygon.perm A u).2.1 * b.1
          + (Polygon.perm A u).2.2 * c.1, (Polygon.perm A u).1 * a.2.1 + (Polygon.perm A u).2.1 * b.2.1
          + (Polygon.perm A u).2.2 * c.2.1, (Polygon.perm A u).1 * a.2.2 + (Polygon.perm A u).2.1 * b.2.2
          + (Polygon.perm A u).2.2 * c.2.2)) →
      ∃ e1 e2 v : E3, Frame e1 e2 v ∧ ∀ i : ZMod n,
        toE (vertex P.closed.w i) = pt e1 e2 v ⟨((P.rot A).xy i).1, ((P.rot A).xy i).2⟩ ((P.rot A).z i) := by
    intro a b c h back
    refine ⟨toE a, toE b, toE c, frame a b c h, fun i => ?_⟩
    rw [coords]
    congr 1
    have e := vr i
    unfold Polygon.xy Polygon.z
    rw [e]
    exact back (P.v i)
  rcases A3 with h | h | h
  · refine main (0,1,0) (0,0,1) (1,0,0) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) fun u => ?_
    subst h
    obtain ⟨x, y, z⟩ := u
    simp [Polygon.perm]
  · refine main (0,0,1) (1,0,0) (0,1,0) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) fun u => ?_
    subst h
    obtain ⟨x, y, z⟩ := u
    simp [Polygon.perm]
  · refine main (1,0,0) (0,1,0) (0,0,1) (Or.inl ⟨rfl, rfl, rfl⟩) fun u => ?_
    subst h
    obtain ⟨x, y, z⟩ := u
    simp [Polygon.perm]

/-- the flat corners of the three views are at most the corners of the polygon -/
theorem flat_corners (P : Polygon n) :
    ∑ A : Fin 3, (Finset.univ.filter fun c : (P.rot A).Cell' => Flat (P.rot A) c).card ≤ corners P.w := by
  have one : ∀ a b : Step, b ≠ a.opp → ∑ A : Fin 3, (if (Cells.rot A.val a).val < 4 ∧ (Cells.rot A.val b).val < 4
      ∧ Cells.rot A.val b ≠ Cells.rot A.val a then 1 else 0) ≤ corner a b := by decide
  have no_back : ∀ i : ZMod n, P.w (i+1) ≠ (P.w i).opp := by
    intro i
    have : ∀ (a b : Step), b = a.opp → (a.vec + b.vec = 0) := by decide
    intro h
    have s := this _ _ h
    have v2 : vertex P.w (i+1+1) = vertex P.w i := by
      have a := P.v_succ i
      have b := P.v_succ (i+1)
      unfold Polygon.v at a b
      rw [b, a, add_assoc, s, add_zero]
    have := P.simple v2
    have two : (2 : ZMod n) = 0 := by linear_combination this
    have : ((2:ℕ) : ZMod n) = 0 := by exact_mod_cast two
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    have := P.two_lt
    omega
  have each : ∀ A : Fin 3, (Finset.univ.filter fun c : (P.rot A).Cell' => Flat (P.rot A) c).card
      ≤ ∑ i : ZMod n, (if (Cells.rot A.val (P.w i)).val < 4 ∧ (Cells.rot A.val (P.w (i+1))).val < 4
        ∧ Cells.rot A.val (P.w (i+1)) ≠ Cells.rot A.val (P.w i) then 1 else 0) := by
    intro A
    rw [← Finset.card_filter]
    refine Finset.card_le_card_of_injOn (fun c => c.1) (fun c hc => ?_) (fun a _ b _ e => Subtype.ext e)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at hc ⊢
    obtain ⟨ne, l⟩ := hc
    have nx : ((P.rot A).next c).1 = c.1 + 1 := by
      have e : ((P.rot A).next c).1 = c.1 + 1 + (P.rot A).len c.1 := rfl
      rw [e, l, Nat.cast_zero, add_zero]
    have h2 := ((P.rot A).next c).2
    unfold Polygon.hor at h2
    rw [nx] at h2 ne
    exact ⟨c.2, h2, ne⟩
  refine (Finset.sum_le_sum fun A _ => each A).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => one _ _ (no_back i)).trans (le_of_eq ?_)
  unfold corners
  have e4 : ∀ i : ZMod n, i+4 = (i+3)+1 := fun i => by ring
  simp only [e4]
  exact (Equiv.sum_comp (Equiv.addRight (3 : ZMod n)) fun i => corner (P.w i) (P.w (i+1))).symm

end Sharp

/-- **`thm:main`, `6 alpha <= L + C`** (`arc_index_bound.tex`): for every closed lattice polygon without spurs and
Empty-Box words (the conditions in `Polygon`). `C` is `corners`, the number of pairs of consecutive perpendicular
edges. -/
theorem six_alpha_le (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) {n : ℕ} [NeZero n] (P : Polygon n) :
    6 * (P.closed.link.arcIndex : ℝ) ≤ n + corners P.w := by
  have one : ∀ A : Fin 3, (P.closed.link.arcIndex : ℝ)
      ≤ ((Finset.univ.filter fun i => ¬((P.rot A).w i).val < 4).card : ℝ)/2
        + ((Finset.univ.filter fun c : (P.rot A).Cell' => Sharp.Flat (P.rot A) c).card : ℝ)/2 := by
    intro A
    obtain ⟨e1, e2, v, F, hv⟩ := Sharp.view_frame P A
    refine (Sharp.view_bound (P.rot A) P.closed hv IE DP F).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [← Finset.sum_div]
      have := (P.rot A).sum_len_le
      have : (∑ c : (P.rot A).Cell', ((P.rot A).len c.1 : ℝ))
          ≤ ((Finset.univ.filter fun i => ¬((P.rot A).w i).val < 4).card : ℝ) := by exact_mod_cast this
      linarith
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
  have s := Finset.sum_le_sum fun A (_ : A ∈ (Finset.univ : Finset (Fin 3))) => one A
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div] at s
  have v : ∑ A : Fin 3, ((Finset.univ.filter fun i => ¬((P.rot A).w i).val < 4).card : ℝ) = n := by
    exact_mod_cast P.vertical_views
  have c : ∑ A : Fin 3, ((Finset.univ.filter fun c : (P.rot A).Cell' => Sharp.Flat (P.rot A) c).card : ℝ)
      ≤ corners P.w := by
    exact_mod_cast Sharp.flat_corners P
  rw [v] at s
  push_cast at s ⊢
  linarith

end Lattice
