/- **The front bound.** No lattice here. A closed curve is given by smooth planar pieces, a height `z` along them,
and two integers `kR, kL` per piece that say at which height the two Legendrian lifts run (`a + kR` and
`-(a + kL)`, `a` the direction of the piece in half-turns). Between two pieces there is a vertical joint. If `(shadow,
z)` has the knot type `K`, and at every double point the order of `z` is the order of both lifts, then
`alpha(K)` is at most half the total of the jumps of `kR` and `kL`.

This is `Ropelength.arcIndex_le` with the two `Cells` filled in: the even cells are the pieces, the odd cells the
joints. A crossing in the wrong order is repaired by giving the upper strand two more joints, with jumps `+1, -1`. -/
import Ropelength.ArcBound

open Ropelength Real Set
open scoped ContDiff

namespace Lattice

/-- A front with `N` pieces. Everything is indexed by `ℤ`, with period `N`; `w` is the total turning in full turns. -/
structure Front (N : ℕ) where
  /-- the shadow of a piece, used on `[0,1]` -/
  g : ℤ → ℝ → ℂ
  /-- its direction, in half-turns -/
  a : ℤ → ℝ → ℝ
  /-- the height of the curve itself -/
  z : ℤ → ℝ → ℝ
  /-- the lift in the structure `ξ_R` has the height `a + kR` -/
  kR : ℤ → ℤ
  /-- the lift in the structure `ξ_L` has the height `-(a + kL)` -/
  kL : ℤ → ℤ
  w : ℤ
  N_pos : 0 < N
  smooth_g : ∀ j, ContDiff ℝ ∞ (g j)
  smooth_a : ∀ j, ContDiff ℝ ∞ (a j)
  smooth_z : ∀ j, ContDiff ℝ ∞ (z j)
  /-- the shadow moves, in the direction `a` -/
  tangent : ∀ j, ∀ x ∈ Icc (0:ℝ) 1, ∃ r > (0:ℝ), deriv (g j) x = r * dir (a j x)
  per_g : ∀ j, g (j+N) = g j
  per_a : ∀ j x, a (j+N) x = a j x + 2 * w
  per_z : ∀ j, z (j+N) = z j
  per_kR : ∀ j, kR (j+N) = kR j - 2 * w
  per_kL : ∀ j, kL (j+N) = kL j - 2 * w
  join_g : ∀ j, g j 1 = g (j+1) 0
  join_a : ∀ j, a j 1 = a (j+1) 0

/-- a function made of cells, shifted by an even number, is the function of the shifted cells -/
theorem zig_shift {X : Type*} (E O : ℤ → ℝ → X) (m : ℤ) (x : ℝ) :
    zig E O (x + 2*m) = zig (fun k => E (k+m)) (fun k => O (k+m)) x := by
  have f : ⌊x + 2*(m:ℝ)⌋ = ⌊x⌋ + 2*m := by
    rw [show (2*(m:ℝ)) = ((2*m : ℤ):ℝ) by push_cast; ring, Int.floor_add_intCast]
  unfold zig zcell
  rw [f]
  have p : (⌊x⌋ + 2*m) % 2 = ⌊x⌋ % 2 := by omega
  have d : (⌊x⌋ + 2*m) / 2 = ⌊x⌋ / 2 + m := by omega
  have e : x + 2*(m:ℝ) - ((⌊x⌋ + 2*m : ℤ):ℝ) = x - ⌊x⌋ := by push_cast; ring
  simp only [p, d, e]

namespace Front
variable {N : ℕ} (F : Front N)

/-! the values on the joints, and on the pieces and joints of a lift -/
def gO : ℤ → ℝ → ℂ := fun j _ => F.g j 1
def zO : ℤ → ℝ → ℝ := fun j x => (1-x) * F.z j 1 + x * F.z (j+1) 0
def aO : ℤ → ℝ → ℝ := fun j _ => F.a j 1
def lE (s : ℝ) (k : ℤ → ℤ) : ℤ → ℝ → ℝ := fun j x => s * (F.a j x + k j)
def lO (s : ℝ) (k : ℤ → ℤ) : ℤ → ℝ → ℝ := fun j x => s * (F.a j 1 + ((1-x) * k j + x * k (j+1)))

/-- the shadow, the height, the direction and a lift as functions of one parameter, of period `2N`:
`[2j, 2j+1]` is the piece `j`, `[2j+1, 2j+2]` the joint after it -/
noncomputable def c : ℝ → ℂ := zig F.g F.gO
noncomputable def height0 : ℝ → ℝ := zig F.z F.zO
noncomputable def ang : ℝ → ℝ := zig F.a F.aO
/-- the lift in the structure `s = ±1` with the integers `k` -/
noncomputable def lift (s : ℝ) (k : ℤ → ℤ) : ℝ → ℝ := zig (F.lE s k) (F.lO s k)
noncomputable def hR : ℝ → ℝ := F.lift 1 F.kR
noncomputable def hL : ℝ → ℝ := F.lift (-1) F.kL

/-- two parameters of one point, or of one joint -/
def Same (_F : Front N) (x y : ℝ) : Prop := ∃ m : ℤ, x = y + m * (2*N : ℕ) ∨
  ∃ j : ℤ, x ∈ Icc (2*j+1 : ℝ) (2*j+2) ∧ y + m * (2*N : ℕ) ∈ Icc (2*j+1 : ℝ) (2*j+2)

theorem g_h1 : ∀ j, F.g j 1 = F.gO j 0 := fun _ => rfl
theorem g_h2 : ∀ j, F.gO j 1 = F.g (j+1) 0 := F.join_g
theorem z_h1 : ∀ j, F.z j 1 = F.zO j 0 := fun j => by simp [zO]
theorem z_h2 : ∀ j, F.zO j 1 = F.z (j+1) 0 := fun j => by simp [zO]
theorem a_h1 : ∀ j, F.a j 1 = F.aO j 0 := fun _ => rfl
theorem a_h2 : ∀ j, F.aO j 1 = F.a (j+1) 0 := F.join_a
theorem l_h1 (s : ℝ) (k : ℤ → ℤ) : ∀ j, F.lE s k j 1 = F.lO s k j 0 := fun j => by simp [lE, lO]
theorem l_h2 (s : ℝ) (k : ℤ → ℤ) : ∀ j, F.lO s k j 1 = F.lE s k (j+1) 0 := fun j => by simp [lE, lO, F.join_a j]

/-! ### Periods -/

theorem c_per : Function.Periodic F.c (2*N : ℕ) := fun x => by
  have e : ((2*N : ℕ) : ℝ) = 2 * ((N:ℤ):ℝ) := by push_cast; ring
  unfold c; rw [e, zig_shift]
  have E : (fun k => F.g (k+(N:ℤ))) = F.g := funext F.per_g
  have O : (fun k => F.gO (k+(N:ℤ))) = F.gO := by funext j x; simp only [gO, F.per_g]
  rw [E, O]
theorem z_per : Function.Periodic F.height0 (2*N : ℕ) := fun x => by
  have e : ((2*N : ℕ) : ℝ) = 2 * ((N:ℤ):ℝ) := by push_cast; ring
  unfold height0; rw [e, zig_shift]
  have E : (fun k => F.z (k+(N:ℤ))) = F.z := funext F.per_z
  have O : (fun k => F.zO (k+(N:ℤ))) = F.zO := by
    funext j x; simp only [zO, show j + (N:ℤ) + 1 = j + 1 + N by ring, F.per_z]
  rw [E, O]
theorem ang_per (x : ℝ) : F.ang (x + (2*N : ℕ)) = F.ang x + 2 * F.w := by
  have e : ((2*N : ℕ) : ℝ) = 2 * ((N:ℤ):ℝ) := by push_cast; ring
  unfold ang; rw [e, zig_shift]
  unfold zig zcell aO
  simp only [F.per_a]
  split <;> rfl
theorem lift_per (s : ℝ) (k : ℤ → ℤ) (hk : ∀ j, k (j+N) = k j - 2 * F.w) :
    Function.Periodic (F.lift s k) (2*N : ℕ) := fun x => by
  have e : ((2*N : ℕ) : ℝ) = 2 * ((N:ℤ):ℝ) := by push_cast; ring
  unfold lift; rw [e, zig_shift]
  have E : (fun j => F.lE s k (j+(N:ℤ))) = F.lE s k := by
    funext j x; simp only [lE]; rw [F.per_a, hk]; push_cast; ring
  have O : (fun j => F.lO s k (j+(N:ℤ))) = F.lO s k := by
    funext j x; simp only [lO]
    rw [F.per_a, hk, show j + (N:ℤ) + 1 = j + 1 + N by ring, hk]; push_cast; ring
  rw [E, O]

/-! ### The slopes of the pieces are bounded -/

theorem per_int {β : Type*} {f : ℤ → β} (h : ∀ j, f (j+N) = f j) (j : ℤ) : f j = f (j % N) := by
  have p : Function.Periodic f (N:ℤ) := h
  have := p.sub_int_mul_eq (x := j) (j / N)
  rw [← this, Int.emod_def, mul_comm]
  rfl

theorem slopes : ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ x ∈ Icc (0:ℝ) 1, |deriv (F.z j) x| ≤ M * ‖deriv (F.g j) x‖ ∧
    |deriv (F.a j) x| ≤ M * ‖deriv (F.g j) x‖ := by
  have gpos : ∀ j, ∀ x ∈ Icc (0:ℝ) 1, 0 < ‖deriv (F.g j) x‖ := fun j x hx => by
    obtain ⟨r, r0, e⟩ := F.tangent j x hx
    have : ‖dir (F.a j x)‖ = 1 := by unfold dir; exact Complex.norm_exp_ofReal_mul_I _
    rw [e, norm_mul, this, mul_one, Complex.norm_real, Real.norm_of_nonneg r0.le]; exact r0
  have one : ∀ j, ∃ C : ℝ, ∀ x ∈ Icc (0:ℝ) 1, ‖(|deriv (F.z j) x| + |deriv (F.a j) x|) / ‖deriv (F.g j) x‖‖ ≤ C := by
    intro j
    refine isCompact_Icc.exists_bound_of_continuousOn ?_
    have z := (F.smooth_z j).continuous_deriv (by simp)
    have a := (F.smooth_a j).continuous_deriv (by simp)
    have g := (F.smooth_g j).continuous_deriv (by simp)
    exact ((z.abs.add a.abs).continuousOn).div g.norm.continuousOn fun x hx => (gpos j x hx).ne'
  choose C hC using one
  have C0 : ∀ j, 0 ≤ C j := fun j => (norm_nonneg _).trans (hC j 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨∑ i ∈ Finset.range N, C i, Finset.sum_nonneg fun i _ => C0 i, fun j x hx => ?_⟩
  have Npos : (0:ℤ) < N := by exact_mod_cast F.N_pos
  have m0 := Int.emod_nonneg j Npos.ne'
  have m1 := Int.emod_lt_of_pos j Npos
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le m0
  have iN : i ∈ Finset.range N := Finset.mem_range.2 (by omega)
  have eg : F.g j = F.g i := by rw [per_int F.per_g j, hi]
  have ez : F.z j = F.z i := by rw [per_int F.per_z j, hi]
  have ea : deriv (F.a j) = deriv (F.a i) := by
    have p : ∀ k : ℤ, deriv (F.a (k+N)) = deriv (F.a k) := fun k => by
      have : F.a (k+N) = fun x => F.a k x + 2 * F.w := funext (F.per_a k)
      rw [this]; funext y; rw [deriv_add_const]
    rw [per_int (f := fun k => deriv (F.a k)) p j, hi]
  have b := hC i x hx
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (gpos i x hx)] at b
  have le : C i ≤ ∑ i ∈ Finset.range N, C i := Finset.single_le_sum (f := fun i : ℕ => C i) (fun i _ => C0 i) iN
  have b' := b.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  rw [eg, ez, ea]
  exact ⟨le_trans (le_add_of_nonneg_right (abs_nonneg _)) b', le_trans (le_add_of_nonneg_left (abs_nonneg _)) b'⟩

/-! ### The cells -/

/-- the two `Cells` of `Ropelength`, one for each structure -/
noncomputable def cells (M : ℝ) (M0 : 0 ≤ M) (slope : ∀ j, ∀ x ∈ Icc (0:ℝ) 1,
      |deriv (F.z j) x| ≤ M * ‖deriv (F.g j) x‖ ∧ |deriv (F.a j) x| ≤ M * ‖deriv (F.g j) x‖)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℤ → ℤ) (hk : ∀ j, k (j+N) = k j - 2 * F.w)
    (sep : ∀ x y, F.c x = F.c y → F.Same x y ∨ 0 < (F.height0 x - F.height0 y) * (F.lift s k x - F.lift s k y)) :
    Cells 1 M 0 s where
  P _ := 2*N
  P_pos _ := by have := F.N_pos; omega
  c _ := F.c
  z _ := F.height0
  h _ := F.lift s k
  a _ := F.ang
  b _ := F.ang
  c' _ := zcell (fun j => deriv (F.g j)) fun _ _ => 0
  z' _ := zcell (fun j => deriv (F.z j)) fun j _ => F.z (j+1) 0 - F.z j 1
  h' _ := zcell (fun j x => s * deriv (F.a j) x) fun j _ => s * ((k (j+1) : ℝ) - k j)
  a' _ := zcell (fun j => deriv (F.a j)) fun _ _ => 0
  b' _ := zcell (fun j => deriv (F.a j)) fun _ _ => 0
  dc _ := zig_deriv F.g_h1 F.g_h2
    (fun j r _ => (((F.smooth_g j).differentiable (by simp)) r).hasDerivAt.hasDerivWithinAt)
    (fun j r _ => hasDerivWithinAt_const _ _ _)
  dz _ := zig_deriv F.z_h1 F.z_h2
    (fun j r _ => (((F.smooth_z j).differentiable (by simp)) r).hasDerivAt.hasDerivWithinAt)
    (fun j r _ => by
      have := (((hasDerivAt_id r).const_sub 1).mul_const (F.z j 1)).add ((hasDerivAt_id r).mul_const (F.z (j+1) 0))
      refine (this.congr_deriv ?_).hasDerivWithinAt
      ring)
  dh _ := zig_deriv (F.l_h1 s k) (F.l_h2 s k)
    (fun j r _ => ((((((F.smooth_a j).differentiable (by simp)) r).hasDerivAt).add_const _).const_mul s).hasDerivWithinAt)
    (fun j r _ => by
      have := (((((hasDerivAt_id r).const_sub 1).mul_const (k j : ℝ)).add ((hasDerivAt_id r).mul_const (k (j+1) : ℝ))).const_add
        (F.a j 1)).const_mul s
      refine (this.congr_deriv ?_).hasDerivWithinAt
      ring)
  da _ := zig_deriv F.a_h1 F.a_h2
    (fun j r _ => (((F.smooth_a j).differentiable (by simp)) r).hasDerivAt.hasDerivWithinAt)
    (fun j r _ => hasDerivWithinAt_const _ _ _)
  db _ := zig_deriv F.a_h1 F.a_h2
    (fun j r _ => (((F.smooth_a j).differentiable (by simp)) r).hasDerivAt.hasDerivWithinAt)
    (fun j r _ => hasDerivWithinAt_const _ _ _)
  cc _ := zcell_cont (fun j => ((F.smooth_g j).continuous_deriv (by simp)).continuousOn) fun _ => continuousOn_const
  cz _ := zcell_cont (fun j => ((F.smooth_z j).continuous_deriv (by simp)).continuousOn) fun _ => continuousOn_const
  ch _ := zcell_cont (fun j => (((F.smooth_a j).continuous_deriv (by simp)).const_smul s).continuousOn)
    fun _ => continuousOn_const
  ca _ := zcell_cont (fun j => ((F.smooth_a j).continuous_deriv (by simp)).continuousOn) fun _ => continuousOn_const
  cb _ := zcell_cont (fun j => ((F.smooth_a j).continuous_deriv (by simp)).continuousOn) fun _ => continuousOn_const
  pc _ := F.c_per
  pz _ := F.z_per
  ph _ := F.lift_per s k hk
  pab _ := ⟨F.w, fun x => ⟨F.ang_per x, F.ang_per x⟩⟩
  q1 := by norm_num
  ab _ x := by simp
  M0 := M0
  Move _ m := m % 2 = 0
  Vert _ m := m % 2 = 1 ∧ (F.z (m/2+1) 0 - F.z (m/2) 1 ≠ 0 ∨ s * ((k (m/2+1) : ℝ) - k (m/2)) ≠ 0)
  Rest _ m := m % 2 = 1 ∧ F.z (m/2+1) 0 - F.z (m/2) 1 = 0 ∧ s * ((k (m/2+1) : ℝ) - k (m/2)) = 0
  kind _ m := by
    rcases Int.emod_two_eq_zero_or_one m with h | h
    · exact Or.inl h
    · by_cases a : F.z (m/2+1) 0 - F.z (m/2) 1 = 0 ∧ s * ((k (m/2+1) : ℝ) - k (m/2)) = 0
      · exact Or.inr (Or.inr ⟨h, a⟩)
      · exact Or.inr (Or.inl ⟨h, not_and_or.1 a⟩)
  move _ m h := by
    obtain ⟨j, rfl | rfl⟩ := parity m
    swap; · omega
    have cell : ∀ x ∈ Icc ((2*j : ℤ):ℝ) ((2*j : ℤ) + 1), x - 2*(j:ℝ) ∈ Icc (0:ℝ) 1 := fun x hx => by
      push_cast at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have ev : ∀ x ∈ Icc ((2*j : ℤ):ℝ) ((2*j : ℤ) + 1), F.ang x = F.a j (x - 2*j) ∧
        F.lift s k x = s * (F.a j (x - 2*j) + k j) := fun x hx => by
      push_cast at hx
      exact ⟨by unfold ang; exact zig_even F.a_h1 F.a_h2 j hx,
        by unfold lift; exact zig_even (F.l_h1 s k) (F.l_h2 s k) j hx⟩
    constructor
    · intro x hx
      obtain ⟨r, r0, e⟩ := F.tangent j _ (cell x hx)
      have nr : ‖deriv (F.g j) (x - 2*j)‖ = r := by
        have : ‖dir (F.a j (x - 2*j))‖ = 1 := by unfold dir; exact Complex.norm_exp_ofReal_mul_I _
        rw [e, norm_mul, this, mul_one, Complex.norm_real, Real.norm_of_nonneg r0.le]
      have b := slope j _ (cell x hx)
      rw [nr] at b
      have as : |s| = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
      refine ⟨r, r0, ?_, ?_, ?_⟩
      · rw [zcell_even, (ev x hx).1]; exact e
      · rw [zcell_even]; exact b.1
      · rw [zcell_even, abs_mul, as, one_mul]; exact b.2
    · refine ⟨k j, fun x hx => ?_⟩
      rw [(ev x hx).1, (ev x hx).2]
      have ss : s * s = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
      linear_combination (F.a j (x - 2*j) + k j) * ss
  vert _ m h := by
    obtain ⟨j, rfl | rfl⟩ := parity m
    · exact absurd h.1 (by omega)
    obtain ⟨-, h⟩ := h
    rw [show (2*j+1)/2 = j by omega] at h
    refine ⟨_, _, h, fun x _ => ⟨1, one_pos, ?_, ?_, ?_, ?_⟩, fun _ x _ => ?_⟩
    all_goals rw [zcell_odd]
    all_goals simp
  rest _ m h x _ := by
    obtain ⟨j, rfl | rfl⟩ := parity m
    · exact absurd h.1 (by omega)
    obtain ⟨-, h, h'⟩ := h
    rw [show (2*j+1)/2 = j by omega] at h h'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [zcell_odd]
    exacts [h, h']
  int _ m := by
    have m0 : (m:ℝ) ∈ Icc (m:ℝ) (m+1) := ⟨le_rfl, by linarith⟩
    have ss : s * s = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
    unfold lift ang
    rw [zig_eq (F.l_h1 s k) (F.l_h2 s k) m m0, zig_eq F.a_h1 F.a_h2 m m0]
    obtain ⟨j, rfl | rfl⟩ := parity m
    · refine ⟨k j, ?_⟩
      rw [zcell_even, zcell_even]; simp only [lE]; push_cast
      rw [sub_self]; linear_combination (F.a j 0 + k j) * ss
    · refine ⟨k j, ?_⟩
      rw [zcell_odd, zcell_odd]; simp only [lO, aO]; push_cast
      rw [sub_self, sub_zero, one_mul, zero_mul, add_zero]
      linear_combination (F.a j 1 + k j) * ss
  adj _ m m' l h h' := ⟨m+1, by omega, by have := h.1; have := h'.1; omega, show (m+1) % 2 = 0 by have := h.1; omega⟩
  simple t ht i j x y ec eh := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have P : Function.Periodic (fun w => (1-t) * F.height0 w + t * F.lift s k w) ((2*N : ℕ) : ℝ) := fun w => by
      simp only [F.z_per w, F.lift_per s k hk w]
    rcases sep x y ec with ⟨m, same | ⟨q, hx, hy⟩⟩ | pos
    · refine ⟨m, fun w hw => ?_⟩
      have e : y + (m:ℝ) * ((2*N : ℕ) : ℝ) = x := same.symm
      rw [e, uIcc_self, mem_singleton_iff] at hw
      rw [hw]; exact ⟨rfl, rfl⟩
    · refine ⟨m, fun w hw => ?_⟩
      -- on a joint the shadow rests and the height is affine
      have J : ∀ v ∈ Icc (2*q+1 : ℝ) (2*q+2), F.c v = F.g q 1 ∧
          (1-t) * F.height0 v + t * F.lift s k v
            = ((1-t) * F.z q 1 + t * (s * (F.a q 1 + k q)))
              + (v - (2*q+1)) * ((1-t) * (F.z (q+1) 0 - F.z q 1) + t * (s * ((k (q+1) : ℝ) - k q))) := fun v hv => by
        refine ⟨by unfold c; exact zig_odd F.g_h1 F.g_h2 q hv, ?_⟩
        unfold height0 lift
        rw [zig_odd F.z_h1 F.z_h2 q hv,
          zig_odd (F.l_h1 s k) (F.l_h2 s k) q hv]
        simp only [zO, lO]
        ring
      have wI := (ordConnected_Icc.uIcc_subset hx hy) hw
      have hxy := P.int_mul m y
      have comm := add_comm y ((m:ℝ) * ((2*N : ℕ) : ℝ))
      rw [comm] at hxy
      have hy' : (m:ℝ) * ((2*N : ℕ) : ℝ) + y ∈ Icc (2*q+1 : ℝ) (2*q+2) := comm ▸ hy
      rw [comm] at hw
      have ey : (1-t) * F.height0 ((m:ℝ) * ((2*N : ℕ) : ℝ) + y) + t * F.lift s k ((m:ℝ) * ((2*N : ℕ) : ℝ) + y)
          = (1-t) * F.height0 x + t * F.lift s k x := by
        rw [eh]; exact hxy
      rw [(J x hx).2, (J _ hy').2] at ey
      refine ⟨by rw [(J w wI).1, (J x hx).1], ?_⟩
      rw [(J w wI).2, (J x hx).2]
      set B := (1-t) * (F.z (q+1) 0 - F.z q 1) + t * (s * ((k (q+1) : ℝ) - k q))
      by_cases b : B = 0
      · simp [b]
      have : (m:ℝ) * ((2*N : ℕ) : ℝ) + y - (2*q+1) = x - (2*q+1) := mul_right_cancel₀ b (by linarith)
      have e : (m:ℝ) * ((2*N : ℕ) : ℝ) + y = x := by linarith
      rw [e, uIcc_self, mem_singleton_iff] at hw
      rw [hw]
    · exfalso
      have : (1-t) * (F.height0 x - F.height0 y) + t * (F.lift s k x - F.lift s k y) = 0 := by linear_combination eh
      obtain ⟨t0, t1⟩ := ht
      rcases mul_pos_iff.1 pos with ⟨a, b⟩ | ⟨a, b⟩
      · rcases eq_or_lt_of_le t0 with z | z
        · rw [← z] at this; simp at this; linarith
        · nlinarith [mul_pos z b, mul_nonneg (sub_nonneg.2 t1) a.le]
      · rcases eq_or_lt_of_le t0 with z | z
        · rw [← z] at this; simp at this; linarith
        · nlinarith [mul_pos z (neg_pos.2 b), mul_nonneg (sub_nonneg.2 t1) (neg_pos.2 a).le]

/-! ### The bound -/

/-- the curve itself, in the frame `e1, e2, v` -/
noncomputable def curve (e1 e2 v : E3) (x : ℝ) : E3 := pt e1 e2 v (F.c x) (F.height0 x)

/-- **The front bound.** `alpha(K)` is at most half the total of the jumps of `kR` and `kL`. -/
theorem front_bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) {e1 e2 v : E3} (Fr : Frame e1 e2 v)
    (K : Link) (hK : HasType K (fun _ : Fin 1 => ((2*N : ℕ) : ℝ)) fun _ => F.curve e1 e2 v)
    (sep : ∀ x y, F.c x = F.c y → F.Same x y ∨
      (0 < (F.height0 x - F.height0 y) * (F.hR x - F.hR y) ∧ 0 < (F.height0 x - F.height0 y) * (F.hL x - F.hL y))) :
    (K.arcIndex : ℝ) ≤ (1/2) * ∑ j ∈ Finset.range N,
      (|(F.kR (j+1) : ℝ) - F.kR j| + |(F.kL (j+1) : ℝ) - F.kL j|) := by
  obtain ⟨M, M0, slope⟩ := F.slopes
  set R := F.cells M M0 slope 1 (Or.inl rfl) F.kR F.per_kR (fun x y e => (sep x y e).imp_right And.left) with hR
  set L := F.cells M M0 slope (-1) (Or.inr rfl) F.kL F.per_kL (fun x y e => (sep x y e).imp_right And.right) with hL
  have smooth : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℤ → ℤ) (hk : ∀ j, k (j+N) = k j - 2 * F.w) (h),
      (F.cells M M0 slope s hs k hk h).Smooth := by
    intro s hs k hk h i m
    have shift : ContDiff ℝ ∞ fun x : ℝ => x - m := contDiff_id.sub contDiff_const
    have shift' : ContDiff ℝ ∞ fun x : ℝ => x - (m:ℝ) := shift
    obtain ⟨j, rfl | rfl⟩ := parity m
    · have mem : ∀ x ∈ Icc ((2*j : ℤ):ℝ) ((2*j : ℤ) + 1), x ∈ Icc (2*j:ℝ) (2*j+1) := fun x hx => by
        push_cast at hx; exact hx
      constructor
      · refine ((F.smooth_g j).comp (contDiff_id.sub (contDiff_const (c := (2*j:ℝ))))).contDiffOn.congr fun x hx => ?_
        exact zig_even F.g_h1 F.g_h2 j (mem x hx)
      · refine ((contDiff_const (c := s)).mul (((F.smooth_a j).comp
          (contDiff_id.sub (contDiff_const (c := (2*j:ℝ))))).add (contDiff_const (c := (k j : ℝ))))).contDiffOn.congr
          fun x hx => ?_
        exact zig_even (F.l_h1 s k) (F.l_h2 s k) j (mem x hx)
    · have mem : ∀ x ∈ Icc ((2*j+1 : ℤ):ℝ) ((2*j+1 : ℤ) + 1), x ∈ Icc (2*j+1:ℝ) (2*j+2) := fun x hx => by
        push_cast at hx; exact ⟨hx.1, by linarith [hx.2]⟩
      constructor
      · refine (contDiffOn_const (c := F.g j 1)).congr fun x hx => ?_
        exact zig_odd F.g_h1 F.g_h2 j (mem x hx)
      · have : ContDiff ℝ ∞ fun x : ℝ => s * (F.a j 1
            + ((1 - (x - (2*j+1))) * (k j : ℝ) + (x - (2*j+1)) * k (j+1))) := by fun_prop
        refine this.contDiffOn.congr fun x hx => ?_
        exact zig_odd (F.l_h1 s k) (F.l_h2 s k) j (mem x hx)
  have typ : HasType K (fun i => (R.P i : ℝ)) (R.fam e1 e2 v 0) := by
    have e : R.fam e1 e2 v 0 = fun _ => F.curve e1 e2 v := by
      funext i x
      unfold Cells.fam Cells.ht curve
      simp only [hR, cells, sub_zero, one_mul, zero_mul, add_zero]
    rw [e]; exact hK
  have main := arcIndex_le (isotopyExtension_of_thm IE) DP R L rfl rfl rfl rfl (smooth _ _ _ _ _) (smooth _ _ _ _ _)
    Fr K typ
  refine main.trans (le_of_eq ?_)
  have even : ∀ (f : ℕ → ℝ) (K : ℕ), ∑ m ∈ Finset.range (2*K), f m = ∑ j ∈ Finset.range K, (f (2*j) + f (2*j+1)) := by
    intro f K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2*(K+1) = 2*K+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ _ K]
      ring
  have X : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℤ → ℤ) (hk : ∀ j, k (j+N) = k j - 2 * F.w) (h) (j : ℤ),
      (F.cells M M0 slope s hs k hk h).X 0 (2*j) = 0 ∧
      |(F.cells M M0 slope s hs k hk h).X 0 (2*j+1)| = |(k (j+1) : ℝ) - k j| := by
    intro s hs k hk h j
    have ev : ∀ m : ℤ, F.ang (m:ℝ) = zcell F.a F.aO m m ∧ F.lift s k (m:ℝ)
        = zcell (F.lE s k) (F.lO s k) m m :=
      fun m => by
        have m0 : (m:ℝ) ∈ Icc (m:ℝ) (m+1) := ⟨le_rfl, by linarith⟩
        exact ⟨by unfold ang; exact zig_eq F.a_h1 F.a_h2 m m0,
          by unfold lift; exact zig_eq (F.l_h1 s k) (F.l_h2 s k) m m0⟩
    have n1 : ((2*j : ℤ):ℝ) + 1 = ((2*j+1 : ℤ):ℝ) := by push_cast; ring
    have n2 : ((2*j+1 : ℤ):ℝ) + 1 = ((2*(j+1) : ℤ):ℝ) := by push_cast; ring
    have e0 := ev (2*j)
    have e1 := ev (2*j+1)
    have e2 := ev (2*(j+1))
    rw [zcell_even, zcell_even] at e0 e2
    rw [zcell_odd, zcell_odd] at e1
    have c0 : ((2*j : ℤ):ℝ) - 2*(j:ℝ) = 0 := by push_cast; ring
    have c1 : ((2*j+1 : ℤ):ℝ) - (2*(j:ℝ)+1) = 0 := by push_cast; ring
    have c2 : ((2*(j+1) : ℤ):ℝ) - 2*((j+1 : ℤ):ℝ) = 0 := by push_cast; ring
    rw [c0] at e0; rw [c1] at e1; rw [c2] at e2
    unfold Cells.X
    change (F.lift s k (((2*j : ℤ):ℝ)+1) - F.lift s k ((2*j : ℤ):ℝ)) - s * (F.ang (((2*j : ℤ):ℝ)+1)
        - F.ang ((2*j : ℤ):ℝ)) = 0 ∧ |(F.lift s k (((2*j+1 : ℤ):ℝ)+1) - F.lift s k ((2*j+1 : ℤ):ℝ))
        - s * (F.ang (((2*j+1 : ℤ):ℝ)+1) - F.ang ((2*j+1 : ℤ):ℝ))| = |(k (j+1) : ℝ) - k j|
    rw [n1, n2, e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]
    simp only [lE, lO, aO]
    rw [← F.join_a j]
    constructor
    · ring
    · have as : |s| = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
      rw [show s * (F.a j 1 + k (j+1)) - s * (F.a j 1 + ((1-0) * k j + 0 * k (j+1))) - s * (F.a j 1 - F.a j 1)
          = s * ((k (j+1) : ℝ) - k j) by ring, abs_mul, as, one_mul]
  have P1 : ∀ i, R.P i = 2*N := fun _ => rfl
  simp only [P1, Fin.sum_univ_one]
  congr 1
  rw [even]
  refine Finset.sum_congr rfl fun j _ => ?_
  have r := X 1 (Or.inl rfl) F.kR F.per_kR (fun x y e => (sep x y e).imp_right And.left) j
  have l := X (-1) (Or.inr rfl) F.kL F.per_kL (fun x y e => (sep x y e).imp_right And.right) j
  push_cast
  rw [← hR] at r
  rw [← hL] at l
  rw [r.1, l.1, r.2, l.2]
  simp

end Front
end Lattice
