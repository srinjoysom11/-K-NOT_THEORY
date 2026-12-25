/- **Repair of wrong crossings.** A front may have double points at which the order of `z` is not the order of a
lift. If the upper strand there is raised by 1 (in that structure) on a short part of a piece, the order becomes
right, and the total of the jumps of `k` grows by at most 2. So each such crossing costs 1
(`front_bound_lift`). This is "lift the upper one by 1 on a short segment at the crossing" of file 10, Section 4.

Every piece is cut into `K` equal parts, `K` large, and `k` is raised on the three parts around the crossing. -/
import Lattice.Front

open Ropelength Real Set
open scoped ContDiff

namespace Lattice

/-! ### A block of three in a cycle -/

/-- the indicator of the three cells around `b`, in a cycle of length `M` -/
def block (M b m : ℤ) : ℤ := if (m - b + 1) % M < 3 then 1 else 0

theorem block_per (M b m : ℤ) : block M b (m + M) = block M b m := by
  unfold block
  rw [show m + M - b + 1 = (m - b + 1) + M by ring, Int.add_emod_right]

theorem block_nonneg (M b m : ℤ) : 0 ≤ block M b m := by unfold block; split <;> omega

theorem sum_range_shift (f : ℤ → ℤ) (M : ℕ) (per : ∀ m, f (m + M) = f m) (a : ℤ) :
    ∑ m ∈ Finset.range M, f (m + a) = ∑ m ∈ Finset.range M, f m := by
  have step : ∀ a : ℤ, ∑ m ∈ Finset.range M, f (m + (a+1)) = ∑ m ∈ Finset.range M, f (m + a) := by
    intro a
    have h1 := Finset.sum_range_succ (fun m : ℕ => f (m + a)) M
    have h2 := Finset.sum_range_succ' (fun m : ℕ => f (m + a)) M
    have e : f ((M:ℤ) + a) = f (((0:ℕ):ℤ) + a) := by
      rw [add_comm, per]; simp
    have c : ∑ m ∈ Finset.range M, f (((m+1 : ℕ):ℤ) + a) = ∑ m ∈ Finset.range M, f (m + (a+1)) :=
      Finset.sum_congr rfl fun m _ => by
        rw [show ((m+1 : ℕ):ℤ) + a = (m:ℤ) + (a+1) by push_cast; ring]
    omega
  induction a using Int.induction_on with
  | zero => simp
  | succ a ih => rw [step, ih]
  | pred a ih =>
    have := step (-(a:ℤ) - 1)
    rw [show -(a:ℤ) - 1 + 1 = -(a:ℤ) by ring] at this
    rw [← this, ih]

/-- a block of three has two jumps in a period -/
theorem sum_block (M : ℕ) (hM : 4 ≤ M) (b : ℤ) :
    ∑ m ∈ Finset.range M, |block M b (m+1) - block M b m| = 2 := by
  set f : ℤ → ℤ := fun m => |block M (1:ℤ) (m+1) - block M 1 m| with hf
  have per : ∀ m, f (m + M) = f m := fun m => by
    simp only [hf, show m + (M:ℤ) + 1 = (m + 1) + M by ring, block_per]
  have e : ∀ m : ℕ, |block M b (m+1) - block M b m| = f (m + (1 - b)) := fun m => by
    have s : ∀ u : ℤ, block M b u = block M 1 (u + (1 - b)) := fun u => by
      unfold block; rw [show u + (1 - b) - 1 + 1 = u - b + 1 by ring]
    simp only [hf, s, show (m:ℤ) + 1 + (1 - b) = (m:ℤ) + (1 - b) + 1 by ring]
  simp only [e]
  rw [sum_range_shift f M per]
  have v : ∀ m : ℕ, m < M → f m = if m = 2 ∨ m = M - 1 then 1 else 0 := by
    intro m hm
    have a : ((m:ℤ) - 1 + 1) % (M:ℤ) = m := by
      rw [show (m:ℤ) - 1 + 1 = m by ring]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have c : ((m:ℤ) + 1 - 1 + 1) % (M:ℤ) = if m = M - 1 then 0 else (m:ℤ)+1 := by
      rw [show (m:ℤ) + 1 - 1 + 1 = m + 1 by ring]
      split
      · rw [show (m:ℤ) + 1 = M by omega, Int.emod_self]
      · exact Int.emod_eq_of_lt (by omega) (by omega)
    simp only [hf, block, a, c]
    by_cases h1 : m = M - 1
    · rw [if_pos h1, if_pos (Or.inr h1), if_pos (by omega), if_neg (by omega)]; rfl
    · rw [if_neg h1]
      by_cases h2 : m = 2
      · rw [if_pos (Or.inl h2), if_neg (by omega), if_pos (by omega)]; rfl
      · rw [if_neg (show ¬(m = 2 ∨ m = M - 1) by omega)]
        by_cases h3 : m < 2
        · rw [if_pos (by omega), if_pos (by omega)]; rfl
        · rw [if_neg (by omega), if_neg (by omega)]; rfl
  rw [Finset.sum_congr rfl fun m hm => v m (Finset.mem_range.1 hm), Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const]
  have : (Finset.range M).filter (fun m => m = 2 ∨ m = M - 1) = {2, M - 1} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [this, Finset.card_pair (by omega)]; rfl

/-! ### The front with more joints -/

namespace Front
variable {N : ℕ} (F : Front N) (K : ℕ)

/-- the parameter of the old front for the piece `m` of the new one, and for the joint after it -/
noncomputable def ρE (_F : Front N) (K : ℕ) : ℤ → ℝ → ℝ := fun m x => 2 * ((m / K : ℤ) : ℝ) + (((m % K : ℤ) : ℝ) + x) / K
noncomputable def ρO (_F : Front N) (K : ℕ) : ℤ → ℝ → ℝ := fun m x =>
  if m % K = K - 1 then 2 * ((m / K : ℤ) : ℝ) + 1 + x
  else 2 * ((m / K : ℤ) : ℝ) + (((m % K : ℤ) : ℝ) + 1) / K
noncomputable def ρ : ℝ → ℝ := zig (F.ρE K) (F.ρO K)

variable {K} (K0 : 0 < K)

include K0 in
theorem next_cases (m : ℤ) :
    (m % K = K - 1 ∧ (m+1) / K = m / K + 1 ∧ (m+1) % K = 0) ∨
    (m % K ≠ K - 1 ∧ (m+1) / K = m / K ∧ (m+1) % K = m % K + 1) := by
  have K' : (0:ℤ) < K := by exact_mod_cast K0
  have a := Int.emod_nonneg m K'.ne'
  have b := Int.emod_lt_of_pos m K'
  have d := Int.mul_ediv_add_emod m K
  by_cases h : m % K = K - 1
  · refine Or.inl ⟨h, ?_⟩
    have := (Int.ediv_emod_unique K' (a := m+1) (r := 0) (q := m / K + 1)).2
      ⟨by rw [mul_add, mul_one]; omega, le_rfl, K'⟩
    exact this
  · refine Or.inr ⟨h, ?_⟩
    have := (Int.ediv_emod_unique K' (a := m+1) (r := m % K + 1) (q := m / K)).2
      ⟨by omega, by omega, by omega⟩
    exact this

include K0 in
theorem ρ_h1 : ∀ m, F.ρE K m 1 = F.ρO K m 0 := fun m => by
  have k0 : (K:ℝ) ≠ 0 := by positivity
  unfold ρE ρO
  split
  · rename_i h
    rw [h]; push_cast; rw [sub_add_cancel, div_self k0, add_zero]
  · rfl

include K0 in
theorem ρ_h2 : ∀ m, F.ρO K m 1 = F.ρE K (m+1) 0 := fun m => by
  have k0 : (K:ℝ) ≠ 0 := by positivity
  unfold ρE ρO
  rcases next_cases K0 m with ⟨h, d, e⟩ | ⟨h, d, e⟩
  · rw [if_pos h, d, e]; push_cast; ring
  · rw [if_neg h, d, e]; push_cast; ring

theorem index_range (m : ℤ) (K0 : 0 < K) : (0:ℝ) ≤ ((m % K : ℤ) : ℝ) ∧ ((m % K : ℤ) : ℝ) + 1 ≤ K := by
  have K' : (0:ℤ) < K := by exact_mod_cast K0
  have a := Int.emod_nonneg m K'.ne'
  have b := Int.emod_lt_of_pos m K'
  exact ⟨by exact_mod_cast a, by exact_mod_cast (show m % K + 1 ≤ (K:ℤ) by omega)⟩

/-- the parameter of a piece of the new front is a parameter of a piece of the old one -/
theorem ρE_mem (K0 : 0 < K) (m : ℤ) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    (((m % K : ℤ) : ℝ) + x) / K ∈ Icc (0:ℝ) 1 := by
  have k0 : (0:ℝ) < K := by exact_mod_cast K0
  obtain ⟨a, b⟩ := index_range m K0
  exact ⟨div_nonneg (by linarith) k0.le, (div_le_one k0).2 (by linarith)⟩

include K0 in
theorem ρ_even (m : ℤ) {x : ℝ} (hx : x ∈ Icc (2*m:ℝ) (2*m+1)) : F.ρ K x = F.ρE K m (x - 2*m) := by
  unfold ρ; exact zig_even (F.ρ_h1 K0) (F.ρ_h2 K0) m hx

include K0 in
theorem ρ_oddc (m : ℤ) {x : ℝ} (hx : x ∈ Icc (2*m+1:ℝ) (2*m+2)) : F.ρ K x = F.ρO K m (x - (2*m+1)) := by
  unfold ρ; exact zig_odd (F.ρ_h1 K0) (F.ρ_h2 K0) m hx

include K0 in
theorem ρ_mono : Monotone (F.ρ K) := by
  have k0 : (0:ℝ) < K := by exact_mod_cast K0
  have cell : ∀ n : ℤ, MonotoneOn (F.ρ K) (Icc (n:ℝ) (n+1)) := by
    intro n u hu w hw uw
    obtain ⟨m, rfl | rfl⟩ := parity n
    · push_cast at hu hw
      rw [F.ρ_even K0 m hu, F.ρ_even K0 m hw]
      unfold ρE
      have : (((m % K : ℤ) : ℝ) + (u - 2*m)) / K ≤ (((m % K : ℤ) : ℝ) + (w - 2*m)) / K :=
        div_le_div_of_nonneg_right (by linarith) k0.le
      linarith
    · have hu' : u ∈ Icc (2*m+1:ℝ) (2*m+2) := by push_cast at hu; exact ⟨hu.1, by linarith [hu.2]⟩
      have hw' : w ∈ Icc (2*m+1:ℝ) (2*m+2) := by push_cast at hw; exact ⟨hw.1, by linarith [hw.2]⟩
      rw [F.ρ_oddc K0 m hu', F.ρ_oddc K0 m hw']
      unfold ρO
      split
      · linarith
      · exact le_rfl
  intro x y xy
  refine monotone_of_cells (f := F.ρ K) (A := x) (B := y) (fun m u w _ _ h1 h2 h3 => ?_) x y le_rfl xy le_rfl
  exact cell m ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2

include K0 in
theorem ρ_cont : Continuous (F.ρ K) := by
  refine continuous_of_cells fun n => ?_
  obtain ⟨m, rfl | rfl⟩ := parity n
  · refine ContinuousOn.congr (f := fun x => F.ρE K m (x - 2*m)) ?_ fun x hx => ?_
    · unfold ρE; fun_prop
    · push_cast at hx; exact F.ρ_even K0 m hx
  · refine ContinuousOn.congr (f := fun x => F.ρO K m (x - (2*m+1))) ?_ fun x hx => ?_
    · unfold ρO; split <;> fun_prop
    · push_cast at hx; exact F.ρ_oddc K0 m ⟨hx.1, by linarith [hx.2]⟩

include K0 in
theorem ρ_per (x : ℝ) : F.ρ K (x + 2 * ((N * K : ℕ) : ℝ)) = F.ρ K x + (2*N : ℕ) := by
  have K' : (K:ℤ) ≠ 0 := by have := K0; omega
  have e : (2 * ((N * K : ℕ) : ℝ)) = 2 * (((N*K : ℕ) : ℤ) : ℝ) := by push_cast; ring
  unfold ρ; rw [e, zig_shift]
  have d : ∀ m : ℤ, (m + ((N*K : ℕ):ℤ)) / K = m / K + N := fun m => by
    rw [Nat.cast_mul, Int.add_mul_ediv_right _ _ K']
  have r : ∀ m : ℤ, (m + ((N*K : ℕ):ℤ)) % K = m % K := fun m => by
    rw [Nat.cast_mul, Int.add_mul_emod_self_right]
  unfold zig zcell
  unfold ρE ρO
  simp only [d, r]
  split
  · push_cast; ring
  · split <;> (push_cast; ring)

/-- two parameters with the same old parameter lie on one joint -/
theorem ρ_eq (K0 : 0 < K) {x y : ℝ} (xy : x < y) (e : F.ρ K x = F.ρ K y) :
    ∃ m : ℤ, x ∈ Icc (2*m+1:ℝ) (2*m+2) ∧ y ∈ Icc (2*m+1:ℝ) (2*m+2) := by
  have k0 : (0:ℝ) < K := by exact_mod_cast K0
  have const : ∀ w ∈ Icc x y, F.ρ K w = F.ρ K x := fun w hw =>
    le_antisymm (by rw [e]; exact F.ρ_mono K0 hw.2) (F.ρ_mono K0 hw.1)
  -- no part of a piece is in `[x, y]`
  have no : ∀ m : ℤ, ∀ a b : ℝ, x ≤ a → a < b → b ≤ y → (2*m:ℝ) ≤ a → b ≤ 2*m+1 → False := by
    intro m a b h1 h2 h3 h4 h5
    have ea := const a ⟨h1, by linarith⟩
    have eb := const b ⟨by linarith, h3⟩
    rw [F.ρ_even K0 m ⟨h4, by linarith⟩] at ea
    rw [F.ρ_even K0 m ⟨by linarith, h5⟩] at eb
    have := ea.trans eb.symm
    unfold ρE at this
    have := (div_left_inj' k0.ne').1 (add_left_cancel this)
    linarith
  obtain ⟨m, h | h⟩ := parity ⌊x⌋
  · exfalso
    have a := Int.floor_le x
    have b := Int.lt_floor_add_one x
    rw [h] at a b; push_cast at a b
    exact no m x (min y (2*m+1)) le_rfl (lt_min xy b) (min_le_left _ _) a (min_le_right _ _)
  · have a := Int.floor_le x
    have b := Int.lt_floor_add_one x
    rw [h] at a b; push_cast at a b
    refine ⟨m, ⟨a, by linarith⟩, by linarith, ?_⟩
    by_contra c
    push_neg at c
    exact no (m+1) (2*m+2) (min y (2*m+3)) (by linarith) (lt_min c (by linarith)) (min_le_left _ _)
      (by push_cast; linarith) (by push_cast; linarith [min_le_right y (2*(m:ℝ)+3)])

/-! ### The new front -/

include K0 in
/-- `F` with every piece cut into `K` parts, and `χR`, `χL` added to the two lifts -/
noncomputable def refine' (χR χL : ℤ → ℤ) (pR : ∀ m, χR (m + (N*K : ℕ)) = χR m)
    (pL : ∀ m, χL (m + (N*K : ℕ)) = χL m) : Front (N*K) where
  g m x := F.g (m / K) ((((m % K : ℤ) : ℝ) + x) / K)
  a m x := F.a (m / K) ((((m % K : ℤ) : ℝ) + x) / K)
  z m x := F.z (m / K) ((((m % K : ℤ) : ℝ) + x) / K)
  kR m := F.kR (m / K) + χR m
  kL m := F.kL (m / K) - χL m
  w := F.w
  N_pos := Nat.mul_pos F.N_pos K0
  smooth_g m := (F.smooth_g _).comp ((contDiff_const.add contDiff_id).div_const _)
  smooth_a m := (F.smooth_a _).comp ((contDiff_const.add contDiff_id).div_const _)
  smooth_z m := (F.smooth_z _).comp ((contDiff_const.add contDiff_id).div_const _)
  tangent m x hx := by
    have k0 : (0:ℝ) < K := by exact_mod_cast K0
    set c : ℝ := ((m % K : ℤ) : ℝ) with hc
    have mem := ρE_mem K0 m hx.1 hx.2
    rw [← hc] at mem
    obtain ⟨r, r0, e⟩ := F.tangent (m / K) _ mem
    refine ⟨r / K, div_pos r0 k0, ?_⟩
    have inner : HasDerivAt (fun x : ℝ => (c + x) / K) (1 / K) x :=
      ((hasDerivAt_id x).const_add c).div_const _
    have outer := (((F.smooth_g (m / K)).differentiable (by simp)) ((c + x) / K)).hasDerivAt
    have := outer.scomp x inner
    change deriv (F.g (m / K) ∘ fun x : ℝ => (c + x) / K) x = _
    rw [this.deriv, e, Complex.real_smul]
    push_cast; ring
  per_g m := by
    have K' : (K:ℤ) ≠ 0 := by have := K0; omega
    funext x
    rw [show (m + ((N*K : ℕ):ℤ)) / K = m / K + N by rw [Nat.cast_mul, Int.add_mul_ediv_right _ _ K'],
      show (m + ((N*K : ℕ):ℤ)) % K = m % K by rw [Nat.cast_mul, Int.add_mul_emod_self_right], F.per_g]
  per_a m x := by
    have K' : (K:ℤ) ≠ 0 := by have := K0; omega
    rw [show (m + ((N*K : ℕ):ℤ)) / K = m / K + N by rw [Nat.cast_mul, Int.add_mul_ediv_right _ _ K'],
      show (m + ((N*K : ℕ):ℤ)) % K = m % K by rw [Nat.cast_mul, Int.add_mul_emod_self_right], F.per_a]
  per_z m := by
    have K' : (K:ℤ) ≠ 0 := by have := K0; omega
    funext x
    rw [show (m + ((N*K : ℕ):ℤ)) / K = m / K + N by rw [Nat.cast_mul, Int.add_mul_ediv_right _ _ K'],
      show (m + ((N*K : ℕ):ℤ)) % K = m % K by rw [Nat.cast_mul, Int.add_mul_emod_self_right], F.per_z]
  per_kR m := by
    have K' : (K:ℤ) ≠ 0 := by have := K0; omega
    rw [pR, show (m + ((N*K : ℕ):ℤ)) / K = m / K + N by rw [Nat.cast_mul, Int.add_mul_ediv_right _ _ K'], F.per_kR]
    ring
  per_kL m := by
    have K' : (K:ℤ) ≠ 0 := by have := K0; omega
    rw [pL, show (m + ((N*K : ℕ):ℤ)) / K = m / K + N by rw [Nat.cast_mul, Int.add_mul_ediv_right _ _ K'], F.per_kL]
    ring
  join_g m := by
    have k0 : (K:ℝ) ≠ 0 := by positivity
    rcases next_cases K0 m with ⟨h, d, e⟩ | ⟨_, d, e⟩
    · rw [d, e, h]; push_cast; rw [sub_add_cancel, div_self k0, add_zero, zero_div]; exact F.join_g _
    · rw [d, e]; push_cast; rw [add_zero]
  join_a m := by
    have k0 : (K:ℝ) ≠ 0 := by positivity
    rcases next_cases K0 m with ⟨h, d, e⟩ | ⟨_, d, e⟩
    · rw [d, e, h]; push_cast; rw [sub_add_cancel, div_self k0, add_zero, zero_div]; exact F.join_a _
    · rw [d, e]; push_cast; rw [add_zero]

variable {χR χL : ℤ → ℤ} {pR : ∀ m, χR (m + (N*K : ℕ)) = χR m} {pL : ∀ m, χL (m + (N*K : ℕ)) = χL m}

/-- the amount added to a lift, as a function of the parameter -/
noncomputable def lam (χ : ℤ → ℤ) : ℝ → ℝ :=
  zig (fun m _ => (χ m : ℝ)) (fun m x => (1-x) * χ m + x * χ (m+1))

theorem lam_even (χ : ℤ → ℤ) (m : ℤ) {x : ℝ} (hx : x ∈ Icc (2*m:ℝ) (2*m+1)) : lam χ x = χ m := by
  unfold lam
  exact zig_even (E := fun m _ => (χ m : ℝ)) (O := fun m x => (1-x) * χ m + x * χ (m+1))
    (fun k => by simp) (fun k => by simp) m hx

theorem lam_odd (χ : ℤ → ℤ) (m : ℤ) {x : ℝ} (hx : x ∈ Icc (2*m+1:ℝ) (2*m+2)) :
    lam χ x = (1-(x - (2*m+1))) * χ m + (x - (2*m+1)) * χ (m+1) := by
  unfold lam
  exact zig_odd (E := fun m _ => (χ m : ℝ)) (O := fun m x => (1-x) * χ m + x * χ (m+1))
    (fun k => by simp) (fun k => by simp) m hx

include K0 in
/-- the new front is the old one, run through `ρ`; only the lifts change -/
theorem refine_eval (x : ℝ) :
    (F.refine' K0 χR χL pR pL).c x = F.c (F.ρ K x) ∧
    (F.refine' K0 χR χL pR pL).height0 x = F.height0 (F.ρ K x) ∧
    (F.refine' K0 χR χL pR pL).ang x = F.ang (F.ρ K x) ∧
    (F.refine' K0 χR χL pR pL).hR x = F.hR (F.ρ K x) + lam χR x ∧
    (F.refine' K0 χR χL pR pL).hL x = F.hL (F.ρ K x) + lam χL x := by
  set G := F.refine' K0 χR χL pR pL with hG
  have k0 : (0:ℝ) < K := by exact_mod_cast K0
  obtain ⟨n, hn⟩ := parity ⌊x⌋
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  rcases hn with h | h
  · have hx : x ∈ Icc (2*n:ℝ) (2*n+1) := by
      rw [h] at a b; push_cast at a b; exact ⟨a, b.le⟩
    set t : ℝ := x - 2*n with ht
    have t01 : t ∈ Icc (0:ℝ) 1 := ⟨by rw [ht]; linarith [hx.1], by rw [ht]; linarith [hx.2]⟩
    set s : ℝ := (((n % K : ℤ) : ℝ) + t) / K with hs
    have s01 : s ∈ Icc (0:ℝ) 1 := ρE_mem K0 n t01.1 t01.2
    set j := n / (K:ℤ) with hj
    have r : F.ρ K x = 2*(j:ℝ) + s := by rw [F.ρ_even K0 n hx]; rfl
    have mem : F.ρ K x ∈ Icc (2*j:ℝ) (2*j+1) := by rw [r]; exact ⟨by linarith [s01.1], by linarith [s01.2]⟩
    have s' : F.ρ K x - 2*j = s := by rw [r]; ring
    have ec : F.c (F.ρ K x) = F.g j s := by unfold c; rw [zig_even F.g_h1 F.g_h2 j mem, s']
    have ez : F.height0 (F.ρ K x) = F.z j s := by unfold height0; rw [zig_even F.z_h1 F.z_h2 j mem, s']
    have ea : F.ang (F.ρ K x) = F.a j s := by unfold ang; rw [zig_even F.a_h1 F.a_h2 j mem, s']
    have el : ∀ (σ : ℝ) (k : ℤ → ℤ), F.lift σ k (F.ρ K x) = σ * (F.a j s + k j) := fun σ k => by
      unfold lift; rw [zig_even (F.l_h1 σ k) (F.l_h2 σ k) j mem, s']; rfl
    have gc : G.c x = F.g j s := by unfold c; rw [zig_even G.g_h1 G.g_h2 n hx]; rfl
    have gz : G.height0 x = F.z j s := by unfold height0; rw [zig_even G.z_h1 G.z_h2 n hx]; rfl
    have ga : G.ang x = F.a j s := by unfold ang; rw [zig_even G.a_h1 G.a_h2 n hx]; rfl
    have gl : ∀ (σ : ℝ) (k : ℤ → ℤ), G.lift σ k x = σ * (F.a j s + k n) := fun σ k => by
      unfold lift; rw [zig_even (G.l_h1 σ k) (G.l_h2 σ k) n hx]; rfl
    refine ⟨gc.trans ec.symm, gz.trans ez.symm, ga.trans ea.symm, ?_, ?_⟩
    · unfold hR
      rw [el, gl, lam_even χR n hx]
      rw [show G.kR n = F.kR j + χR n from rfl]; push_cast; ring
    · unfold hL
      rw [el, gl, lam_even χL n hx]
      rw [show G.kL n = F.kL j - χL n from rfl]; push_cast; ring
  · have hx : x ∈ Icc (2*n+1:ℝ) (2*n+2) := by
      rw [h] at a b; push_cast at a b; exact ⟨a, by linarith⟩
    set t : ℝ := x - (2*n+1) with ht
    set j := n / (K:ℤ) with hj
    have gc : G.c x = G.g n 1 := by unfold c; rw [zig_odd G.g_h1 G.g_h2 n hx]; rfl
    have gz : G.height0 x = (1-t) * G.z n 1 + t * G.z (n+1) 0 := by
      unfold height0; rw [zig_odd G.z_h1 G.z_h2 n hx]; rfl
    have ga : G.ang x = G.a n 1 := by unfold ang; rw [zig_odd G.a_h1 G.a_h2 n hx]; rfl
    have gl : ∀ (σ : ℝ) (k : ℤ → ℤ), G.lift σ k x = σ * (G.a n 1 + ((1-t) * k n + t * k (n+1))) :=
      fun σ k => by unfold lift; rw [zig_odd (G.l_h1 σ k) (G.l_h2 σ k) n hx]; rfl
    have lr := lam_odd χR n hx
    have ll := lam_odd χL n hx
    rw [← ht] at lr ll
    have r : F.ρ K x = F.ρO K n t := F.ρ_oddc K0 n hx
    unfold hR hL
    rcases next_cases K0 n with ⟨h', d, e⟩ | ⟨h', d, e⟩
    · have r' : F.ρ K x = 2*(j:ℝ) + 1 + t := by rw [r]; unfold ρO; rw [if_pos h']
      have t01 : t ∈ Icc (0:ℝ) 1 := ⟨by rw [ht]; linarith [hx.1], by rw [ht]; linarith [hx.2]⟩
      have mem : F.ρ K x ∈ Icc (2*j+1:ℝ) (2*j+2) := by
        rw [r']; exact ⟨by linarith [t01.1], by linarith [t01.2]⟩
      have s' : F.ρ K x - (2*j+1) = t := by rw [r']; ring
      have one : (((n % K : ℤ) : ℝ) + 1) / K = 1 := by
        rw [h']; push_cast; rw [sub_add_cancel, div_self k0.ne']
      have zero : ((((n+1) % K : ℤ) : ℝ) + 0) / K = 0 := by rw [e]; simp
      have G1g : G.g n 1 = F.g j 1 := by change F.g j _ = _; rw [one]
      have G1z : G.z n 1 = F.z j 1 := by change F.z j _ = _; rw [one]
      have G1a : G.a n 1 = F.a j 1 := by change F.a j _ = _; rw [one]
      have G0z : G.z (n+1) 0 = F.z (j+1) 0 := by change F.z ((n+1)/K) _ = _; rw [zero, d]
      have ec : F.c (F.ρ K x) = F.g j 1 := by unfold c; rw [zig_odd F.g_h1 F.g_h2 j mem]; rfl
      have ez : F.height0 (F.ρ K x) = (1-t) * F.z j 1 + t * F.z (j+1) 0 := by
        unfold height0; rw [zig_odd F.z_h1 F.z_h2 j mem, s']; rfl
      have ea : F.ang (F.ρ K x) = F.a j 1 := by unfold ang; rw [zig_odd F.a_h1 F.a_h2 j mem]; rfl
      have el : ∀ (σ : ℝ) (k : ℤ → ℤ), F.lift σ k (F.ρ K x) = σ * (F.a j 1 + ((1-t) * k j + t * k (j+1))) :=
        fun σ k => by unfold lift; rw [zig_odd (F.l_h1 σ k) (F.l_h2 σ k) j mem, s']; rfl
      have d' : (n+1) / (K:ℤ) = j + 1 := d
      have kR1 : G.kR (n+1) = F.kR (j+1) + χR (n+1) := by change F.kR ((n+1)/K) + _ = _; rw [d']
      have kL1 : G.kL (n+1) = F.kL (j+1) - χL (n+1) := by change F.kL ((n+1)/K) - _ = _; rw [d']
      refine ⟨by rw [gc, ec, G1g], by rw [gz, ez, G1z, G0z], by rw [ga, ea, G1a], ?_, ?_⟩
      · rw [el, gl, lr, G1a, kR1, show G.kR n = F.kR j + χR n from rfl]; push_cast; ring
      · rw [el, gl, ll, G1a, kL1, show G.kL n = F.kL j - χL n from rfl]; push_cast; ring
    · set s : ℝ := (((n % K : ℤ) : ℝ) + 1) / K with hs
      have s01 : s ∈ Icc (0:ℝ) 1 := ρE_mem K0 n zero_le_one le_rfl
      have r' : F.ρ K x = 2*(j:ℝ) + s := by rw [r]; unfold ρO; rw [if_neg h']
      have mem : F.ρ K x ∈ Icc (2*j:ℝ) (2*j+1) := by
        rw [r']; exact ⟨by linarith [s01.1], by linarith [s01.2]⟩
      have s' : F.ρ K x - 2*j = s := by rw [r']; ring
      have next : ((((n+1) % K : ℤ) : ℝ) + 0) / K = s := by rw [e, hs, add_zero]; push_cast; rfl
      have G1g : G.g n 1 = F.g j s := rfl
      have G1z : G.z n 1 = F.z j s := rfl
      have G1a : G.a n 1 = F.a j s := rfl
      have G0z : G.z (n+1) 0 = F.z j s := by change F.z ((n+1)/K) _ = _; rw [next, d]
      have ec : F.c (F.ρ K x) = F.g j s := by unfold c; rw [zig_even F.g_h1 F.g_h2 j mem, s']
      have ez : F.height0 (F.ρ K x) = F.z j s := by unfold height0; rw [zig_even F.z_h1 F.z_h2 j mem, s']
      have ea : F.ang (F.ρ K x) = F.a j s := by unfold ang; rw [zig_even F.a_h1 F.a_h2 j mem, s']
      have el : ∀ (σ : ℝ) (k : ℤ → ℤ), F.lift σ k (F.ρ K x) = σ * (F.a j s + k j) := fun σ k => by
        unfold lift; rw [zig_even (F.l_h1 σ k) (F.l_h2 σ k) j mem, s']; rfl
      have d' : (n+1) / (K:ℤ) = j := d
      have kR1 : G.kR (n+1) = F.kR j + χR (n+1) := by change F.kR ((n+1)/K) + _ = _; rw [d']
      have kL1 : G.kL (n+1) = F.kL j - χL (n+1) := by change F.kL ((n+1)/K) - _ = _; rw [d']
      refine ⟨by rw [gc, ec, G1g], by rw [gz, ez, G1z, G0z]; ring, by rw [ga, ea, G1a], ?_, ?_⟩
      · rw [el, gl, lr, G1a, kR1, show G.kR n = F.kR j + χR n from rfl]; push_cast; ring
      · rw [el, gl, ll, G1a, kL1, show G.kL n = F.kL j - χL n from rfl]; push_cast; ring

/-! ### The bound with wrong crossings -/

section Bound

/-- `x` is the parameter of the point `w` (piece `w.1`, at `w.2`), up to a period -/
def AtW (_F : Front N) (W : Finset (ℤ × ℝ)) (x : ℝ) : Prop := ∃ w ∈ W, ∃ q : ℤ, x = 2 * ((w.1 + q * N : ℤ) : ℝ) + w.2

open Classical in
/-- At the double point `x`, `y` the lift `h` is in the right order, or `W` says which of the two is the upper one
that has to be raised, and raising it by 1 puts the order right. -/
def Ok (W : Finset (ℤ × ℝ)) (h : ℝ → ℝ) (x y : ℝ) : Prop :=
  (0 < (F.height0 x - F.height0 y) * (h x - h y) ∧ ¬F.AtW W x ∧ ¬F.AtW W y) ∨
  (F.AtW W x ∧ ¬F.AtW W y ∧ F.height0 y < F.height0 x ∧ h y < h x + 1) ∨
  (F.AtW W y ∧ ¬F.AtW W x ∧ F.height0 x < F.height0 y ∧ h x < h y + 1)

theorem Ok.fix {W : Finset (ℤ × ℝ)} {h : ℝ → ℝ} {x y lx ly : ℝ} (o : F.Ok W h x y)
    (ex : (F.AtW W x → lx = 1) ∧ (¬F.AtW W x → lx = 0)) (ey : (F.AtW W y → ly = 1) ∧ (¬F.AtW W y → ly = 0)) :
    0 < (F.height0 x - F.height0 y) * (h x + lx - (h y + ly)) := by
  rcases o with ⟨p, a, b⟩ | ⟨a, b, z, l⟩ | ⟨a, b, z, l⟩
  · rw [ex.2 a, ey.2 b, add_zero, add_zero]; exact p
  · rw [ex.1 a, ey.2 b, add_zero]; exact mul_pos (by linarith) (by linarith)
  · rw [ex.2 b, ey.1 a, add_zero]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem Same_shift (m : ℤ) (x y : ℝ) (s : F.Same (x + m * (2*N : ℕ)) y) : F.Same x y := by
  obtain ⟨k, h | ⟨j, hx, hy⟩⟩ := s
  · exact ⟨k - m, Or.inl (by push_cast at h ⊢; linarith)⟩
  · refine ⟨k - m, Or.inr ⟨j - m * N, ?_, ?_⟩⟩
    · have e : (2*((j - m * N : ℤ) : ℝ)) = 2 * (j:ℝ) - m * (2*N : ℕ) := by push_cast; ring
      rw [e]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · have e : (2*((j - m * N : ℤ) : ℝ)) = 2 * (j:ℝ) - m * (2*N : ℕ) := by push_cast; ring
      have e' : y + ((k - m : ℤ) : ℝ) * (2*N : ℕ) = y + (k:ℝ) * (2*N : ℕ) - m * (2*N : ℕ) := by
        push_cast; ring
      rw [e, e']; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

end Bound

/-- the indicator of the parts to be raised -/
noncomputable def chi (N K : ℕ) (W : Finset (ℤ × ℝ)) (m : ℤ) : ℤ := by
  classical
  exact if ∃ w ∈ W, block ((N*K : ℕ)) (K * w.1 + ⌊(K:ℝ) * w.2⌋) m = 1 then 1 else 0

theorem chi_per (N K : ℕ) (W : Finset (ℤ × ℝ)) (m : ℤ) : chi N K W (m + (N*K : ℕ)) = chi N K W m := by
  unfold chi
  simp only [block_per]

theorem chi_01 (N K : ℕ) (W : Finset (ℤ × ℝ)) (m : ℤ) : chi N K W m = 0 ∨ chi N K W m = 1 := by
  unfold chi; split <;> simp

theorem chi_jumps (N K : ℕ) (W : Finset (ℤ × ℝ)) (h : 4 ≤ N * K) :
    ∑ m ∈ Finset.range (N*K), |chi N K W (m+1) - chi N K W m| ≤ 2 * W.card := by
  classical
  set b : ℤ × ℝ → ℤ := fun w => K * w.1 + ⌊(K:ℝ) * w.2⌋ with hb
  have pt : ∀ m : ℤ, |chi N K W (m+1) - chi N K W m|
      ≤ ∑ w ∈ W, |block ((N*K : ℕ)) (b w) (m+1) - block ((N*K : ℕ)) (b w) m| := by
    intro m
    have b01 : ∀ w u, block ((N*K : ℕ)) (b w) u = 0 ∨ block ((N*K : ℕ)) (b w) u = 1 := fun w u => by
      unfold block; split <;> simp
    have key : ∀ u u' : ℤ, chi N K W u = 1 → chi N K W u' = 0 →
        1 ≤ ∑ w ∈ W, |block ((N*K : ℕ)) (b w) u - block ((N*K : ℕ)) (b w) u'| := by
      intro u u' a c
      have p : ∃ w ∈ W, block ((N*K : ℕ)) (K * w.1 + ⌊(K:ℝ) * w.2⌋) u = 1 := by
        by_contra h
        unfold chi at a; rw [if_neg h] at a; exact zero_ne_one a
      have q : ¬∃ w ∈ W, block ((N*K : ℕ)) (K * w.1 + ⌊(K:ℝ) * w.2⌋) u' = 1 := by
        intro h
        unfold chi at c; rw [if_pos h] at c; exact one_ne_zero c
      obtain ⟨w, hw, e⟩ := p
      have z : block ((N*K : ℕ)) (b w) u' = 0 := by
        rcases b01 w u' with h | h
        · exact h
        · exact absurd ⟨w, hw, h⟩ q
      have one : |block ((N*K : ℕ)) (b w) u - block ((N*K : ℕ)) (b w) u'| = 1 := by
        rw [show block ((N*K : ℕ)) (b w) u = 1 from e, z]; rfl
      rw [← one]
      exact Finset.single_le_sum (f := fun w => |block ((N*K : ℕ)) (b w) u - block ((N*K : ℕ)) (b w) u'|)
        (fun _ _ => abs_nonneg _) hw
    have s0 : 0 ≤ ∑ w ∈ W, |block ((N*K : ℕ)) (b w) (m+1) - block ((N*K : ℕ)) (b w) m| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases chi_01 N K W (m+1) with h1 | h1 <;> rcases chi_01 N K W m with h2 | h2
    · rw [h1, h2]; simpa using s0
    · have := key m (m+1) h2 h1
      rw [h1, h2]
      simpa [abs_sub_comm] using this
    · have := key (m+1) m h1 h2
      rw [h1, h2]; simpa using this
    · rw [h1, h2]; simpa using s0
  refine (Finset.sum_le_sum fun (m : ℕ) _ => pt m).trans (le_of_eq ?_)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun w _ => sum_block (N*K) h (b w), Finset.sum_const, nsmul_eq_mul,
    mul_comm]

theorem sum_blocks (N K : ℕ) (f : ℕ → ℤ) :
    ∑ m ∈ Finset.range (N*K), f m = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range K, f (j*K + i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun j => ∑ i ∈ Finset.range K, f (j*K + i)), ← ih,
      show (N+1)*K = N*K + K by ring, Finset.sum_range_add]

theorem sum_div (N K : ℕ) (K0 : 0 < K) (k : ℤ → ℤ) :
    ∑ m ∈ Finset.range (N*K), |k (((m:ℤ)+1) / K) - k ((m:ℤ) / K)| = ∑ j ∈ Finset.range N, |k (j+1) - k j| := by
  rw [sum_blocks]
  refine Finset.sum_congr rfl fun j _ => ?_
  have K' : (0:ℤ) < K := by exact_mod_cast K0
  have d : ∀ i : ℕ, i < K → (((j*K + i : ℕ) : ℤ)) / K = j := fun i hi => by
    push_cast
    rw [add_comm, Int.add_mul_ediv_right _ _ K'.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  have last : (((j*K + (K-1) : ℕ) : ℤ) + 1) / K = j + 1 := by
    have : (((j*K + (K-1) : ℕ) : ℤ) + 1) = ((j:ℤ)+1) * K := by
      push_cast [Nat.cast_sub (show 1 ≤ K by omega)]; ring
    rw [this, Int.mul_ediv_cancel _ K'.ne']
  rw [Finset.sum_eq_single (K-1)]
  · rw [last, d (K-1) (by omega)]
  · intro i hi ne
    have hi' := Finset.mem_range.1 hi
    have e : (((j*K + i : ℕ) : ℤ) + 1) = ((j*K + (i+1) : ℕ) : ℤ) := by push_cast; ring
    rw [e, d (i+1) (by omega), d i hi', sub_self, abs_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega : K - 1 < K)) h

/-- **The front bound with wrong crossings**: every point of `WR` or `WL` costs 1. -/
theorem front_bound_lift (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) {e1 e2 v : E3}
    (Fr : Frame e1 e2 v) (F : Front N) (L : Link)
    (hL : HasType L (fun _ : Fin 1 => ((2*N : ℕ) : ℝ)) fun _ => F.curve e1 e2 v)
    (WR WL : Finset (ℤ × ℝ)) (inner : ∀ w ∈ WR ∪ WL, 0 < w.2 ∧ w.2 < 1)
    (iso : ∀ w ∈ WR ∪ WL, ∃ η > (0:ℝ), ∀ x y, |x - (2 * (w.1:ℝ) + w.2)| < η → F.c x = F.c y →
      ¬F.Same x y → x = 2 * (w.1:ℝ) + w.2)
    (sep : ∀ x y, F.c x = F.c y → F.Same x y ∨ (F.Ok WR F.hR x y ∧ F.Ok WL F.hL x y)) :
    (L.arcIndex : ℝ) ≤ (1/2) * ∑ j ∈ Finset.range N,
      (|(F.kR (j+1) : ℝ) - F.kR j| + |(F.kL (j+1) : ℝ) - F.kL j|) + WR.card + WL.card := by
  choose! η η0 hη using iso
  -- cut fine enough
  have fine : ∀ᶠ K : ℕ in Filter.atTop, 4 ≤ K ∧ ∀ w ∈ WR ∪ WL,
      4 < (K:ℝ) * η w ∧ 3 < (K:ℝ) * w.2 ∧ 3 < (K:ℝ) * (1 - w.2) := by
    refine (Filter.eventually_ge_atTop 4).and ((Finset.eventually_all (WR ∪ WL)).2 fun w hw => ?_)
    have big : ∀ c : ℝ, 0 < c → ∀ b : ℝ, ∀ᶠ K : ℕ in Filter.atTop, b < (K:ℝ) * c := fun c c0 b =>
      (tendsto_natCast_atTop_atTop.atTop_mul_const c0).eventually_gt_atTop b
    exact (big _ (η0 w hw) 4).and ((big _ (inner w hw).1 3).and (big _ (sub_pos.2 (inner w hw).2) 3))
  obtain ⟨K, K4, hK⟩ := fine.exists
  have K0 : 0 < K := by omega
  have k0 : (0:ℝ) < K := by exact_mod_cast K0
  have N0 := F.N_pos
  set G := F.refine' K0 (chi N K WR) (fun m => chi N K WL m) (chi_per N K WR) (chi_per N K WL) with hG
  -- what the added function is
  have added : ∀ W : Finset (ℤ × ℝ), W ⊆ WR ∪ WL → ∀ x y : ℝ, F.c (F.ρ K x) = F.c (F.ρ K y) →
      ¬F.Same (F.ρ K x) (F.ρ K y) →
      (F.AtW W (F.ρ K x) → lam (chi N K W) x = 1) ∧ (¬F.AtW W (F.ρ K x) → lam (chi N K W) x = 0) := by
    intro W sub x y ec ns
    -- where the indicator is 1
    have one : ∀ m : ℤ, chi N K W m = 1 → ∃ w ∈ W, ∃ q d : ℤ, -1 ≤ d ∧ d ≤ 1 ∧
        m / K = w.1 + q * N ∧ m % K = ⌊(K:ℝ) * w.2⌋ + d := by
      intro m h
      have p : ∃ w ∈ W, block ((N*K : ℕ)) (K * w.1 + ⌊(K:ℝ) * w.2⌋) m = 1 := by
        by_contra h'
        unfold chi at h; rw [if_neg h'] at h; exact zero_ne_one h
      obtain ⟨w, hw, b⟩ := p
      unfold block at b
      have lt : (m - (K * w.1 + ⌊(K:ℝ) * w.2⌋) + 1) % ((N*K : ℕ) : ℤ) < 3 := by
        by_contra h'
        rw [if_neg h'] at b; exact zero_ne_one b
      set i := ⌊(K:ℝ) * w.2⌋ with hi
      have hw' := hK w (sub hw)
      have i3 : 3 ≤ i := Int.le_floor.2 (by push_cast; linarith [hw'.2.1])
      have iK : i + 3 < K := by
        have a : (i:ℝ) ≤ (K:ℝ) * w.2 := Int.floor_le _
        have c : (i:ℝ) + 3 < K := by linarith [hw'.2.2, show (K:ℝ) * (1 - w.2) = K - K * w.2 by ring]
        exact_mod_cast c
      set M : ℤ := ((N*K : ℕ) : ℤ) with hM
      have M0 : 0 < M := by rw [hM]; exact_mod_cast Nat.mul_pos N0 K0
      set r := (m - (K * w.1 + i) + 1) % M with hr
      have r0 : 0 ≤ r := Int.emod_nonneg _ M0.ne'
      set q := (m - (K * w.1 + i) + 1) / M with hq
      have e : m = K * (w.1 + q * N) + (i + (r - 1)) := by
        have := Int.mul_ediv_add_emod (m - (K * w.1 + i) + 1) M
        rw [← hq, ← hr] at this
        have c : M * q = K * (q * N) := by rw [hM]; push_cast; ring
        rw [mul_add]; omega
      have K' : (0:ℤ) < K := by exact_mod_cast K0
      have u := (Int.ediv_emod_unique K' (a := m) (r := i + (r - 1)) (q := w.1 + q * N)).2
        ⟨by rw [add_comm]; exact e.symm, by omega, by omega⟩
      exact ⟨w, hw, q, r - 1, by omega, by omega, u.1, u.2⟩
    have zero_or : ∀ m : ℤ, chi N K W m ≠ 0 → chi N K W m = 1 := fun m h => (chi_01 N K W m).resolve_left h
    constructor
    · rintro ⟨w, hw, q, e⟩
      have hw' := hK w (sub hw)
      have w01 := inner w (sub hw)
      set i := ⌊(K:ℝ) * w.2⌋ with hi
      set J : ℤ := w.1 + q * N with hJ
      have i1 : (i:ℝ) ≤ (K:ℝ) * w.2 := Int.floor_le _
      have i2 : (K:ℝ) * w.2 < i + 1 := Int.lt_floor_add_one _
      have i3 : 3 ≤ i := Int.le_floor.2 (by push_cast; linarith [hw'.2.1])
      have iK : i + 3 < K := by
        have c : (i:ℝ) + 3 < K := by linarith [hw'.2.2, show (K:ℝ) * (1 - w.2) = K - K * w.2 by ring]
        exact_mod_cast c
      have at_i : ∀ m : ℤ, m / K = J → i - 1 ≤ m % K → m % K ≤ i + 1 → chi N K W m = 1 := by
        intro m a b c
        have : ∃ w' ∈ W, block ((N*K : ℕ)) (K * w'.1 + ⌊(K:ℝ) * w'.2⌋) m = 1 := by
          refine ⟨w, hw, ?_⟩
          unfold block
          rw [← hi]
          have d := Int.mul_ediv_add_emod m K
          rw [a, hJ, mul_add] at d
          have e' : m - (K * w.1 + i) + 1 = (m % K - i + 1) + ((N*K : ℕ) : ℤ) * q := by
            have c' : ((N*K : ℕ) : ℤ) * q = K * (q * N) := by push_cast; ring
            omega
          have lt : (4:ℤ) ≤ ((N*K : ℕ) : ℤ) := by
            have : K ≤ N * K := Nat.le_mul_of_pos_left K N0
            exact_mod_cast le_trans K4 this
          rw [e', Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), if_pos (by omega)]
        unfold chi
        rw [if_pos this]
      -- the piece that the point is in
      have piece : ∀ (j : ℤ) (s : ℝ), 0 ≤ s → s ≤ 1 → 2 * (j:ℝ) + s = 2 * (J:ℝ) + w.2 → j = J := by
        intro j s s0 s1 h
        have a : (2:ℝ) * ((j:ℝ) - J) < 1 := by linarith [w01.2]
        have b : -1 < (2:ℝ) * ((j:ℝ) - J) := by linarith [w01.1]
        have a' : 2 * (j - J) < 1 := by exact_mod_cast a
        have b' : -1 < 2 * (j - J) := by exact_mod_cast b
        omega
      obtain ⟨n, hn⟩ := parity ⌊x⌋
      have a := Int.floor_le x
      have b := Int.lt_floor_add_one x
      have idx := index_range (K := K) n K0
      rcases hn with h | h
      · have hx : x ∈ Icc (2*n:ℝ) (2*n+1) := by
          rw [h] at a b; push_cast at a b; exact ⟨a, b.le⟩
        rw [F.ρ_even K0 n hx] at e
        unfold ρE at e
        have t0 : 0 ≤ x - 2*n := by linarith [hx.1]
        have t1 : x - 2*n ≤ 1 := by linarith [hx.2]
        have m01 := ρE_mem K0 n t0 t1
        have jj := piece _ _ m01.1 m01.2 e
        rw [jj] at e
        have s : ((n % K : ℤ) : ℝ) + (x - 2*n) = K * w.2 := by
          have := add_left_cancel e
          rw [div_eq_iff k0.ne'] at this
          rw [this, mul_comm]
        have lo : i - 1 ≤ n % K := by
          have : (i:ℝ) - 1 ≤ ((n % K : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        have hi' : n % K ≤ i := by
          have : ((n % K : ℤ) : ℝ) < i + 1 := by linarith
          have : n % K < i + 1 := by exact_mod_cast this
          omega
        rw [lam_even _ n hx, at_i n jj lo (by omega), Int.cast_one]
      · have hx : x ∈ Icc (2*n+1:ℝ) (2*n+2) := by
          rw [h] at a b; push_cast at a b; exact ⟨a, by linarith⟩
        rw [F.ρ_oddc K0 n hx] at e
        unfold ρO at e
        rcases next_cases K0 n with ⟨h', d, r⟩ | ⟨h', d, r⟩
        · exfalso
          rw [if_pos h'] at e
          have t0 : 0 ≤ x - (2*n+1) := by linarith [hx.1]
          have t1 : x - (2*n+1) ≤ 1 := by linarith [hx.2]
          have l : (2:ℝ) * (((n / K : ℤ) : ℝ) - J) < 0 := by linarith [w01.2]
          have u : -2 < (2:ℝ) * (((n / K : ℤ) : ℝ) - J) := by linarith [w01.1]
          have l' : 2 * (n / K - J) < 0 := by exact_mod_cast l
          have u' : -2 < 2 * (n / K - J) := by exact_mod_cast u
          omega
        · rw [if_neg h'] at e
          have m01 := ρE_mem K0 n zero_le_one le_rfl
          have jj := piece _ _ m01.1 m01.2 e
          rw [jj] at e
          have s : ((n % K : ℤ) : ℝ) + 1 = K * w.2 := by
            have := add_left_cancel e
            rw [div_eq_iff k0.ne'] at this
            rw [this, mul_comm]
          have eq : n % K + 1 = i := by
            have c : ((n % K + 1 : ℤ) : ℝ) = K * w.2 := by push_cast; exact s
            rw [hi, ← c, Int.floor_intCast]
          rw [lam_odd _ n hx, at_i n jj (by omega) (by omega),
            at_i (n+1) (d.trans jj) (by rw [r]; omega) (by rw [r]; omega), Int.cast_one]
          ring
    · intro na
      by_contra nz
      apply na
      -- some part next to `x` is raised
      have near : ∀ (m : ℤ) (t : ℝ), 0 ≤ t → t ≤ 1 → chi N K W m ≠ 0 → F.ρ K x = F.ρE K m t →
          F.AtW W (F.ρ K x) := by
        intro m t t0 t1 h e
        obtain ⟨w, hw, q, d, d1, d2, md, mm⟩ := one m (zero_or m h)
        have hw' := hK w (sub hw)
        set i := ⌊(K:ℝ) * w.2⌋ with hi
        have i1 : (i:ℝ) ≤ (K:ℝ) * w.2 := Int.floor_le _
        have i2 : (K:ℝ) * w.2 < i + 1 := Int.lt_floor_add_one _
        set X := F.ρ K x - ((q * (2*N : ℕ) : ℤ) : ℝ) with hX
        have dist : |X - (2 * (w.1:ℝ) + w.2)| < η w := by
          have val : X - (2 * (w.1:ℝ) + w.2) = ((i:ℝ) + d + t - K * w.2) / K := by
            rw [hX, e]; unfold ρE; rw [md, mm]; push_cast
            field_simp; ring
          have d1' : (-1:ℝ) ≤ d := by exact_mod_cast d1
          have d2' : (d:ℝ) ≤ 1 := by exact_mod_cast d2
          rw [val, abs_div, abs_of_pos k0, div_lt_iff₀ k0, mul_comm (η w)]
          refine lt_of_le_of_lt ?_ hw'.1
          rw [abs_le]; constructor <;> linarith
        have shift : F.ρ K x = X + ((q:ℤ) : ℝ) * (2*N : ℕ) := by rw [hX]; push_cast; ring
        have per : F.c X = F.c (F.ρ K x) := by
          rw [shift]; exact (F.c_per.int_mul q X).symm
        have ns' : ¬F.Same X (F.ρ K y) := fun s => ns (by
          refine F.Same_shift (-q) _ _ ?_
          have : F.ρ K x + ((-q : ℤ) : ℝ) * (2*N : ℕ) = X := by rw [shift]; push_cast; ring
          rwa [this])
        have := hη w (sub hw) X (F.ρ K y) dist (per.trans ec) ns'
        refine ⟨w, hw, q, ?_⟩
        rw [shift, this]; push_cast; ring
      have joint : ∀ m : ℤ, m % K = K - 1 → chi N K W m = 0 := by
        intro m h
        by_contra c
        obtain ⟨w, hw, q, d, d1, d2, -, mm⟩ := one m (zero_or m c)
        have hw' := hK w (sub hw)
        have a : (⌊(K:ℝ) * w.2⌋ : ℝ) ≤ (K:ℝ) * w.2 := Int.floor_le _
        have c' : (⌊(K:ℝ) * w.2⌋ : ℝ) + 3 < K := by
          linarith [hw'.2.2, show (K:ℝ) * (1 - w.2) = K - K * w.2 by ring]
        have : ⌊(K:ℝ) * w.2⌋ + 3 < K := by exact_mod_cast c'
        omega
      have start : ∀ m : ℤ, m % K = 0 → chi N K W m = 0 := by
        intro m h
        by_contra c
        obtain ⟨w, hw, q, d, d1, d2, -, mm⟩ := one m (zero_or m c)
        have hw' := hK w (sub hw)
        have : 3 ≤ ⌊(K:ℝ) * w.2⌋ := Int.le_floor.2 (by push_cast; linarith [hw'.2.1])
        omega
      obtain ⟨n, hn⟩ := parity ⌊x⌋
      have a := Int.floor_le x
      have b := Int.lt_floor_add_one x
      rcases hn with h | h
      · have hx : x ∈ Icc (2*n:ℝ) (2*n+1) := by
          rw [h] at a b; push_cast at a b; exact ⟨a, b.le⟩
        rw [lam_even _ n hx] at nz
        exact near n (x - 2*n) (by linarith [hx.1]) (by linarith [hx.2]) (by exact_mod_cast nz)
          (F.ρ_even K0 n hx)
      · have hx : x ∈ Icc (2*n+1:ℝ) (2*n+2) := by
          rw [h] at a b; push_cast at a b; exact ⟨a, by linarith⟩
        rw [lam_odd _ n hx] at nz
        have r := F.ρ_oddc K0 n hx
        unfold ρO at r
        rcases next_cases K0 n with ⟨h', d, e⟩ | ⟨h', d, e⟩
        · rw [joint n h', start (n+1) e] at nz; simp at nz
        · rw [if_neg h'] at r
          have r1 : F.ρ K x = F.ρE K n 1 := r
          have r2 : F.ρ K x = F.ρE K (n+1) 0 := r1.trans ((F.ρ_h1 K0 n).trans
            ((show F.ρO K n 0 = F.ρO K n 1 by unfold ρO; rw [if_neg h', if_neg h']).trans (F.ρ_h2 K0 n)))
          by_cases c : chi N K W n = 0
          · refine near (n+1) 0 le_rfl zero_le_one (fun c' => nz ?_) r2
            rw [c, c']; simp
          · exact near n 1 zero_le_one le_rfl c r1
  -- the type of the new curve
  have curve : ∀ x, G.curve e1 e2 v x = F.curve e1 e2 v (F.ρ K x) := fun x => by
    obtain ⟨a, b, -⟩ := F.refine_eval K0 (pR := chi_per N K WR) (pL := chi_per N K WL) x
    unfold curve
    rw [hG, a, b]
  have typ : HasType L (fun _ : Fin 1 => ((2*(N*K) : ℕ) : ℝ)) fun _ => G.curve e1 e2 v := by
    obtain ⟨L', eq, e, h⟩ := hL
    refine ⟨L', eq, e, fun i => ?_⟩
    obtain ⟨τ, c, m, p, g⟩ := h i
    refine ⟨fun x => τ (F.ρ K x), c.comp (F.ρ_cont K0), m.comp (F.ρ_mono K0), fun x => ?_, fun x => ?_⟩
    · have : ((2*(N*K) : ℕ) : ℝ) = 2 * ((N*K : ℕ) : ℝ) := by push_cast; ring
      change τ (F.ρ K (x + _)) = _
      rw [this, F.ρ_per K0, p]
    · exact (curve x).trans (g _)
  have main := G.front_bound IE DP Fr L typ (fun x y ec => ?_)
  · refine main.trans ?_
    have sum : ∀ (k : ℤ → ℤ) (W : Finset (ℤ × ℝ)) (sg : ℤ), (sg = 1 ∨ sg = -1) →
        ∑ m ∈ Finset.range (N*K), |(((k (((m:ℤ)+1) / K) + sg * chi N K W ((m:ℤ)+1) : ℤ)) : ℝ)
            - ((k ((m:ℤ) / K) + sg * chi N K W m : ℤ) : ℝ)|
          ≤ ∑ j ∈ Finset.range N, |(k (j+1) : ℝ) - k j| + 2 * W.card := by
      intro k W sg hsg
      have four : 4 ≤ N * K := le_trans K4 (Nat.le_mul_of_pos_left K N0)
      have h : ∑ m ∈ Finset.range (N*K), |(k (((m:ℤ)+1) / K) + sg * chi N K W ((m:ℤ)+1))
            - (k ((m:ℤ) / K) + sg * chi N K W m)|
          ≤ ∑ j ∈ Finset.range N, |k (j+1) - k j| + 2 * W.card := by
        rw [← sum_div N K K0 k]
        refine le_trans (Finset.sum_le_sum fun m _ => ?_)
          (le_trans (le_of_eq Finset.sum_add_distrib) (add_le_add le_rfl (chi_jumps N K W four)))
        have t := abs_add_le (k (((m:ℤ)+1) / K) - k ((m:ℤ) / K))
          (sg * (chi N K W ((m:ℤ)+1) - chi N K W m))
        have s : |sg| = 1 := by rcases hsg with h | h <;> rw [h] <;> rfl
        rw [abs_mul, s, one_mul] at t
        refine le_trans (le_of_eq (congrArg _ ?_)) t
        ring
      exact_mod_cast h
    have r := sum F.kR WR 1 (Or.inl rfl)
    have l := sum F.kL WL (-1) (Or.inr rfl)
    have eR : ∀ m : ℤ, G.kR m = F.kR (m / K) + 1 * chi N K WR m := fun m => by rw [one_mul]; rfl
    have eL : ∀ m : ℤ, G.kL m = F.kL (m / K) + (-1) * chi N K WL m := fun m => by rw [neg_one_mul]; rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [eR, eL]
    linarith
  · obtain ⟨c1, z1, -, hr1, hl1⟩ := F.refine_eval K0 (pR := chi_per N K WR) (pL := chi_per N K WL) x
    obtain ⟨c2, z2, -, hr2, hl2⟩ := F.refine_eval K0 (pR := chi_per N K WR) (pL := chi_per N K WL) y
    rw [← hG] at c1 z1 hr1 hl1 c2 z2 hr2 hl2
    rw [c1, c2] at ec
    have mk : F.Same (F.ρ K x) (F.ρ K y) → G.Same x y ∨
        (0 < (G.height0 x - G.height0 y) * (G.hR x - G.hR y) ∧
          0 < (G.height0 x - G.height0 y) * (G.hL x - G.hL y)) := by
      rintro ⟨m, h | ⟨j, hx, hy⟩⟩
      · left
        have py : F.ρ K (y + m * (2*(N*K) : ℕ)) = F.ρ K y + m * (2*N : ℕ) := by
          have p : Function.Periodic (fun x => F.ρ K x - x / K) (2 * ((N*K : ℕ) : ℝ)) := fun x => by
            simp only
            rw [F.ρ_per K0]; push_cast; field_simp; ring
          have := p.int_mul m y
          have e : (m:ℝ) * (2 * ((N*K : ℕ) : ℝ)) = m * (2*(N*K) : ℕ) := by push_cast; ring
          rw [e] at this
          have e' : (y + m * (2*(N*K) : ℕ)) / (K:ℝ) = y / K + m * (2*N : ℕ) := by
            push_cast; field_simp
          rw [e'] at this; linarith
        have eq : F.ρ K x = F.ρ K (y + m * (2*(N*K) : ℕ)) := by rw [py]; exact h
        rcases lt_trichotomy x (y + m * (2*(N*K) : ℕ)) with c | c | c
        · obtain ⟨u, hx, hy⟩ := F.ρ_eq K0 c eq
          exact ⟨m, Or.inr ⟨u, hx, hy⟩⟩
        · exact ⟨m, Or.inl c⟩
        · obtain ⟨u, hy, hx⟩ := F.ρ_eq K0 c eq.symm
          exact ⟨m, Or.inr ⟨u, hx, hy⟩⟩
      · left
        have block : ∀ t : ℝ, F.ρ K t ∈ Icc (2*j+1 : ℝ) (2*j+2) →
            t ∈ Icc (2*((K*j + (K-1) : ℤ) : ℝ) + 1) (2*((K*j + (K-1) : ℤ) : ℝ) + 2) := by
          intro t ht
          set M : ℤ := K*j + (K-1) with hM
          have K' : (0:ℤ) < K := by exact_mod_cast K0
          have u := (Int.ediv_emod_unique K' (a := M) (r := (K:ℤ)-1) (q := j)).2
            ⟨by rw [hM]; ring, by omega, by omega⟩
          have v0 : F.ρ K (2*(M:ℝ)+1) = 2*j+1 := by
            rw [F.ρ_oddc K0 M ⟨le_rfl, by linarith⟩]; unfold ρO; rw [if_pos u.2, u.1, sub_self, add_zero]
          have v1 : F.ρ K (2*(M:ℝ)+2) = 2*j+2 := by
            rw [F.ρ_oddc K0 M ⟨by linarith, le_rfl⟩]; unfold ρO; rw [if_pos u.2, u.1]; ring
          have same : ∀ (a b : ℝ), a < b → F.ρ K a = F.ρ K b → (a = 2*(M:ℝ)+1 ∨ a = 2*(M:ℝ)+2 ∨
              b = 2*(M:ℝ)+1 ∨ b = 2*(M:ℝ)+2) → a ∈ Icc (2*(M:ℝ)+1) (2*(M:ℝ)+2) ∧
              b ∈ Icc (2*(M:ℝ)+1) (2*(M:ℝ)+2) := by
            intro a b ab eq hit
            obtain ⟨m, ha, hb⟩ := F.ρ_eq K0 ab eq
            have : m = M := by
              have m1 : M - 1 < m := by
                have : (M:ℝ) - 1 < m := by
                  rcases hit with h | h | h | h
                  · rw [h] at ha; linarith [ha.2]
                  · rw [h] at ha; linarith [ha.2]
                  · rw [h] at hb; linarith [hb.2]
                  · rw [h] at hb; linarith [hb.2]
                exact_mod_cast this
              have m2 : m < M + 1 := by
                have : (m:ℝ) < M + 1 := by
                  rcases hit with h | h | h | h
                  · rw [h] at ha; linarith [ha.1]
                  · rw [h] at ha; linarith [ha.1]
                  · rw [h] at hb; linarith [hb.1]
                  · rw [h] at hb; linarith [hb.1]
                exact_mod_cast this
              omega
            rw [this] at ha hb
            exact ⟨ha, hb⟩
          constructor
          · by_contra c
            push_neg at c
            have le : F.ρ K t ≤ F.ρ K (2*(M:ℝ)+1) := F.ρ_mono K0 c.le
            rw [v0] at le
            have eq : F.ρ K t = F.ρ K (2*(M:ℝ)+1) := by rw [v0]; exact le_antisymm le ht.1
            exact absurd (same t _ c eq (Or.inr (Or.inr (Or.inl rfl)))).1.1 (not_le.2 c)
          · by_contra c
            push_neg at c
            have ge : F.ρ K (2*(M:ℝ)+2) ≤ F.ρ K t := F.ρ_mono K0 c.le
            rw [v1] at ge
            have eq : F.ρ K (2*(M:ℝ)+2) = F.ρ K t := by rw [v1]; exact le_antisymm ge ht.2
            exact absurd (same _ t c eq (Or.inr (Or.inl rfl))).2.2 (not_le.2 c)
        have py : F.ρ K (y + m * (2*(N*K) : ℕ)) = F.ρ K y + m * (2*N : ℕ) := by
          have p : Function.Periodic (fun x => F.ρ K x - x / K) (2 * ((N*K : ℕ) : ℝ)) := fun x => by
            simp only
            rw [F.ρ_per K0]; push_cast; field_simp; ring
          have := p.int_mul m y
          have e : (m:ℝ) * (2 * ((N*K : ℕ) : ℝ)) = m * (2*(N*K) : ℕ) := by push_cast; ring
          rw [e] at this
          have e' : (y + m * (2*(N*K) : ℕ)) / (K:ℝ) = y / K + m * (2*N : ℕ) := by
            push_cast; field_simp
          rw [e'] at this; linarith
        exact ⟨m, Or.inr ⟨_, block x hx, block _ (by rw [py]; exact hy)⟩⟩
    by_cases s : F.Same (F.ρ K x) (F.ρ K y)
    · exact mk s
    have s' : ¬F.Same (F.ρ K y) (F.ρ K x) := fun h => s (by
      obtain ⟨m, h | ⟨j, hx, hy⟩⟩ := h
      · exact ⟨-m, Or.inl (by rw [h]; push_cast; ring)⟩
      · refine ⟨-m, Or.inr ⟨j - m * N, ?_, ?_⟩⟩
        · have e : (2*((j - m * N : ℤ) : ℝ)) = 2 * (j:ℝ) - m * (2*N : ℕ) := by push_cast; ring
          rw [e]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · have e : (2*((j - m * N : ℤ) : ℝ)) = 2 * (j:ℝ) - m * (2*N : ℕ) := by push_cast; ring
          have e' : F.ρ K y + ((-m : ℤ) : ℝ) * (2*N : ℕ) = F.ρ K y - m * (2*N : ℕ) := by
            push_cast; ring
          rw [e, e']; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    obtain ⟨oR, oL⟩ := (sep _ _ ec).resolve_left s
    right
    have aR := added WR Finset.subset_union_left x y ec s
    have bR := added WR Finset.subset_union_left y x ec.symm s'
    have aL := added WL Finset.subset_union_right x y ec s
    have bL := added WL Finset.subset_union_right y x ec.symm s'
    rw [z1, z2, hr1, hr2, hl1, hl2]
    exact ⟨oR.fix F aR bR, oL.fix F aL bL⟩

end Front
end Lattice
