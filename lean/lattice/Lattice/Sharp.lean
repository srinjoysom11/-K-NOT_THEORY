/- **The curve with all corners sharp**, seen along the `z`-axis: the polygon seen from above, each straight run
moved to its own line, the corners rounded, one vertical segment at each change of level. Data and `Front`.

Cells are numbered by `q : ℤ` along the polygon. The cell `q` is entered by the edge `edge q`, its site is `S q`, and
it has 6 pieces and 6 joints, `[12q, 12q+12]`. `τ q` is the turn in quarter turns: `0` straight, `±1` a corner,
`±2` a reversal (two corners and a short connector). -/
import Lattice.Front
import Lattice.Joints

open Ropelength Real Set
open scoped ContDiff

namespace Lattice
namespace Sharp

/-! ### Sums over a period -/

/-- `cum f K (q+1) = cum f K q + f q` for `f` of period `K` -/
def cum (f : ℤ → ℤ) (K q : ℤ) : ℤ := q / K * ∑ i ∈ Finset.range K.toNat, f i + ∑ i ∈ Finset.range (q % K).toNat, f i

theorem cum_zero (f : ℤ → ℤ) (K : ℤ) : cum f K 0 = 0 := by simp [cum]

theorem cum_succ (f : ℤ → ℤ) (K : ℤ) (K0 : 0 < K) (per : Function.Periodic f K) (q : ℤ) :
    cum f K (q+1) = cum f K q + f q := by
  have m0 := Int.emod_nonneg q K0.ne'
  have m1 := Int.emod_lt_of_pos q K0
  have fq : f q = f ((q % K).toNat) := by
    rw [Int.toNat_of_nonneg m0]
    have := per.sub_int_mul_eq (x := q) (q / K)
    rw [← this, Int.emod_def, mul_comm]; rfl
  have e := Int.ediv_mul_add_emod q K
  by_cases h : q % K + 1 < K
  · have a : (q+1) / K = q / K ∧ (q+1) % K = q % K + 1 := by
      have : q + 1 = (q % K + 1) + q / K * K := by linarith
      constructor
      · rw [this, Int.add_mul_ediv_right _ _ K0.ne', Int.ediv_eq_zero_of_lt (by omega) h, zero_add]
      · rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) h]
    unfold cum
    rw [a.1, a.2, show (q % K + 1).toNat = (q % K).toNat + 1 by omega, Finset.sum_range_succ, fq]; ring
  · have h' : q % K = K - 1 := by omega
    have a : (q+1) / K = q / K + 1 ∧ (q+1) % K = 0 := by
      have : q + 1 = 0 + (q / K + 1) * K := by rw [add_mul, one_mul]; omega
      constructor
      · rw [this, Int.add_mul_ediv_right _ _ K0.ne', Int.zero_ediv, zero_add]
      · rw [this, Int.add_mul_emod_self_right, Int.zero_emod]
    unfold cum
    rw [a.1, a.2, fq, h']
    have s : ∑ i ∈ Finset.range K.toNat, f i = ∑ i ∈ Finset.range (K-1).toNat, f i + f ((K-1).toNat) := by
      rw [show K.toNat = (K-1).toNat + 1 by omega, Finset.sum_range_succ]
    simp only [Int.toNat_zero, Finset.sum_range_zero, add_zero]
    rw [add_mul, one_mul]; omega

theorem cum_add (f : ℤ → ℤ) (K : ℤ) (K0 : 0 < K) (q : ℤ) :
    cum f K (q+K) = cum f K q + ∑ i ∈ Finset.range K.toNat, f i := by
  unfold cum
  rw [Int.add_emod_right, show q + K = q + 1 * K by ring, Int.add_mul_ediv_right _ _ K0.ne']; ring

/-! ### The cells in order -/

variable {n : ℕ} [NeZero n] (P : Polygon n)

noncomputable def c0 : P.Cell' := Classical.choice (let ⟨i, h⟩ := P.exists_hor; ⟨⟨i, h⟩⟩)

/-- the number of cells -/
noncomputable def K : ℤ := orderOf P.next

theorem K_pos : 0 < K P := by unfold K; exact_mod_cast orderOf_pos P.next

noncomputable def cell (q : ℤ) : P.Cell' := (P.next ^ q) (c0 P)

theorem cell_succ (q : ℤ) : cell P (q+1) = P.next (cell P q) := by
  unfold cell; rw [add_comm q, zpow_one_add]; rfl

theorem cell_eq {q q' : ℤ} : cell P q = cell P q' ↔ K P ∣ q' - q := by
  unfold K cell
  rw [orderOf_dvd_sub_iff_zpow_eq_zpow]
  constructor
  · intro h
    refine Equiv.ext fun b => ?_
    obtain ⟨k, hk⟩ := P.reach (c0 P) b
    have comm : ∀ m : ℤ, (P.next ^ m) b = (P.next ^ k) ((P.next ^ m) (c0 P)) := fun m => by
      rw [← hk, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
    rw [comm q', comm q, h]
  · intro h; rw [h]

theorem cell_per (q : ℤ) : cell P (q + K P) = cell P q := ((cell_eq P).2 (by simp)).symm

theorem cell_surj (c : P.Cell') : ∃ q : ℤ, 0 ≤ q ∧ q < K P ∧ cell P q = c := by
  obtain ⟨k, hk⟩ := P.reach (c0 P) c
  have K0 := K_pos P
  refine ⟨(k:ℤ) % K P, Int.emod_nonneg _ K0.ne', Int.emod_lt_of_pos _ K0, ?_⟩
  have : cell P ((k:ℤ) % K P) = cell P k := by
    rw [cell_eq]; exact ⟨(k:ℤ) / K P, by rw [Int.emod_def]; ring⟩
  rw [this]; unfold cell; rw [zpow_natCast]; exact hk

/-- the cells are the numbers below `K` -/
theorem sum_cells {M : Type*} [AddCommMonoid M] (f : P.Cell' → M) :
    ∑ q ∈ Finset.range (K P).toNat, f (cell P q) = ∑ c, f c := by
  have K0 := K_pos P
  refine Finset.sum_bij (fun q _ => cell P q) (fun _ _ => Finset.mem_univ _) (fun a ha b hb e => ?_)
    (fun c _ => ?_) fun _ _ => rfl
  · rw [Finset.mem_range] at ha hb
    have d := (cell_eq P).1 e
    have := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; omega)
    omega
  · obtain ⟨q, a, b, e⟩ := cell_surj P c
    refine ⟨q.toNat, Finset.mem_range.2 (by omega), ?_⟩
    show cell P (q.toNat:ℤ) = c
    rw [Int.toNat_of_nonneg a]; exact e

/-! ### The data of a cell -/

/-- the step of the edge by which the cell `q` is entered -/
noncomputable def step (q : ℤ) : Step := P.w (cell P q).1
/-- its length of vertical run -/
noncomputable def len (q : ℤ) : ℕ := P.len (cell P q).1
noncomputable def zin (q : ℤ) : ℤ := P.zin (cell P q)
noncomputable def zout (q : ℤ) : ℤ := P.zout (cell P q)

theorem step_per (q : ℤ) : step P (q + K P) = step P q := by unfold step; rw [cell_per]
theorem step_hor (q : ℤ) : (step P q).val < 4 := (cell P q).2
theorem next_step (q : ℤ) : step P (q+1) = P.fout (cell P q) := by
  unfold step Polygon.fout; rw [cell_succ]

/-- the position of the edge `q` along the polygon, not reduced mod `n` -/
noncomputable def E (q : ℤ) : ℤ := (c0 P).1.val + cum (fun i => 1 + len P i) (K P) q

theorem len_per : Function.Periodic (fun i => (1:ℤ) + len P i) (K P) := fun i => by
  unfold len; simp only [cell_per]

theorem E_succ (q : ℤ) : E P (q+1) = E P q + 1 + len P q := by
  unfold E; rw [cum_succ _ _ (K_pos P) (len_per P)]; ring

theorem E_cast (q : ℤ) : ((E P q : ℤ) : ZMod n) = (cell P q).1 := by
  have step : ∀ q, ((E P (q+1) : ℤ) : ZMod n) - (cell P (q+1)).1 = ((E P q : ℤ) : ZMod n) - (cell P q).1 := by
    intro q
    have e : (cell P (q+1)).1 = (cell P q).1 + 1 + P.len (cell P q).1 := by rw [cell_succ]; rfl
    rw [E_succ, e]; unfold len; push_cast; ring
  have zero : ((E P 0 : ℤ) : ZMod n) - (cell P 0).1 = 0 := by
    have : cell P 0 = c0 P := by simp [cell]
    rw [this]
    unfold E; rw [cum_zero, add_zero]
    simp
  refine sub_eq_zero.1 ?_
  induction q using Int.induction_on with
  | zero => exact zero
  | succ i ih => rw [step]; exact ih
  | pred i ih =>
    have := step (-(i:ℤ) - 1)
    rw [show -(i:ℤ) - 1 + 1 = -i by ring] at this
    rw [← this]; exact ih

theorem E_per (q : ℤ) : E P (q + K P) = E P q + n := by
  have K0 := K_pos P
  have S : ∑ i ∈ Finset.range (K P).toNat, ((1:ℤ) + len P i) = n := by
    set S := ∑ i ∈ Finset.range (K P).toNat, ((1:ℤ) + len P i) with hS
    have dvd : (n:ℤ) ∣ S := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have a : E P (0 + K P) = E P 0 + S := by unfold E; rw [cum_add _ _ K0]; ring
      have c : cell P (0 + K P) = cell P 0 := cell_per P 0
      have b := E_cast P (0 + K P)
      rw [c, ← E_cast P 0, a] at b
      push_cast at b ⊢
      exact add_left_cancel (b.trans (add_zero _).symm)
    have split : S = (K P).toNat + ∑ c : P.Cell', (P.len c.1 : ℤ) := by
      rw [hS, Finset.sum_add_distrib, ← sum_cells P (fun c => (P.len c.1 : ℤ))]; simp [len]
    have le : S ≤ n := by
      have a := P.sum_len_le
      have b : (K P).toNat = (Finset.univ.filter fun i => (P.w i).val < 4).card := by
        have := sum_cells P (fun _ => 1)
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Finset.card_univ] at this
        rw [this]; exact Fintype.card_subtype _
      have c := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) fun i => (P.w i).val < 4
      rw [Finset.card_univ, ZMod.card] at c
      have : (K P).toNat + ∑ c : P.Cell', P.len c.1 ≤ n := by omega
      rw [split]; exact_mod_cast this
    have pos : 0 < S := by
      rw [split]
      have : 0 ≤ ∑ c : P.Cell', (P.len c.1 : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
      omega
    have := Int.le_of_dvd pos dvd
    omega
  unfold E; rw [cum_add _ _ K0, S]; ring

/-! ### Lines -/

/-- the run of `c` starts after a change of direction -/
def Change (c : P.Cell') : Prop := P.w (P.next.symm c).1 ≠ P.w c.1

theorem hv_ne : ∀ a : Step, a.val < 4 → Polygon.hv a ≠ 0 := by decide

theorem exists_change (c : P.Cell') : ∃ k : ℕ, Change P ((P.next.symm ^ k) c) := by
  by_contra h
  push_neg at h
  simp only [Change, not_not] at h
  have all : ∀ k : ℕ, P.w ((P.next.symm ^ k) c).1 = P.w c.1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, h k, ih]
  have every : ∀ d : P.Cell', P.w d.1 = P.w c.1 := fun d => by
    obtain ⟨k, hk⟩ := P.reach d c
    have : (P.next.symm ^ k) c = d := by
      rw [← hk, ← Equiv.Perm.mul_apply, ← Equiv.Perm.inv_def, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [← this]; exact all k
  -- the horizontal edges cannot all point the same way
  have total : ∑ i : ZMod n, ((P.w i).vec.1, (P.w i).vec.2.1) = 0 := by
    have := congrArg (fun p : Int × Int × Int => (p.1, p.2.1)) P.closes
    simpa [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] using this
  have vert : ∀ a : Step, ¬a.val < 4 → (a.vec.1, a.vec.2.1) = (0, 0) := by decide
  have split : ∑ i : ZMod n, ((P.w i).vec.1, (P.w i).vec.2.1) = ∑ d : P.Cell', Polygon.hv (P.w d.1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => P.hor i)]
    have z : ∑ i ∈ Finset.univ.filter (fun i => ¬P.hor i), ((P.w i).vec.1, (P.w i).vec.2.1) = 0 :=
      Finset.sum_eq_zero fun i hi => vert _ (Finset.mem_filter.1 hi).2
    rw [z, add_zero]
    exact Finset.sum_subtype _ (fun i => by simp) _
  rw [split] at total
  simp only [every, Finset.sum_const, Finset.card_univ] at total
  have card : 0 < Fintype.card P.Cell' := Fintype.card_pos_iff.2 ⟨c⟩
  rcases smul_eq_zero.1 total with z | z
  · omega
  · exact hv_ne _ c.2 z

/-- the number of cells back to the start of the run, and the start -/
noncomputable def back (c : P.Cell') : ℕ := by
  classical exact Nat.find (exists_change P c)
noncomputable def runStart (c : P.Cell') : P.Cell' := (P.next.symm ^ back P c) c

theorem back_spec (c : P.Cell') : Change P (runStart P c) := by
  classical
  unfold runStart back; exact Nat.find_spec (exists_change P c)
theorem back_min (c : P.Cell') (k : ℕ) (h : k < back P c) : ¬Change P ((P.next.symm ^ k) c) := by
  classical
  unfold back at h; exact Nat.find_min (exists_change P c) h

/-- the offset unit -/
noncomputable def unit (_P : Polygon n) : ℝ := 1 / (400 * n)

/-- the offset of the line of the edge `q`, and of the connector of a reversal -/
noncomputable def ρn (q : ℤ) : ℕ := 5 * (2 * (runStart P (cell P q)).1.val + 1)
noncomputable def ξn (q : ℤ) : ℕ := 5 * (2 * (cell P q).1.val + 2)
noncomputable def ρ (q : ℤ) : ℝ := ρn P q * unit P
noncomputable def ξ (q : ℤ) : ℝ := ξn P q * unit P

theorem ρn_per (q : ℤ) : ρn P (q + K P) = ρn P q := by unfold ρn; rw [cell_per]
theorem ξn_per (q : ℤ) : ξn P (q + K P) = ξn P q := by unfold ξn; rw [cell_per]

/-! ### Directions -/

/-- the direction of a horizontal step, in quarter turns -/
def Hs (a : Step) : ℤ := if a = 0 then 0 else if a = 2 then 1 else if a = 1 then 2 else 3

/-- the sign of a direction on its axis -/
def eps (H : ℤ) : ℤ := if H % 4 = 0 ∨ H % 4 = 1 then 1 else -1

/-- the turn in the cell `q`, in quarter turns. A reversal turns towards the outgoing line. -/
noncomputable def τ (q : ℤ) : ℤ :=
  if step P (q+1) = step P q then 0
  else if step P (q+1) = (step P q).opp then
    2 * ((if ρn P q < ρn P (q+1) then 1 else -1) * (if Hs (step P q) % 2 = 0 then 1 else -1) * eps (Hs (step P q)))
  else if (Hs (step P (q+1)) - Hs (step P q)) % 4 = 1 then 1 else -1

theorem τ_per : Function.Periodic (τ P) (K P) := fun q => by
  unfold τ
  simp only [show q + K P + 1 = q + 1 + K P by ring, step_per, ρn_per]

/-- the direction with which the cell `q` is entered, in quarter turns, without reduction -/
noncomputable def H (q : ℤ) : ℤ := Hs (step P 0) + cum (τ P) (K P) q

theorem H_succ (q : ℤ) : H P (q+1) = H P q + τ P q := by
  unfold H; rw [cum_succ _ _ (K_pos P) (τ_per P)]; ring

theorem τ_mod (q : ℤ) : (Hs (step P q) + τ P q) % 4 = Hs (step P (q+1)) := by
  have key : ∀ a b : Step, a.val < 4 → b.val < 4 → ∀ s : ℤ, s = 1 ∨ s = -1 →
      (Hs a + (if b = a then 0 else if b = a.opp then 2 * s
        else if (Hs b - Hs a) % 4 = 1 then 1 else -1)) % 4 = Hs b := by
    intro a b ha hb s hs
    rcases hs with h | h <;> subst h <;> revert a b <;> decide
  refine key _ _ (step_hor P q) (step_hor P (q+1)) _ ?_
  unfold eps
  split_ifs <;> simp

theorem H_mod (q : ℤ) : H P q % 4 = Hs (step P q) := by
  have range : ∀ a : Step, Hs a % 4 = Hs a := by decide
  have up : ∀ q, H P q % 4 = Hs (step P q) → H P (q+1) % 4 = Hs (step P (q+1)) := fun q h => by
    have := τ_mod P q
    rw [H_succ]; omega
  have down : ∀ q, H P (q+1) % 4 = Hs (step P (q+1)) → H P q % 4 = Hs (step P q) := fun q h => by
    have a := τ_mod P q
    rw [H_succ] at h
    have b := range (step P q)
    omega
  induction q using Int.induction_on with
  | zero =>
    have : H P 0 = Hs (step P 0) := by unfold H; rw [cum_zero, add_zero]
    rw [this, range]
  | succ i ih => exact up _ ih
  | pred i ih =>
    refine down _ ?_
    rwa [show -(i:ℤ) - 1 + 1 = -i by ring]

/-- the full turns of one period -/
noncomputable def wturn : ℤ := (∑ i ∈ Finset.range (K P).toNat, τ P i) / 4

theorem H_per (q : ℤ) : H P (q + K P) = H P q + 4 * wturn P := by
  have K0 := K_pos P
  have a : ∀ q, H P (q + K P) = H P q + ∑ i ∈ Finset.range (K P).toNat, τ P i := fun q => by
    unfold H; rw [cum_add _ _ K0]; ring
  have m : H P (0 + K P) % 4 = H P 0 % 4 := by
    rw [H_mod, H_mod]; exact congrArg Hs (step_per P 0)
  rw [a] at m
  have d : (4:ℤ) ∣ ∑ i ∈ Finset.range (K P).toNat, τ P i := by omega
  rw [a, wturn, Int.mul_ediv_cancel' d]

/-! ### Points of the plane -/

/-- the unit vector of a direction, and the positive unit vector across it -/
noncomputable def U (q : ℤ) : ℂ := dir ((H P q : ℝ) / 2)
noncomputable def Nv (q : ℤ) : ℂ := if H P q % 2 = 0 then Complex.I else 1
/-- the site of the cell -/
noncomputable def S (q : ℤ) : ℂ := ⟨(P.site (cell P q)).1, (P.site (cell P q)).2⟩

theorem dir_quarter (H : ℤ) : dir ((H:ℝ) / 2) = Complex.I ^ H := by
  have e : ((π * ((H:ℝ) / 2) : ℝ) : ℂ) * Complex.I = (H:ℂ) * (((π:ℂ) / 2) * Complex.I) := by push_cast; ring
  unfold dir
  rw [e, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

theorem dir_mod (H : ℤ) : dir ((H:ℝ) / 2) = if H % 4 = 0 then 1 else if H % 4 = 1 then Complex.I
    else if H % 4 = 2 then -1 else -Complex.I := by
  have e : H = 4 * (H / 4) + H % 4 := by omega
  rw [dir_quarter]
  conv_lhs => rw [e]
  rw [zpow_add₀ Complex.I_ne_zero, zpow_mul]
  have h4 : Complex.I ^ (4:ℤ) = 1 := by
    rw [show (4:ℤ) = ((4:ℕ):ℤ) by rfl, zpow_natCast, Complex.I_pow_four]
  rw [h4, one_zpow, one_mul]
  have m : H % 4 = 0 ∨ H % 4 = 1 ∨ H % 4 = 2 ∨ H % 4 = 3 := by omega
  rcases m with m | m | m | m <;> rw [m]
  · simp
  · simp
  · rw [show (2:ℤ) = ((2:ℕ):ℤ) by rfl, zpow_natCast, Complex.I_sq]; simp
  · rw [show (3:ℤ) = ((3:ℕ):ℤ) by rfl, zpow_natCast, pow_succ, Complex.I_sq]; simp

/-- `U` is `eps` times a coordinate axis -/
theorem U_axis (q : ℤ) : U P q = (eps (H P q) : ℂ) * if H P q % 2 = 0 then 1 else Complex.I := by
  unfold U eps
  rw [dir_mod]
  have m : H P q % 4 = 0 ∨ H P q % 4 = 1 ∨ H P q % 4 = 2 ∨ H P q % 4 = 3 := by omega
  rcases m with m | m | m | m
  · have : H P q % 2 = 0 := by omega
    simp [m, this]
  · have : ¬H P q % 2 = 0 := by omega
    simp [m, this]
  · have : H P q % 2 = 0 := by omega
    simp [m, this]
  · have : ¬H P q % 2 = 0 := by omega
    simp [m, this]

/-- the horizontal vector of a step as a complex number -/
theorem U_vec (q : ℤ) : U P q = ⟨(step P q).vec.1, (step P q).vec.2.1⟩ := by
  unfold U
  rw [dir_mod, H_mod]
  have key : ∀ a : Step, a.val < 4 → (Hs a = 0 ∧ a.vec.1 = 1 ∧ a.vec.2.1 = 0) ∨ (Hs a = 1 ∧ a.vec.1 = 0 ∧ a.vec.2.1 = 1)
      ∨ (Hs a = 2 ∧ a.vec.1 = -1 ∧ a.vec.2.1 = 0) ∨ (Hs a = 3 ∧ a.vec.1 = 0 ∧ a.vec.2.1 = -1) := by decide
  rcases key _ (step_hor P q) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    rw [a, b, c] <;> apply Complex.ext <;> simp

theorem S_succ (q : ℤ) : S P (q+1) = S P q + U P (q+1) := by
  have e : P.site (cell P (q+1)) = P.site (cell P q) + Polygon.hv (P.w (cell P (q+1)).1) := by
    unfold Polygon.site
    rw [P.xy_succ, cell_succ, P.site_next_in]; rfl
  rw [U_vec]
  unfold S step
  rw [e]
  apply Complex.ext <;> simp [Polygon.hv]

theorem S_per (q : ℤ) : S P (q + K P) = S P q := by unfold S; rw [cell_per]
theorem U_per (q : ℤ) : U P (q + K P) = U P q := by
  rw [U_vec, U_vec, step_per]
theorem Nv_per (q : ℤ) : Nv P (q + K P) = Nv P q := by
  unfold Nv; rw [H_per, show (H P q + 4 * wturn P) % 2 = H P q % 2 by omega]
theorem τ_cases (q : ℤ) : τ P q = 0 ∨ τ P q = 1 ∨ τ P q = -1 ∨ τ P q = 2 ∨ τ P q = -2 := by
  unfold τ eps; split_ifs <;> simp

/-! ### The points where the pieces begin -/

/-- the start of the piece `p` of the cell `q`, for the offsets scaled by `d` -/
noncomputable def V (d : ℝ) (q : ℤ) (p : ℕ) : ℂ :=
  let r : ℝ := d * unit P
  let o : ℂ := (d * ρ P q : ℝ) * Nv P q
  let o' : ℂ := (d * ρ P (q+1) : ℝ) * Nv P (q+1)
  let m : ℂ := S P q - U P q / 2 + o
  let m' : ℂ := S P q + U P (q+1) / 2 + o'
  if p = 0 then m
  else if τ P q = 0 then
    let J := S P q + o
    J + (((p:ℝ) - 1) / 5 : ℝ) * (m' - J)
  else if τ P q = 1 ∨ τ P q = -1 then
    let Q := S P q + o + o'
    if p = 1 then Q - (r:ℝ) * U P q
    else
      let W := Q + (r:ℝ) * U P (q+1)
      W + (((p:ℝ) - 2) / 4 : ℝ) * (m' - W)
  else
    let X : ℂ := (d * ξ P q : ℝ) * U P q
    let v : ℂ := dir (((H P q + τ P q / 2 : ℤ) : ℝ) / 2)
    let Q1 := S P q + o + X
    let Q2 := S P q + (d * ρ P (q+1) : ℝ) * Nv P q + X
    if p = 1 then Q1 - (r:ℝ) * U P q
    else if p = 2 then Q1 + (r:ℝ) * v
    else if p = 3 then Q2 - (r:ℝ) * v
    else
      let W := Q2 - (r:ℝ) * U P q
      W + (((p:ℝ) - 4) / 2 : ℝ) * (m' - W)

/-- the direction at the start of the piece, the turn of the piece, twice its level -/
noncomputable def Hp (q : ℤ) (p : ℕ) : ℤ :=
  if p = 0 then H P q
  else if τ P q = 0 then H P q
  else if τ P q = 1 ∨ τ P q = -1 then (if p = 1 then H P q else H P (q+1))
  else (if p = 1 then H P q else if p ≤ 3 then H P q + τ P q / 2 else H P (q+1))

noncomputable def sp (q : ℤ) (p : ℕ) : ℤ :=
  if τ P q = 1 ∨ τ P q = -1 then (if p = 1 then τ P q else 0)
  else if τ P q = 2 ∨ τ P q = -2 then (if p = 1 ∨ p = 3 then τ P q / 2 else 0)
  else 0

noncomputable def Mp (q : ℤ) (p : ℕ) : ℤ :=
  if p = 0 then 2 * zin P q
  else if (τ P q = 2 ∨ τ P q = -2) ∧ p ≤ 2 then zin P q + zout P q
  else 2 * zout P q

/-- the piece number `j` is the piece `j % 6` of the cell `j / 6`; its start -/
noncomputable def Vj (d : ℝ) (j : ℤ) : ℂ := V P d (j / 6) (j % 6).toNat
noncomputable def Hj (j : ℤ) : ℤ := Hp P (j / 6) (j % 6).toNat
noncomputable def sj (j : ℤ) : ℤ := sp P (j / 6) (j % 6).toNat
noncomputable def Mj (j : ℤ) : ℤ := Mp P (j / 6) (j % 6).toNat

/-- the piece `j`: a segment, or a quarter of a circle -/
noncomputable def g (d : ℝ) (j : ℤ) (x : ℝ) : ℂ :=
  if sj P j = 0 then Vj P d j + (x:ℂ) * (Vj P d (j+1) - Vj P d j)
  else Vj P d j - Complex.I * (sj P j : ℂ) * ((d * unit P : ℝ) : ℂ)
    * (dir (((Hj P j : ℝ) + sj P j * x) / 2) - dir ((Hj P j : ℝ) / 2))

noncomputable def a (j : ℤ) (x : ℝ) : ℝ := ((Hj P j : ℝ) + sj P j * x) / 2

end Sharp
end Lattice
