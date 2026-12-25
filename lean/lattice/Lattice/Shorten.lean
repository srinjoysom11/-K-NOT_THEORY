/- The moves: `face_flip`, `face_cut`, `face_grow`, `box_cut`; all squares are unknotted; the two shortening
moves `shorten` (`lem:uturn` and the Empty-Box lemma), and `flip_shortens`. -/
import Lattice.Moves

open Ropelength Real Set
open scoped RealInnerProductSpace

namespace Lattice

/-! ### Polylines with three coordinates -/

theorem path_comb (X Y Z : ℤ → ℝ) (u v w : E3) (x : ℝ) :
    path (fun j => X j • u + Y j • v + Z j • w) x = path X x • u + path Y x • v + path Z x • w := by
  unfold Lattice.path; simp only [smul_eq_mul]; module

theorem path_mem (V : ℤ → ℝ) (lo hi x : ℝ) (m : ℤ) (hx : x ∈ Icc (m:ℝ) (m+1)) (a : lo ≤ V m) (b : V m ≤ hi)
    (c : lo ≤ V (m+1)) (d : V (m+1) ≤ hi) : lo ≤ path V x ∧ path V x ≤ hi := by
  rw [path_cell V m hx, smul_eq_mul]
  have s0 : 0 ≤ x - m := by linarith [hx.1]
  have s1 : x - m ≤ 1 := by linarith [hx.2]
  constructor <;> nlinarith

theorem path_strictMono (σ : ℤ → ℝ) (mono : StrictMono σ) : StrictMono (path σ) := by
  have val : ∀ x, ∀ m : ℤ, x ∈ Icc (m:ℝ) (m+1) → path σ x = σ m + (x - m) * (σ (m+1) - σ m) :=
    fun x m hx => by rw [path_cell σ m hx, smul_eq_mul]
  have pos : ∀ m : ℤ, 0 < σ (m+1) - σ m := fun m => sub_pos.2 (mono (by omega))
  have mem : ∀ x, path σ x ∈ Ico (σ ⌊x⌋) (σ (⌊x⌋+1)) := fun x => by
    have a := Int.floor_le x
    have b := Int.lt_floor_add_one x
    have p := pos ⌊x⌋
    rw [val x ⌊x⌋ (mem_cell x)]
    constructor <;> nlinarith
  intro x y xy
  rcases lt_or_eq_of_le (Int.floor_le_floor xy.le) with l | l
  · exact lt_of_lt_of_le (mem x).2 ((mono.monotone (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)).trans (mem y).1)
  · rw [val x ⌊x⌋ (mem_cell x), val y ⌊x⌋ (by rw [l]; exact mem_cell y)]
    have := pos ⌊x⌋
    nlinarith

/-- a point of `[0,k]` lies in one of the `k` cells -/
theorem in_cell (k : ℕ) (k0 : 0 < k) (x : ℝ) (a : 0 ≤ x) (b : x ≤ k) :
    ∃ m : ℤ, 0 ≤ m ∧ m < k ∧ x ∈ Icc (m:ℝ) (m+1) := by
  rcases lt_or_eq_of_le b with h | h
  · exact ⟨⌊x⌋, Int.floor_nonneg.2 a, Int.floor_lt.2 (by exact_mod_cast h), mem_cell x⟩
  · refine ⟨(k:ℤ)-1, by omega, by omega, ?_⟩
    rw [h]; push_cast; exact ⟨by linarith, by linarith⟩

theorem toE_zero : toE 0 = 0 := by ext j; fin_cases j <;> simp [toE]

section
variable {u v w : E3} (uu : ⟪u, u⟫ = 1) (vv : ⟪v, v⟫ = 1) (ww : ⟪w, w⟫ = 1) (uv : ⟪u, v⟫ = 0) (uw : ⟪u, w⟫ = 0)
  (vw : ⟪v, w⟫ = 0)
include uu vv ww uv uw vw

theorem inner3 (x y z x' y' z' : ℝ) :
    ⟪x • u + y • v + z • w, x' • u + y' • v + z' • w⟫ = x * x' + y * y' + z * z' := by
  have vu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact uv
  have wu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact uw
  have wv : ⟪w, v⟫ = 0 := by rw [real_inner_comm]; exact vw
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, uu, vv, ww, uv, uw, vw,
    vu, wu, wv]
  ring

theorem coords {x y z x' y' z' : ℝ} (e : x • u + y • v + z • w = x' • u + y' • v + z' • w) :
    x = x' ∧ y = y' ∧ z = z' := by
  have i := inner3 uu vv ww uv uw vw
  have a := congrArg (fun q => ⟪q, (1:ℝ) • u + (0:ℝ) • v + (0:ℝ) • w⟫) e
  have b := congrArg (fun q => ⟪q, (0:ℝ) • u + (1:ℝ) • v + (0:ℝ) • w⟫) e
  have c := congrArg (fun q => ⟪q, (0:ℝ) • u + (0:ℝ) • v + (1:ℝ) • w⟫) e
  simp only [i, mul_one, mul_zero, add_zero, zero_add] at a b c
  exact ⟨a, b, c⟩

theorem ne3 {x y z : ℝ} (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : x • u + y • v + z • w ≠ 0 := fun e => by
  have o : x • u + y • v + z • w = (0:ℝ) • u + (0:ℝ) • v + (0:ℝ) • w := by simp [e]
  obtain ⟨a, b, c⟩ := coords uu vv ww uv uw vw o
  rcases h with h | h | h
  exacts [h a, h b, h c]
end

namespace Closed
variable {n : ℕ} [NeZero n] (C : Closed n)

theorem vx_zero : C.vx 0 = 0 := by rw [C.vx_eq, C.U_zero, toE_zero]
theorem U_one : C.U 1 = (C.st 0).vec := by
  have := C.U_succ 0; rwa [zero_add, C.U_zero, zero_add] at this
theorem U_two : C.U 2 = (C.st 0).vec + (C.st 1).vec := by
  have := C.U_succ 1; rwa [show (1:ℤ)+1 = 2 by ring, C.U_one] at this

/-- vertices with numbers that are less than `n` apart are equal only if the numbers are -/
theorem U_pin {a b : ℤ} (h : C.U a = C.U b) (h1 : a - b < n) (h2 : b - a < n) : a = b := by
  have := Int.eq_zero_of_abs_lt_dvd (C.U_dvd h) (by rw [abs_lt]; omega)
  omega

/-- the part of the polygon that does not move, at a point `y < n` -/
theorem rest_point (y : ℝ) (k : ℕ) (a : (k:ℝ) ≤ y) (b : y < n) : ∃ (m : ℤ) (l : ℝ), (k:ℤ) ≤ m ∧ m < n ∧ 0 ≤ l ∧
    l < 1 ∧ y = m + l ∧ Lattice.path C.vx y = toE (C.U m) + l • toE (C.st m).vec := by
  refine ⟨⌊y⌋, y - ⌊y⌋, Int.le_floor.2 (by exact_mod_cast a), Int.floor_lt.2 (by exact_mod_cast b),
    by linarith [Int.floor_le y], by linarith [Int.lt_floor_add_one y], by ring, ?_⟩
  rw [Lattice.path_cell _ _ (mem_cell y), C.vx_eq, C.vx_eq, C.U_succ, toE_add, add_sub_cancel_left]

theorem path_n : Lattice.path C.vx n = 0 := by
  have := C.poly.per 0
  rw [zero_add] at this
  rw [show ((n:ℕ):ℝ) = (((n:ℕ):ℤ):ℝ) by norm_cast, path_int]
  exact this.trans C.vx_zero

/-- the scalar product with the edge before the start is not negative -/
theorem vx_before : C.vx 0 - C.vx (-1) = toE (C.st (-1)).vec := by
  have := C.U_succ (-1)
  rw [neg_add_cancel] at this
  rw [C.vx_eq, C.vx_eq, this, toE_add, add_sub_cancel_left]
theorem vx_edge (m : ℤ) : C.vx (m+1) - C.vx m = toE (C.st m).vec := by
  rw [C.vx_eq, C.vx_eq, C.U_succ, toE_add, add_sub_cancel_left]

/-! ### Corner flip -/

def flipX (t : ℝ) (j : ℤ) : ℝ := if j ≤ 0 then 0 else if j = 1 then 1 - t else 1
def flipY (t : ℝ) (j : ℤ) : ℝ := if j ≤ 0 then 0 else if j = 1 then t else 1

theorem flip_total (t x : ℝ) (a : 0 ≤ x) (b : x ≤ 2) :
    Lattice.path (flipX t) x + Lattice.path (flipY t) x = x ∧ (t ∈ I01 →
      0 ≤ Lattice.path (flipX t) x ∧ Lattice.path (flipX t) x ≤ 1 ∧
      0 ≤ Lattice.path (flipY t) x ∧ Lattice.path (flipY t) x ≤ 1) := by
  obtain ⟨m, m0, m1, hm⟩ := in_cell 2 two_pos x a (by exact_mod_cast b)
  have cases : m = 0 ∨ m = 1 := by omega
  refine ⟨?_, fun ht => ?_⟩
  · rw [Lattice.path_cell _ m hm, Lattice.path_cell _ m hm]
    rcases cases with c | c <;> subst c <;> simp [flipX, flipY] <;> ring
  · have bx : ∀ j, 0 ≤ flipX t j ∧ flipX t j ≤ 1 := fun j => by
      unfold flipX; split_ifs <;> constructor <;> linarith [ht.1, ht.2]
    have by' : ∀ j, 0 ≤ flipY t j ∧ flipY t j ≤ 1 := fun j => by
      unfold flipY; split_ifs <;> constructor <;> linarith [ht.1, ht.2]
    have p := Lattice.path_mem (flipX t) 0 1 x m hm (bx _).1 (bx _).2 (bx _).1 (bx _).2
    have q := Lattice.path_mem (flipY t) 0 1 x m hm (by' _).1 (by' _).2 (by' _).1 (by' _).2
    exact ⟨p.1, p.2, q.1, q.2⟩

/-- while the corner moves it stays away from the rest of the polygon -/
theorem flip_meet (h : (C.st 0).axis ≠ (C.st 1).axis) (free : ∀ m, C.U m ≠ (C.st 1).vec) (t : ℝ) (ht : t ∈ I01)
    (x y : ℝ) (xa : 0 ≤ x) (xb : x ≤ 2) (ya : (2:ℝ) ≤ y) (yb : y ≤ n)
    (e : Lattice.path (flipX t) x • toE (C.st 0).vec + Lattice.path (flipY t) x • toE (C.st 1).vec
      = Lattice.path C.vx y) : (x = 0 ∧ y = n) ∨ (x = 2 ∧ y = 2) := by
  have four := C.four_le
  have four' : (4:ℤ) ≤ n := by exact_mod_cast four
  obtain ⟨c, ca, cb⟩ := third_axis (C.st 0) (C.st 1)
  have uu := inner_step (C.st 0)
  have vv := inner_step (C.st 1)
  have ww := inner_step c
  have uv := inner_perp h
  have uw := inner_perp ca.symm
  have vw := inner_perp cb.symm
  obtain ⟨s, m⟩ := flip_total t x xa xb
  obtain ⟨x0, x1, y0, y1⟩ := m ht
  rcases lt_or_eq_of_le yb with d | d
  swap
  · subst d
    rw [C.path_n] at e
    have e' : Lattice.path (flipX t) x • toE (C.st 0).vec + Lattice.path (flipY t) x • toE (C.st 1).vec
        + (0:ℝ) • toE c.vec = (0:ℝ) • toE (C.st 0).vec + (0:ℝ) • toE (C.st 1).vec + (0:ℝ) • toE c.vec := by
      simp only [zero_smul, add_zero, e]
    obtain ⟨p, q, -⟩ := coords uu vv ww uv uw vw e'
    exact Or.inl ⟨by linarith, rfl⟩
  obtain ⟨m, l, m0, m1, l0, l1, ym, ep⟩ := C.rest_point y 2 ya d
  rw [ep] at e
  have E : toE (C.U m) + l • toE (C.st m).vec = toE 0 + Lattice.path (flipX t) x • toE (C.st 0).vec
      + Lattice.path (flipY t) x • toE (C.st 1).vec + (0:ℝ) • toE c.vec := by
    rw [toE_zero, zero_add, zero_smul, add_zero]; exact e.symm
  obtain ⟨i, j, k, hi, hj, hk, hA, rest⟩ := meet_cube 0 (C.U m) (C.st 0) (C.st 1) c (C.st m) h ca.symm cb.symm l
    _ _ 0 l0 l1 x0 x1 y0 y1 le_rfl zero_le_one E
  -- a corner of the square that is a vertex with number in `[2, n]`
  have corner : ∀ (i j k : ℤ), (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) → k = 0 → ∀ m' : ℤ,
      C.U m' = corner3 0 (C.st 0) (C.st 1) c i j k → 2 ≤ m' → m' ≤ n → m' = 2 ∨ (m' = n) := by
    intro i j k hi hj hk m' e a b
    subst hk
    unfold corner3 at e
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> subst hi hj <;>
      simp only [zero_smul, one_smul, add_zero, zero_add] at e
    · rcases lt_or_eq_of_le b with b | b
      · rw [← C.U_zero] at e
        have := C.U_pin e (by omega) (by omega); omega
      · exact Or.inr b
    · exact absurd e (free _)
    · rw [← C.U_one] at e
      have := C.U_pin e (by omega) (by omega); omega
    · rw [← C.U_two] at e
      exact Or.inl (C.U_pin e (by omega) (by omega))
  have zk : ∀ k : ℤ, (0:ℝ) = k → k = 0 := fun k h => by exact_mod_cast h.symm
  have m1' : m ≤ n := m1.le
  rcases rest with ⟨lz, px, py, pz⟩ | ⟨lp, i', j', k', hi', hj', hk', hB, side⟩
  · have k0 := zk k pz
    rcases corner i j k hi hj k0 m hA (by exact_mod_cast m0) m1' with m2 | m2
    swap
    · omega
    right
    have ij : C.U 2 = corner3 0 (C.st 0) (C.st 1) c i j k := m2 ▸ hA
    have : i = 1 ∧ j = 1 := by
      rw [C.U_two, k0] at ij
      unfold corner3 at ij
      have q := congrArg (fun p => idot p (C.st 0).vec) ij
      have r := congrArg (fun p => idot p (C.st 1).vec) ij
      simp only [zero_add, zero_smul, add_zero, idot_add_left, idot_zsmul_left, idot_self, idot_perp _ _ h,
        idot_perp _ _ h.symm, mul_one, mul_zero] at q r
      omega
    have yv : y = 2 := by rw [ym, m2, lz]; norm_num
    rw [this.1] at px; rw [this.2] at py
    push_cast at px py
    exact ⟨by linarith, yv⟩
  · exfalso
    rcases side with ⟨-, -, -, z0, -⟩ | ⟨-, pz, kk⟩
    · exact lt_irrefl _ z0
    have k0 := zk k pz
    have m2 : m = 2 := by
      rcases corner i j k hi hj k0 m hA (by exact_mod_cast m0) m1' with m2 | m2
      · exact m2
      · omega
    have hB' : C.U (m+1) = corner3 0 (C.st 0) (C.st 1) c i' j' k' := by rw [C.U_succ]; exact hB
    rcases corner i' j' k' hi' hj' (kk.trans k0) (m+1) hB' (by omega) (by omega) with q | q <;> omega

/-- the isotopy of the flip -/
theorem flip_arc (IE : IsotopyExtensionThm) (h : (C.st 0).axis ≠ (C.st 1).axis)
    (free : ∀ m, C.U m ≠ (C.st 1).vec) : ∃ Q : Poly n, C.poly.link.Equiv Q.link ∧
      ∀ m : ℤ, Q.V m = if m % n = 1 then toE (C.st 1).vec else C.vx m := by
  have four := C.four_le
  have n0 : (n:ℤ) ≠ 0 := by omega
  obtain ⟨c, ca, cb⟩ := third_axis (C.st 0) (C.st 1)
  set u := toE (C.st 0).vec with hu
  set v := toE (C.st 1).vec with hv
  set w := toE c.vec with hw
  have uu : ⟪u, u⟫ = 1 := inner_step _
  have vv : ⟪v, v⟫ = 1 := inner_step _
  have ww : ⟪w, w⟫ = 1 := inner_step _
  have uv : ⟪u, v⟫ = 0 := inner_perp h
  have uw : ⟪u, w⟫ = 0 := inner_perp ca.symm
  have vw : ⟪v, w⟫ = 0 := inner_perp cb.symm
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℤ → E3, ∀ t j, W t j = flipX t j • u + flipY t j • v + (0:ℝ) • w :=
    ⟨_, fun _ _ => rfl⟩
  have v1 : C.vx 1 = u := by rw [C.vx_eq, C.U_one]
  have v2 : C.vx 2 = u + v := by rw [C.vx_eq, C.U_two, toE_add]
  have W0 : ∀ t, W t 0 = 0 := fun t => by simp [hW, flipX, flipY]
  have W1 : ∀ t, W t 1 = (1-t) • u + t • v := fun t => by simp [hW, flipX, flipY]
  have W2 : ∀ t, W t 2 = u + v := fun t => by simp [hW, flipX, flipY]
  have form : ∀ t x, Lattice.path (W t) x = Lattice.path (flipX t) x • u + Lattice.path (flipY t) x • v + (0:ℝ) • w := fun t x => by
    rw [show W t = fun j => flipX t j • u + flipY t j • v + (0:ℝ) • w from funext (hW t)]
    rw [Lattice.path_comb (flipX t) (flipY t) (fun _ => 0) u v w x]
    congr 2
    unfold Lattice.path; simp
  obtain ⟨Q, hQ, hE⟩ := C.arc IE 2 two_pos (by omega) W
    (fun j => by simp only [hW, flipX, flipY]; split_ifs <;> fun_prop)
    (fun j a b => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with c | c | c <;> subst c
      · rw [W0, C.vx_zero]
      · rw [W1, v1]; simp
      · rw [W2, v2])
    (fun t => by rw [W0, C.vx_zero]) (fun t => by rw [show ((2:ℕ):ℤ) = 2 by rfl, W2, v2])
    (fun t ht j a b => by
      have : j = 0 ∨ j = 1 := by omega
      rw [show W t (j+1) - W t j = (flipX t (j+1) - flipX t j) • u + (flipY t (j+1) - flipY t j) • v + (0:ℝ) • w by
        rw [hW, hW]; module]
      refine ne3 uu vv ww uv uw vw ?_
      rcases this with c | c <;> subst c <;> simp [flipX, flipY]
      · by_cases z : t = 0
        · left; rw [z]; norm_num
        · exact Or.inr z
      · by_cases z : t = 0
        · right; rw [z]; norm_num
        · exact Or.inl z)
    (fun t ht j a b => by
      have j0 : j = 0 := by omega
      subst j0
      rw [show (0:ℤ)+1 = 1 by rfl, show (0:ℤ)+2 = 2 by rfl, W0, W1, W2]
      have e1 : (1-t) • u + t • v - 0 = (1-t) • u + t • v + (0:ℝ) • w := by module
      have e2 : u + v - ((1-t) • u + t • v) = t • u + (1-t) • v + (0:ℝ) • w := by module
      rw [e1, e2]
      refine fwd_of (ne3 uu vv ww uv uw vw ?_) (ne3 uu vv ww uv uw vw ?_) ?_
      · by_cases z : t = 0
        · left; rw [z]; norm_num
        · exact Or.inr (Or.inl z)
      · by_cases z : t = 0
        · right; left; rw [z]; norm_num
        · exact Or.inl z
      · rw [inner3 uu vv ww uv uw vw]; nlinarith [ht.1, ht.2])
    (fun t ht => by
      have z1 : C.st (-1) ≠ (C.st 0).opp := fun e => by
        have := C.no_back (-1)
        rw [neg_add_cancel, e, Step.opp_opp] at this; exact this rfl
      have z2 : C.st (-1) ≠ (C.st 1).opp := fun e => by
        have s := C.U_succ (-1)
        rw [neg_add_cancel, C.U_zero, e] at s
        have o : ∀ a : Step, a.opp.vec + a.vec = 0 := by decide
        have : C.U (-1) = (C.st 1).vec := by
          have q := congrArg (· + (C.st 1).vec) s
          simp only [zero_add] at q
          rw [add_assoc, o, add_zero] at q; exact q.symm
        exact free _ this
      rw [C.vx_before, W0, W1, sub_zero]
      refine fwd_of (toE_step_ne _) ?_ ?_
      · have : (1-t) • u + t • v = (1-t) • u + t • v + (0:ℝ) • w := by module
        rw [this]
        refine ne3 uu vv ww uv uw vw ?_
        by_cases z : t = 0
        · left; rw [z]; norm_num
        · exact Or.inr (Or.inl z)
      · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_nonneg (mul_nonneg (by linarith [ht.2]) (inner_back z1)) (mul_nonneg ht.1 (inner_back z2)))
    (fun t ht => by
      have z1 : C.st 2 ≠ (C.st 1).opp := C.no_back 1
      have z2 : C.st 2 ≠ (C.st 0).opp := fun e => by
        have s := C.U_succ 2
        rw [C.U_two, e] at s
        have o : ∀ a b : Step, a.vec + b.vec + a.opp.vec = b.vec := by decide
        rw [o] at s
        exact free _ s
      have e3 : C.vx (((2:ℕ):ℤ)+1) - C.vx ((2:ℕ):ℤ) = toE (C.st 2).vec := C.vx_edge 2
      rw [e3, show ((2:ℕ):ℤ) = 2 by rfl, show (2:ℤ)-1 = 1 by rfl, W1, W2]
      have e2 : u + v - ((1-t) • u + t • v) = t • u + (1-t) • v + (0:ℝ) • w := by module
      rw [e2]
      refine fwd_of (ne3 uu vv ww uv uw vw ?_) (toE_step_ne _) ?_
      · by_cases z : t = 0
        · right; left; rw [z]; norm_num
        · exact Or.inl z
      · rw [real_inner_comm, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right]
        have a := inner_back z1
        have b := inner_back z2
        have : ⟪toE (C.st 2).vec, w⟫ * 0 = 0 := mul_zero _
        nlinarith [mul_nonneg ht.1 b, mul_nonneg (sub_nonneg.2 ht.2) a])
    (fun t ht x y a b c d e => by
      rw [form, form] at e
      obtain ⟨p, q, -⟩ := coords uu vv ww uv uw vw e
      have i := (flip_total t x a (by exact_mod_cast b)).1
      have j := (flip_total t y c (by exact_mod_cast d)).1
      linarith)
    (fun t ht x y x0 x2 y0 yn e => by
      rw [form, zero_smul, add_zero] at e
      exact C.flip_meet h free t ht x y x0 (by exact_mod_cast x2) (by exact_mod_cast y0) yn e)
  refine ⟨Q, hE, fun m => ?_⟩
  have n0 : (n:ℤ) ≠ 0 := by omega
  have a := Int.emod_nonneg m n0
  have vm : C.vx m = C.vx (m % n) := by rw [C.vx_eq, C.vx_eq, C.U_emod]
  rw [hQ]
  split
  · rename_i c2
    have : m % n = 0 ∨ m % n = 1 ∨ m % n = 2 := by
      have : m % n ≤ 2 := by exact_mod_cast c2
      omega
    rcases this with c | c | c
    · rw [if_neg (by omega), c, W0, vm, c, C.vx_zero]
    · rw [if_pos c, c, W1]; simp [hv]
    · rw [if_neg (by omega), c, W2, vm, c, v2]
  · rename_i c2
    rw [if_neg (by omega)]

/-- **Flipping a corner.** The first two edges are two sides of a square whose fourth corner is free. -/
theorem face_flip (IE : IsotopyExtensionThm) (h : (C.st 0).axis ≠ (C.st 1).axis)
    (free : ∀ m, C.U m ≠ (C.st 1).vec) : ∃ C' : Closed n,
      (∀ m : ℤ, C'.st m = if m % n = 0 then C.st 1 else if m % n = 1 then C.st 0 else C.st m) ∧
      (∀ m : ℤ, C'.U m = if m % n = 1 then (C.st 1).vec else C.U m) ∧
      C.link.Equiv C'.link := by
  have four := C.four_le
  have n0 : (n:ℤ) ≠ 0 := by omega
  obtain ⟨Q, hE, hQ⟩ := C.flip_arc IE h free
  -- the new polygon
  set r : ℤ → ℤ := fun m => m % n with hr
  set d : Int × Int × Int := (C.st 1).vec + -(C.st 0).vec with hd
  set V' : ℤ → Int × Int × Int := fun m => C.U m + if m % n = 1 then d else 0 with hV'
  set s' : ℤ → Step := fun m => if m % n = 0 then C.st 1 else if m % n = 1 then C.st 0 else C.st m with hs'
  have at1 : ∀ m : ℤ, m % n = 1 → V' m = (C.st 1).vec := fun m e => by
    simp only [hV', e, if_true]
    rw [← C.U_emod, e, C.U_one, hd]; abel
  have nx : ∀ m : ℤ, (m+1) % n = if m % n = (n:ℤ)-1 then 0 else m % n + 1 := fun m => by
    have a := Int.emod_nonneg m n0
    have b := Int.emod_lt_of_pos m (show (0:ℤ) < n by omega)
    rw [← Int.emod_add_emod]
    split
    · rw [show m % n + 1 = n by omega, Int.emod_self]
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  have four' : (4:ℤ) ≤ n := by exact_mod_cast four
  have succ : ∀ m, V' (m+1) = V' m + (s' m).vec := fun m => by
    simp only [hV', hs', nx m, C.U_succ]
    by_cases c0 : m % n = 0
    · rw [if_neg (show ¬m % n = (n:ℤ)-1 by omega), if_pos (show m % n + 1 = 1 by omega),
        if_neg (show ¬m % n = 1 by omega), if_pos c0, show C.st m = C.st 0 by rw [← C.st_emod, c0], hd]
      abel
    by_cases c1 : m % n = 1
    · rw [if_neg (show ¬m % n = (n:ℤ)-1 by omega), if_neg (show ¬m % n + 1 = 1 by omega), if_pos c1,
        if_neg c0, if_pos c1, show C.st m = C.st 1 by rw [← C.st_emod, c1], hd]
      abel
    have z : ¬(if m % n = (n:ℤ)-1 then (0:ℤ) else m % n + 1) = 1 := by split <;> omega
    rw [if_neg z, if_neg c1, if_neg c0, if_neg c1]; abel
  have per : ∀ m, V' (m + n) = V' m := fun m => by
    simp only [hV', C.U_per, Int.add_emod_right]
  have inj : ∀ a b, V' a = V' b → (n:ℤ) ∣ b - a := fun a b e => by
    by_cases ha : a % n = 1 <;> by_cases hb : b % n = 1
    · exact Int.ModEq.dvd (show a % (n:ℤ) = b % n by rw [ha, hb])
    · rw [at1 a ha] at e
      simp only [hV', if_neg hb, add_zero] at e
      exact absurd e.symm (free _)
    · rw [at1 b hb] at e
      simp only [hV', if_neg ha, add_zero] at e
      exact absurd e (free _)
    · simp only [hV', if_neg ha, if_neg hb, add_zero] at e
      exact C.U_dvd e
  have h0 : V' 0 = 0 := by simp [hV', C.U_zero]
  set C' := ofVerts n C.two_lt V' s' h0 succ per inj with hC'
  have C'U : ∀ m, C'.U m = if m % n = 1 then (C.st 1).vec else C.U m := fun m => by
    rw [hC', ofVerts_U]
    split
    · exact at1 m ‹_›
    · simp only [hV', if_neg ‹¬_›, add_zero]
  refine ⟨C', fun m => ?_, C'U, C.link_poly.trans (hE.trans (Link.Equiv.trans ?_ C'.link_poly.symm))⟩
  · have a := Int.emod_nonneg m n0
    change s' (((m : ZMod n)).val) = s' m
    rw [ZMod.val_intCast]
    simp only [hs', Int.emod_emod, C.st_emod]
  refine Q.equiv_translate C'.poly 0 fun m => ?_
  rw [add_zero, hQ]
  change C'.vx m = _
  rw [C'.vx_eq, C'U]
  split <;> rfl

end Closed
end Lattice
