/- The two moves that shorten the polygon: `face_cut` (three sides of a square by the fourth) and `box_cut`
(`a,b,c,-a,-b` by `c`); and `face_grow`, the reverse of `face_cut`. -/
import Lattice.Shorten

open Ropelength Real Set
open scoped RealInnerProductSpace

namespace Lattice
namespace Closed
variable {n : ℕ} [NeZero n] (C : Closed n)

/-- the polygon itself does not meet itself -/
theorem orig_meet (x y : ℝ) (x0 : 0 ≤ x) (xn : x ≤ n) (y0 : 0 ≤ y) (yn : y ≤ n)
    (e : Lattice.path C.vx x = Lattice.path C.vx y) : x = y ∨ (x = 0 ∧ y = n) ∨ (x = n ∧ y = 0) := by
  have nr : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨k, hk⟩ := C.poly.simple x y e
  have lo : (-1:ℝ) ≤ k := by nlinarith
  have hi : (k:ℝ) ≤ 1 := by nlinarith
  have lo' : (-1:ℤ) ≤ k := by exact_mod_cast lo
  have hi' : k ≤ 1 := by exact_mod_cast hi
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with h | h | h <;> subst h <;> push_cast at hk
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)

theorem path_start (V V' : ℤ → E3) (k : ℕ) (k0 : 0 < k) (h : ∀ j : ℤ, 0 ≤ j → j ≤ k → V j = V' j) (x : ℝ)
    (a : 0 ≤ x) (b : x ≤ k) : Lattice.path V x = Lattice.path V' x := by
  obtain ⟨m, m0, m1, hm⟩ := in_cell k k0 x a b
  rw [Lattice.path_cell _ m hm, Lattice.path_cell _ m hm, h m m0 (by omega), h (m+1) (by omega) (by omega)]

/-- `Closed.arc`, where at time zero the two conditions about self-intersection come from the polygon itself -/
theorem arc' (IE : IsotopyExtensionThm) (k : ℕ) (k0 : 0 < k) (kn : k < n) (W : ℝ → ℤ → E3)
    (cont : ∀ j, Continuous fun t => W t j) (start : ∀ j : ℤ, 0 ≤ j → j ≤ k → W 0 j = C.vx j)
    (w0 : ∀ t, W t 0 = C.vx 0) (wk : ∀ t, W t k = C.vx k)
    (ne : ∀ t ∈ I01, ∀ j : ℤ, 0 ≤ j → j < k → W t (j+1) - W t j ≠ 0)
    (fwd : ∀ t ∈ I01, ∀ j : ℤ, 0 ≤ j → j+1 < k → Poly.Fwd (W t (j+1) - W t j) (W t (j+2) - W t (j+1)))
    (fwd0 : ∀ t ∈ I01, Poly.Fwd (C.vx 0 - C.vx (-1)) (W t 1 - W t 0))
    (fwd1 : ∀ t ∈ I01, Poly.Fwd (W t k - W t (k-1)) (C.vx (k+1) - C.vx k))
    (inj : ∀ t ∈ I01, 0 < t → ∀ x y : ℝ, Lattice.path (W t) x = Lattice.path (W t) y → x = y)
    (meet : ∀ t ∈ I01, 0 < t → ∀ x y : ℝ, 0 ≤ x → x ≤ k → (k:ℝ) ≤ y → y ≤ n →
      Lattice.path (W t) x = Lattice.path C.vx y → (x = 0 ∧ y = n) ∨ (x = k ∧ y = k)) :
    ∃ Q : Poly n, C.poly.link.Equiv Q.link ∧
      ∀ m : ℤ, Q.V m = if m % n ≤ k then W 1 (m % n) else C.vx m := by
  have knr : (k:ℝ) < n := by exact_mod_cast kn
  have same : ∀ x : ℝ, 0 ≤ x → x ≤ k → Lattice.path (W 0) x = Lattice.path C.vx x :=
    fun x a b => path_start _ _ k k0 start x a b
  obtain ⟨Q, hQ, hE⟩ := C.arc IE k k0 kn W cont start w0 wk ne fwd fwd0 fwd1
    (fun t ht x y a b c d e => by
      rcases eq_or_lt_of_le ht.1 with z | z
      · subst z
        rw [same x a b, same y c d] at e
        rcases C.orig_meet x y a (by linarith) c (by linarith) e with h | ⟨-, h⟩ | ⟨h, -⟩
        exacts [h, by linarith, by linarith]
      · exact inj t ht z x y e)
    (fun t ht x y a b c d e => by
      rcases eq_or_lt_of_le ht.1 with z | z
      · subst z
        rw [same x a b] at e
        have k0' : (0:ℝ) < k := by exact_mod_cast k0
        rcases C.orig_meet x y a (by linarith) (by linarith) d e with h | h | ⟨h, -⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl h
        · linarith
      · exact meet t ht z x y a b c d e)
  exact ⟨Q, hE, hQ⟩

/-! ### Three sides of a square by the fourth -/

def cutX (t : ℝ) (j : ℤ) : ℝ := if j = 1 ∨ j = 2 then 1 - t else 0
noncomputable def cutY (t : ℝ) (j : ℤ) : ℝ :=
  if j ≤ 0 then j else if j = 1 then t/3 else if j = 2 then 1 - t/3 else j - 2

theorem cutY_mono (t : ℝ) (t0 : 0 < t) (t1 : t ≤ 1) : StrictMono (cutY t) :=
  strictMono_int_of_lt_succ fun j => by
    have : j < -1 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ 2 < j := by omega
    rcases this with h | h | h | h | h | h
    · simp only [cutY, if_pos (show j ≤ 0 by omega), if_pos (show j+1 ≤ 0 by omega)]; push_cast; linarith
    · subst h; norm_num [cutY]
    · subst h; norm_num [cutY]; linarith
    · subst h; norm_num [cutY]; linarith
    · subst h; norm_num [cutY]; linarith
    · simp only [cutY, if_neg (show ¬j ≤ 0 by omega), if_neg (show ¬j+1 ≤ 0 by omega),
        if_neg (show j ≠ 1 by omega), if_neg (show j+1 ≠ 1 by omega), if_neg (show j ≠ 2 by omega),
        if_neg (show j+1 ≠ 2 by omega)]
      push_cast; linarith

theorem cut_arc (IE : IsotopyExtensionThm) (h : (C.st 0).axis ≠ (C.st 1).axis) (h2 : C.st 2 = (C.st 0).opp)
    (big : 4 < n) : ∃ Q : Poly n, C.poly.link.Equiv Q.link ∧
      ∀ m : ℤ, Q.V m = if m % n ≤ 3 then (((m % n : ℤ) : ℝ) / 3) • toE (C.st 1).vec else C.vx m := by
  have big' : (4:ℤ) < n := by exact_mod_cast big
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
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℤ → E3, ∀ t j, W t j = cutX t j • u + cutY t j • v + (0:ℝ) • w :=
    ⟨_, fun _ _ => rfl⟩
  have U3 : C.U 3 = (C.st 1).vec := by
    have s := C.U_succ 2
    have o : ∀ a b : Step, a.vec + b.vec + a.opp.vec = b.vec := by decide
    rwa [C.U_two, h2, o] at s
  have v1 : C.vx 1 = u := by rw [C.vx_eq, C.U_one]
  have v2 : C.vx 2 = u + v := by rw [C.vx_eq, C.U_two, toE_add]
  have v3 : C.vx 3 = v := by rw [C.vx_eq, U3]
  have W0 : ∀ t, W t 0 = 0 := fun t => by norm_num [hW, cutX, cutY]
  have W1 : ∀ t, W t 1 = (1-t) • u + (t/3) • v + (0:ℝ) • w := fun t => by norm_num [hW, cutX, cutY]
  have W2 : ∀ t, W t 2 = (1-t) • u + (1-t/3) • v + (0:ℝ) • w := fun t => by norm_num [hW, cutX, cutY]
  have W3 : ∀ t, W t 3 = v := fun t => by norm_num [hW, cutX, cutY]
  have E0 : ∀ t, W t 1 - W t 0 = (1-t) • u + (t/3) • v + (0:ℝ) • w := fun t => by rw [W0, W1, sub_zero]
  have E1 : ∀ t, W t 2 - W t 1 = (0:ℝ) • u + (1-2*t/3) • v + (0:ℝ) • w := fun t => by rw [W1, W2]; module
  have E2 : ∀ t, W t 3 - W t 2 = (-(1-t)) • u + (t/3) • v + (0:ℝ) • w := fun t => by rw [W2, W3]; module
  have n0 : ∀ t ∈ I01, W t 1 - W t 0 ≠ 0 ∧ W t 2 - W t 1 ≠ 0 ∧ W t 3 - W t 2 ≠ 0 := fun t ht => by
    rw [E0, E1, E2]
    refine ⟨ne3 uu vv ww uv uw vw ?_, ne3 uu vv ww uv uw vw (Or.inr (Or.inl (by linarith [ht.2]))),
      ne3 uu vv ww uv uw vw ?_⟩
    · by_cases z : t = 0
      · left; rw [z]; norm_num
      · exact Or.inr (Or.inl (by intro h; apply z; linarith))
    · by_cases z : t = 0
      · left; rw [z]; norm_num
      · exact Or.inr (Or.inl (by intro h; apply z; linarith))
  have form : ∀ t x, Lattice.path (W t) x = Lattice.path (cutX t) x • u + Lattice.path (cutY t) x • v + (0:ℝ) • w := by
    intro t x
    rw [show W t = fun j => cutX t j • u + cutY t j • v + (0:ℝ) • w from funext (hW t),
      Lattice.path_comb (cutX t) (cutY t) (fun _ => 0) u v w x]
    congr 2
    unfold Lattice.path; simp
  have mono : ∀ t ∈ I01, 0 < t → StrictMono (Lattice.path (cutY t)) := fun t ht t0 =>
    Lattice.path_strictMono _ (cutY_mono t t0 ht.2)
  have at_int : ∀ (t : ℝ) (j : ℤ) (x : ℝ), x = j → Lattice.path (cutY t) x = cutY t j := fun t j x h => by
    rw [h, Lattice.path_int]
  obtain ⟨Q, hE, hQ⟩ := C.arc' IE 3 (by omega) (by omega) W
    (fun j => by simp only [hW, cutX, cutY]; split_ifs <;> fun_prop)
    (fun j a b => by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with q | q | q | q <;> subst q
      · rw [W0, C.vx_zero]
      · rw [W1, v1]; norm_num
      · rw [W2, v2]; norm_num
      · rw [W3, v3])
    (fun t => by rw [W0, C.vx_zero]) (fun t => by rw [show ((3:ℕ):ℤ) = 3 by rfl, W3, v3])
    (fun t ht j a b => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with q | q | q <;> subst q
      exacts [(n0 t ht).1, (n0 t ht).2.1, (n0 t ht).2.2])
    (fun t ht j a b => by
      have : j = 0 ∨ j = 1 := by omega
      have nn := n0 t ht
      have s : (0:ℝ) ≤ (t/3) * (1-2*t/3) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
      rcases this with q | q <;> subst q
      · refine fwd_of nn.1 nn.2.1 ?_
        show 0 ≤ ⟪W t 1 - W t 0, W t 2 - W t 1⟫
        rw [E0, E1, inner3 uu vv ww uv uw vw]; linarith
      · refine fwd_of nn.2.1 nn.2.2 ?_
        show 0 ≤ ⟪W t 2 - W t 1, W t 3 - W t 2⟫
        rw [E1, E2, inner3 uu vv ww uv uw vw]; linarith)
    (fun t ht => by
      have z1 : C.st (-1) ≠ (C.st 0).opp := fun e => by
        have := C.no_back (-1)
        rw [neg_add_cancel, e, Step.opp_opp] at this; exact this rfl
      have z2 : C.st (-1) ≠ (C.st 1).opp := fun e => by
        have s := C.U_succ (-1)
        rw [neg_add_cancel, C.U_zero, e] at s
        have o : ∀ a : Step, a.opp.vec + a.vec = 0 := by decide
        have q : C.U (-1) = C.U 3 := by
          have q := congrArg (· + (C.st 1).vec) s
          simp only [zero_add] at q
          rw [add_assoc, o, add_zero] at q; rw [U3]; exact q.symm
        have := C.U_pin q (by omega) (by omega)
        omega
      rw [C.vx_before]
      refine fwd_of (toE_step_ne _) (n0 t ht).1 ?_
      rw [E0, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, zero_mul, add_zero]
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) (inner_back z1))
        (mul_nonneg (by linarith [ht.1]) (inner_back z2)))
    (fun t ht => by
      have z1 : C.st 3 ≠ ((C.st 0).opp).opp := h2 ▸ C.no_back 2
      have z2 : C.st 3 ≠ (C.st 1).opp := fun e => by
        have s := C.U_succ 3
        have o : ∀ a : Step, a.vec + a.opp.vec = 0 := by decide
        rw [U3, e, o, ← C.U_zero] at s
        have := C.U_pin s (by omega) (by omega)
        omega
      have e3 : C.vx (((3:ℕ):ℤ)+1) - C.vx ((3:ℕ):ℤ) = toE (C.st 3).vec := C.vx_edge 3
      rw [e3, show ((3:ℕ):ℤ) = 3 by rfl, show (3:ℤ)-1 = 2 by rfl]
      refine fwd_of (n0 t ht).2.2 (toE_step_ne _) ?_
      rw [E2, real_inner_comm, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, zero_mul, add_zero]
      have a := inner_back z1
      have o : ∀ a : Step, a.opp.vec = (-1:ℤ) • a.vec := vec_opp'
      have neg : toE (C.st 0).opp.vec = -u := by
        rw [hu, eq_neg_iff_add_eq_zero, ← toE_add]
        have z : ∀ a : Step, a.opp.vec + a.vec = 0 := by decide
        rw [z, toE_zero]
      rw [neg, inner_neg_right] at a
      rw [neg_mul, ← mul_neg]
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) a)
        (mul_nonneg (by linarith [ht.1]) (inner_back z2)))
    (fun t ht t0 x y e => by
      rw [form, form] at e
      exact (mono t ht t0).injective (coords uu vv ww uv uw vw e).2.1)
    (fun t ht t0 x y x0 x3 y0 yn e => by
      have x3' : x ≤ 3 := by exact_mod_cast x3
      have y3 : (3:ℝ) ≤ y := by exact_mod_cast y0
      have Yx : 0 ≤ Lattice.path (cutY t) x ∧ Lattice.path (cutY t) x ≤ 1 := by
        have a := (mono t ht t0).monotone x0
        have b := (mono t ht t0).monotone x3'
        rw [at_int t 0 0 (by simp)] at a
        rw [at_int t 3 3 (by simp)] at b
        norm_num [cutY] at a b
        exact ⟨a, b⟩
      have Xx : 0 ≤ Lattice.path (cutX t) x ∧ Lattice.path (cutX t) x ≤ 1 := by
        obtain ⟨m, m0, m1, hm⟩ := in_cell 3 (by omega) x x0 x3
        have bx : ∀ j, 0 ≤ cutX t j ∧ cutX t j ≤ 1 := fun j => by
          unfold cutX; split_ifs <;> constructor <;> linarith [ht.1, ht.2]
        exact Lattice.path_mem (cutX t) 0 1 x m hm (bx _).1 (bx _).2 (bx _).1 (bx _).2
      rw [form] at e
      rcases lt_or_eq_of_le yn with d | d
      swap
      · subst d
        rw [C.path_n] at e
        have e' : Lattice.path (cutX t) x • u + Lattice.path (cutY t) x • v + (0:ℝ) • w
            = (0:ℝ) • u + (0:ℝ) • v + (0:ℝ) • w := by rw [e]; simp
        have q := (coords uu vv ww uv uw vw e').2.1
        have : x = 0 := (mono t ht t0).injective (by rw [q, at_int t 0 0 (by simp)]; norm_num [cutY])
        exact Or.inl ⟨this, rfl⟩
      obtain ⟨m, l, m0, m1, l0, l1, ym, ep⟩ := C.rest_point y 3 y0 d
      rw [ep] at e
      have E : toE (C.U m) + l • toE (C.st m).vec = toE 0 + Lattice.path (cutX t) x • toE (C.st 0).vec
          + Lattice.path (cutY t) x • toE (C.st 1).vec + (0:ℝ) • toE c.vec := by
        rw [toE_zero, zero_add]; exact e.symm
      obtain ⟨i, j, k, hi, hj, hk, hA, rest⟩ := meet_cube 0 (C.U m) (C.st 0) (C.st 1) c (C.st m) h ca.symm cb.symm l
        _ _ 0 l0 l1 Xx.1 Xx.2 Yx.1 Yx.2 le_rfl zero_le_one E
      have zk : ∀ k : ℤ, (0:ℝ) = k → k = 0 := fun k h => by exact_mod_cast h.symm
      -- a corner of the square that is a vertex with number in `[3, n]`
      have corner : ∀ (i j : ℤ), (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) → ∀ m' : ℤ,
          C.U m' = corner3 0 (C.st 0) (C.st 1) c i j 0 → 3 ≤ m' → m' ≤ n →
          (m' = 3 ∧ i = 0 ∧ j = 1) ∨ (m' = n ∧ i = 0 ∧ j = 0) := by
        intro i j hi hj m' e a b
        unfold corner3 at e
        rcases hi with hi | hi <;> rcases hj with hj | hj <;> subst hi hj <;>
          simp only [zero_smul, one_smul, add_zero, zero_add] at e
        · rcases lt_or_eq_of_le b with b | b
          · rw [← C.U_zero] at e
            have := C.U_pin e (by omega) (by omega); omega
          · exact Or.inr ⟨b, rfl, rfl⟩
        · rw [← U3] at e
          exact Or.inl ⟨C.U_pin e (by omega) (by omega), rfl, rfl⟩
        · rw [← C.U_one] at e
          have := C.U_pin e (by omega) (by omega); omega
        · rw [← C.U_two] at e
          have := C.U_pin e (by omega) (by omega); omega
      have m0' : (3:ℤ) ≤ m := by exact_mod_cast m0
      rcases rest with ⟨lz, px, py, pz⟩ | ⟨lp, i', j', k', hi', hj', hk', hB, side⟩
      · have k0 := zk k pz
        subst k0
        rcases corner i j hi hj m hA m0' m1.le with ⟨m2, -, j1⟩ | ⟨m2, -, -⟩
        swap
        · omega
        right
        rw [j1] at py
        have : x = 3 := (mono t ht t0).injective (by rw [py, at_int t 3 3 (by simp)]; norm_num [cutY])
        exact ⟨by exact_mod_cast this, by rw [ym, m2, lz]; norm_num⟩
      · exfalso
        have hB' : C.U (m+1) = corner3 0 (C.st 0) (C.st 1) c i' j' k' := by rw [C.U_succ]; exact hB
        rcases side with ⟨-, -, -, z0, -⟩ | ⟨-, pz, kk⟩
        · exact lt_irrefl _ z0
        have k0 := zk k pz
        subst k0
        rw [kk] at hB'
        rcases corner i j hi hj m hA m0' m1.le with ⟨m2, -, -⟩ | ⟨m2, -, -⟩
        swap
        · omega
        rcases corner i' j' hi' hj' (m+1) hB' (by omega) (by omega) with ⟨q, -, -⟩ | ⟨q, -, -⟩ <;> omega)
  refine ⟨Q, hE, fun m => ?_⟩
  rw [hQ]
  have a := Int.emod_nonneg m (show (n:ℤ) ≠ 0 by omega)
  split
  swap
  · rename_i c2
    rw [if_neg (by omega)]
  rename_i c2
  have c3 : m % n ≤ 3 := by exact_mod_cast c2
  rw [if_pos c3]
  have : m % n = 0 ∨ m % n = 1 ∨ m % n = 2 ∨ m % n = 3 := by omega
  rcases this with q | q | q | q <;> rw [q]
  · rw [W0]; simp
  · rw [W1]; norm_num
  · rw [W2, sub_self, zero_smul, zero_add, zero_smul, add_zero]; congr 1; norm_num
  · rw [W3]; norm_num [hv]

/-- **Three sides of a square are replaced by the fourth.** -/
theorem face_cut (IE : IsotopyExtensionThm) (h : (C.st 0).axis ≠ (C.st 1).axis) (h2 : C.st 2 = (C.st 0).opp)
    (big : 4 < n) (M : ℕ) [NeZero M] (hM : M + 2 = n) : ∃ C' : Closed M,
      (∀ j : ℕ, j < M → C'.st j = if j = 0 then C.st 1 else C.st (j+2)) ∧ C.link.Equiv C'.link := by
  obtain ⟨Q, hE, hQ⟩ := C.cut_arc IE h h2 big
  have U3 : C.U ((3:ℕ):ℤ) = (C.st 1).vec := by
    have s := C.U_succ 2
    have o : ∀ a b : Step, a.vec + b.vec + a.opp.vec = b.vec := by decide
    rwa [C.U_two, h2, o] at s
  obtain ⟨C', h1, h3⟩ := C.contract 3 M (by omega) (by omega) (by omega) (C.st 1) U3 Q (by exact_mod_cast hQ)
  refine ⟨C', fun j hj => ?_, C.link_poly.trans (hE.trans h3)⟩
  rw [h1 j hj]
  congr 2
  push_cast; ring

/-! ### Five sides of a cube by one -/

def boxX (t : ℝ) (j : ℤ) : ℝ := if j = 1 ∨ j = 2 ∨ j = 3 then 1 - t else 0
def boxY (t : ℝ) (j : ℤ) : ℝ := if j = 2 ∨ j = 3 ∨ j = 4 then 1 - t else 0
noncomputable def boxZ (t : ℝ) (j : ℤ) : ℝ :=
  if j ≤ 0 then j else if j ≤ 2 then t * j / 5 else if j ≤ 5 then 1 - t + t * j / 5 else j - 4

theorem boxZ_mono (t : ℝ) (t0 : 0 < t) (t1 : t ≤ 1) : StrictMono (boxZ t) :=
  strictMono_int_of_lt_succ fun j => by
    have : j < -1 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 5 < j := by omega
    rcases this with h | h | h | h | h | h | h | h | h
    · simp only [boxZ, if_pos (show j ≤ 0 by omega), if_pos (show j+1 ≤ 0 by omega)]; push_cast; linarith
    · subst h; norm_num [boxZ]
    · subst h; norm_num [boxZ]; linarith
    · subst h; norm_num [boxZ]; linarith
    · subst h; norm_num [boxZ]; linarith
    · subst h; norm_num [boxZ]; linarith
    · subst h; norm_num [boxZ]; linarith
    · subst h; norm_num [boxZ]
    · simp only [boxZ, if_neg (show ¬j ≤ 0 by omega), if_neg (show ¬j+1 ≤ 0 by omega),
        if_neg (show ¬j ≤ 2 by omega), if_neg (show ¬j+1 ≤ 2 by omega), if_neg (show ¬j ≤ 5 by omega),
        if_neg (show ¬j+1 ≤ 5 by omega)]
      push_cast; linarith

theorem box_arc (IE : IsotopyExtensionThm) (ab : (C.st 0).axis ≠ (C.st 1).axis) (ac : (C.st 0).axis ≠ (C.st 2).axis)
    (bc : (C.st 1).axis ≠ (C.st 2).axis) (h3 : C.st 3 = (C.st 0).opp) (h4 : C.st 4 = (C.st 1).opp) (big : 6 < n) :
    ∃ Q : Poly n, C.poly.link.Equiv Q.link ∧
      ∀ m : ℤ, Q.V m = if m % n ≤ 5 then (((m % n : ℤ) : ℝ) / 5) • toE (C.st 2).vec else C.vx m := by
  have big' : (6:ℤ) < n := by exact_mod_cast big
  set u := toE (C.st 0).vec with hu
  set v := toE (C.st 1).vec with hv
  set w := toE (C.st 2).vec with hw
  have uu : ⟪u, u⟫ = 1 := inner_step _
  have vv : ⟪v, v⟫ = 1 := inner_step _
  have ww : ⟪w, w⟫ = 1 := inner_step _
  have uv : ⟪u, v⟫ = 0 := inner_perp ab
  have uw : ⟪u, w⟫ = 0 := inner_perp ac
  have vw : ⟪v, w⟫ = 0 := inner_perp bc
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℤ → E3, ∀ t j, W t j = boxX t j • u + boxY t j • v + boxZ t j • w :=
    ⟨_, fun _ _ => rfl⟩
  have o1 : ∀ a b c : Step, a.vec + b.vec + c.vec + a.opp.vec = b.vec + c.vec := by decide
  have o2 : ∀ b c : Step, b.vec + c.vec + b.opp.vec = c.vec := by decide
  have U3 : C.U 3 = (C.st 0).vec + (C.st 1).vec + (C.st 2).vec := by
    have s := C.U_succ 2
    rwa [C.U_two] at s
  have U4 : C.U 4 = (C.st 1).vec + (C.st 2).vec := by
    have s := C.U_succ 3
    rwa [U3, h3, o1] at s
  have U5 : C.U 5 = (C.st 2).vec := by
    have s := C.U_succ 4
    rwa [U4, h4, o2] at s
  have v1 : C.vx 1 = u := by rw [C.vx_eq, C.U_one]
  have v2 : C.vx 2 = u + v := by rw [C.vx_eq, C.U_two, toE_add]
  have v3 : C.vx 3 = u + v + w := by rw [C.vx_eq, U3, toE_add, toE_add]
  have v4 : C.vx 4 = v + w := by rw [C.vx_eq, U4, toE_add]
  have v5 : C.vx 5 = w := by rw [C.vx_eq, U5]
  have W0 : ∀ t, W t 0 = 0 := fun t => by norm_num [hW, boxX, boxY, boxZ]
  have W1 : ∀ t, W t 1 = (1-t) • u + (0:ℝ) • v + (t/5) • w := fun t => by norm_num [hW, boxX, boxY, boxZ]
  have W2 : ∀ t, W t 2 = (1-t) • u + (1-t) • v + (t*2/5) • w := fun t => by norm_num [hW, boxX, boxY, boxZ]
  have W3 : ∀ t, W t 3 = (1-t) • u + (1-t) • v + (1-t+t*3/5) • w := fun t => by
    norm_num [hW, boxX, boxY, boxZ]
  have W4 : ∀ t, W t 4 = (0:ℝ) • u + (1-t) • v + (1-t+t*4/5) • w := fun t => by
    norm_num [hW, boxX, boxY, boxZ]
  have W5 : ∀ t, W t 5 = w := fun t => by norm_num [hW, boxX, boxY, boxZ]
  have E0 : ∀ t, W t 1 - W t 0 = (1-t) • u + (0:ℝ) • v + (t/5) • w := fun t => by rw [W0, W1, sub_zero]
  have E1 : ∀ t, W t 2 - W t 1 = (0:ℝ) • u + (1-t) • v + (t/5) • w := fun t => by rw [W1, W2]; module
  have E2 : ∀ t, W t 3 - W t 2 = (0:ℝ) • u + (0:ℝ) • v + (1-t*4/5) • w := fun t => by rw [W2, W3]; module
  have E3' : ∀ t, W t 4 - W t 3 = (-(1-t)) • u + (0:ℝ) • v + (t/5) • w := fun t => by rw [W3, W4]; module
  have E4 : ∀ t, W t 5 - W t 4 = (0:ℝ) • u + (-(1-t)) • v + (t/5) • w := fun t => by rw [W4, W5]; module
  have side : ∀ t : ℝ, t ∈ I01 → 1 - t ≠ 0 ∨ t / 5 ≠ 0 := fun t ht => by
    by_cases z : t = 0
    · left; rw [z]; norm_num
    · exact Or.inr (by intro h; apply z; linarith)
  have n0 : ∀ t ∈ I01, ∀ j : ℤ, 0 ≤ j → j < 5 → W t (j+1) - W t j ≠ 0 := fun t ht j a b => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with q | q | q | q | q <;> subst q
    · show W t 1 - W t 0 ≠ 0
      rw [E0]
      exact ne3 uu vv ww uv uw vw ((side t ht).imp_right Or.inr)
    · show W t 2 - W t 1 ≠ 0
      rw [E1]
      exact ne3 uu vv ww uv uw vw (Or.inr (side t ht))
    · show W t 3 - W t 2 ≠ 0
      rw [E2]
      exact ne3 uu vv ww uv uw vw (Or.inr (Or.inr (by linarith [ht.2])))
    · show W t 4 - W t 3 ≠ 0
      rw [E3']
      exact ne3 uu vv ww uv uw vw ((side t ht).imp (neg_ne_zero.2) Or.inr)
    · show W t 5 - W t 4 ≠ 0
      rw [E4]
      exact ne3 uu vv ww uv uw vw (Or.inr ((side t ht).imp_left (neg_ne_zero.2)))
  have form : ∀ t x, Lattice.path (W t) x
      = Lattice.path (boxX t) x • u + Lattice.path (boxY t) x • v + Lattice.path (boxZ t) x • w := by
    intro t x
    rw [show W t = fun j => boxX t j • u + boxY t j • v + boxZ t j • w from funext (hW t),
      Lattice.path_comb (boxX t) (boxY t) (boxZ t) u v w x]
  have mono : ∀ t ∈ I01, 0 < t → StrictMono (Lattice.path (boxZ t)) := fun t ht t0 =>
    Lattice.path_strictMono _ (boxZ_mono t t0 ht.2)
  have at_int : ∀ (t : ℝ) (j : ℤ) (x : ℝ), x = j → Lattice.path (boxZ t) x = boxZ t j := fun t j x h => by
    rw [h, Lattice.path_int]
  obtain ⟨Q, hE, hQ⟩ := C.arc' IE 5 (by omega) (by omega) W
    (fun j => by simp only [hW, boxX, boxY, boxZ]; split_ifs <;> fun_prop)
    (fun j a b => by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with q | q | q | q | q | q <;> subst q
      · rw [W0, C.vx_zero]
      · rw [W1, v1]; norm_num
      · rw [W2, v2]; norm_num
      · rw [W3, v3]; norm_num
      · rw [W4, v4]; norm_num
      · rw [W5, v5])
    (fun t => by rw [W0, C.vx_zero]) (fun t => by rw [show ((5:ℕ):ℤ) = 5 by rfl, W5, v5])
    (fun t ht j a b => n0 t ht j a (by exact_mod_cast b))
    (fun t ht j a b => by
      have b' : j + 1 < 5 := by exact_mod_cast b
      refine fwd_of (n0 t ht j a (by omega)) ?_ ?_
      · rw [show j + 2 = j + 1 + 1 by ring]; exact n0 t ht (j+1) (by omega) b'
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      have s : (0:ℝ) ≤ t/5 := by linarith [ht.1]
      have s2 : (0:ℝ) ≤ 1-t*4/5 := by linarith [ht.2]
      have p1 := mul_nonneg s s
      have p2 := mul_nonneg s s2
      rcases this with q | q | q | q <;> subst q
      · show 0 ≤ ⟪W t 1 - W t 0, W t 2 - W t 1⟫
        rw [E0, E1, inner3 uu vv ww uv uw vw]; linarith
      · show 0 ≤ ⟪W t 2 - W t 1, W t 3 - W t 2⟫
        rw [E1, E2, inner3 uu vv ww uv uw vw]; linarith
      · show 0 ≤ ⟪W t 3 - W t 2, W t 4 - W t 3⟫
        rw [E2, E3', inner3 uu vv ww uv uw vw]; linarith
      · show 0 ≤ ⟪W t 4 - W t 3, W t 5 - W t 4⟫
        rw [E3', E4, inner3 uu vv ww uv uw vw]; linarith)
    (fun t ht => by
      have z1 : C.st (-1) ≠ (C.st 0).opp := fun e => by
        have := C.no_back (-1)
        rw [neg_add_cancel, e, Step.opp_opp] at this; exact this rfl
      have z2 : C.st (-1) ≠ (C.st 2).opp := fun e => by
        have s := C.U_succ (-1)
        rw [neg_add_cancel, C.U_zero, e] at s
        have o : ∀ a : Step, a.opp.vec + a.vec = 0 := by decide
        have q : C.U (-1) = C.U 5 := by
          have q := congrArg (· + (C.st 2).vec) s
          simp only [zero_add] at q
          rw [add_assoc, o, add_zero] at q; rw [U5]; exact q.symm
        have := C.U_pin q (by omega) (by omega)
        omega
      rw [C.vx_before]
      refine fwd_of (toE_step_ne _) (n0 t ht 0 le_rfl (by omega)) ?_
      show 0 ≤ ⟪_, W t 1 - W t 0⟫
      rw [E0, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, zero_mul, add_zero]
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) (inner_back z1))
        (mul_nonneg (by linarith [ht.1]) (inner_back z2)))
    (fun t ht => by
      have z1 : C.st 5 ≠ ((C.st 1).opp).opp := h4 ▸ C.no_back 4
      have z2 : C.st 5 ≠ (C.st 2).opp := fun e => by
        have s := C.U_succ 5
        have o : ∀ a : Step, a.vec + a.opp.vec = 0 := by decide
        rw [U5, e, o, ← C.U_zero] at s
        have := C.U_pin s (by omega) (by omega)
        omega
      have e3 : C.vx (((5:ℕ):ℤ)+1) - C.vx ((5:ℕ):ℤ) = toE (C.st 5).vec := C.vx_edge 5
      rw [e3, show ((5:ℕ):ℤ) = 5 by rfl, show (5:ℤ)-1 = 4 by rfl]
      refine fwd_of (n0 t ht 4 (by omega) (by omega)) (toE_step_ne _) ?_
      show 0 ≤ ⟪W t 5 - W t 4, _⟫
      rw [E4, real_inner_comm, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, zero_mul, zero_add]
      have a := inner_back z1
      have neg : toE (C.st 1).opp.vec = -v := by
        rw [hv, eq_neg_iff_add_eq_zero, ← toE_add]
        have z : ∀ a : Step, a.opp.vec + a.vec = 0 := by decide
        rw [z, toE_zero]
      rw [neg, inner_neg_right] at a
      rw [neg_mul, ← mul_neg]
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) a)
        (mul_nonneg (by linarith [ht.1]) (inner_back z2)))
    (fun t ht t0 x y e => by
      rw [form, form] at e
      exact (mono t ht t0).injective (coords uu vv ww uv uw vw e).2.2)
    (fun t ht t0 x y x0 x5 y0 yn e => by
      have x5' : x ≤ 5 := by exact_mod_cast x5
      have y5 : (5:ℝ) ≤ y := by exact_mod_cast y0
      have Zx : 0 ≤ Lattice.path (boxZ t) x ∧ Lattice.path (boxZ t) x ≤ 1 := by
        have a := (mono t ht t0).monotone x0
        have b := (mono t ht t0).monotone x5'
        rw [at_int t 0 0 (by simp)] at a
        rw [at_int t 5 5 (by simp)] at b
        norm_num [boxZ] at a b
        exact ⟨a, b⟩
      have z_start : Lattice.path (boxZ t) x = 0 → x = 0 := fun q =>
        (mono t ht t0).injective (by rw [q, at_int t 0 0 (by simp)]; norm_num [boxZ])
      have z_end : Lattice.path (boxZ t) x = 1 → x = 5 := fun q =>
        (mono t ht t0).injective (by rw [q, at_int t 5 5 (by simp)]; norm_num [boxZ])
      -- the two other coordinates stay below one
      have XY : (0 ≤ Lattice.path (boxX t) x ∧ Lattice.path (boxX t) x ≤ 1 - t) ∧
          (0 ≤ Lattice.path (boxY t) x ∧ Lattice.path (boxY t) x ≤ 1 - t) := by
        obtain ⟨m, m0, m1, hm⟩ := in_cell 5 (by omega) x x0 x5
        have bx : ∀ j, 0 ≤ boxX t j ∧ boxX t j ≤ 1 - t := fun j => by
          unfold boxX; split_ifs <;> constructor <;> linarith [ht.1, ht.2]
        have by' : ∀ j, 0 ≤ boxY t j ∧ boxY t j ≤ 1 - t := fun j => by
          unfold boxY; split_ifs <;> constructor <;> linarith [ht.1, ht.2]
        exact ⟨Lattice.path_mem (boxX t) 0 (1-t) x m hm (bx _).1 (bx _).2 (bx _).1 (bx _).2,
          Lattice.path_mem (boxY t) 0 (1-t) x m hm (by' _).1 (by' _).2 (by' _).1 (by' _).2⟩
      obtain ⟨⟨X0, X1⟩, Y0, Y1⟩ := XY
      rw [form] at e
      rcases lt_or_eq_of_le yn with d | d
      swap
      · subst d
        rw [C.path_n] at e
        have e' : Lattice.path (boxX t) x • u + Lattice.path (boxY t) x • v + Lattice.path (boxZ t) x • w
            = (0:ℝ) • u + (0:ℝ) • v + (0:ℝ) • w := by rw [e]; simp
        exact Or.inl ⟨z_start (coords uu vv ww uv uw vw e').2.2, rfl⟩
      obtain ⟨m, l, m0, m1, l0, l1, ym, ep⟩ := C.rest_point y 5 y0 d
      rw [ep] at e
      have E : toE (C.U m) + l • toE (C.st m).vec = toE 0 + Lattice.path (boxX t) x • toE (C.st 0).vec
          + Lattice.path (boxY t) x • toE (C.st 1).vec + Lattice.path (boxZ t) x • toE (C.st 2).vec := by
        rw [toE_zero, zero_add]; exact e.symm
      obtain ⟨i, j, k, hi, hj, hk, hA, rest⟩ := meet_cube 0 (C.U m) (C.st 0) (C.st 1) (C.st 2) (C.st m) ab ac bc l
        _ _ _ l0 l1 X0 (by linarith) Y0 (by linarith) Zx.1 Zx.2 E
      have low : ∀ (i : ℤ) (p : ℝ), (i = 0 ∨ i = 1) → p ≤ 1 - t → p = i → i = 0 := fun i p hi a b => by
        rcases hi with h | h
        · exact h
        · rw [h] at b; push_cast at b; linarith
      -- an end of the cube edge from `p` to `p + c` that is a vertex with number in `[5, n]`
      have corner : ∀ (k : ℤ), (k = 0 ∨ k = 1) → ∀ m' : ℤ,
          C.U m' = corner3 0 (C.st 0) (C.st 1) (C.st 2) 0 0 k → 5 ≤ m' → m' ≤ n →
          (m' = 5 ∧ k = 1) ∨ (m' = n ∧ k = 0) := by
        intro k hk m' e a b
        unfold corner3 at e
        rcases hk with hk | hk <;> subst hk <;> simp only [zero_smul, one_smul, add_zero, zero_add] at e
        · rcases lt_or_eq_of_le b with b | b
          · rw [← C.U_zero] at e
            have := C.U_pin e (by omega) (by omega); omega
          · exact Or.inr ⟨b, rfl⟩
        · rw [← U5] at e
          exact Or.inl ⟨C.U_pin e (by omega) (by omega), rfl⟩
      have m0' : (5:ℤ) ≤ m := by exact_mod_cast m0
      rcases rest with ⟨lz, px, py, pz⟩ | ⟨lp, i', j', k', hi', hj', hk', hB, side⟩
      · have i0 := low i _ hi X1 px
        have j0 := low j _ hj Y1 py
        subst i0 j0
        rcases corner k hk m hA m0' m1.le with ⟨m2, k1⟩ | ⟨m2, -⟩
        swap
        · omega
        right
        rw [k1] at pz
        have : x = 5 := z_end (by exact_mod_cast pz)
        exact ⟨by exact_mod_cast this, by rw [ym, m2, lz]; norm_num⟩
      · exfalso
        have hB' : C.U (m+1) = corner3 0 (C.st 0) (C.st 1) (C.st 2) i' j' k' := by rw [C.U_succ]; exact hB
        rcases side with ⟨-, px, py, -, -, ii, jj⟩ | ⟨ax, pz, kk⟩
        · have i0 := low i _ hi X1 px
          have j0 := low j _ hj Y1 py
          subst i0 j0
          subst ii jj
          rcases corner k hk m hA m0' m1.le with ⟨m2, k1⟩ | ⟨m2, -⟩
          swap
          · omega
          rcases corner k' hk' (m+1) hB' (by omega) (by omega) with ⟨q, -⟩ | ⟨q, -⟩ <;> omega
        -- the edge is level: then the moving point is an end of the arc, which is a lattice point
        have ends : (k = 0 ∨ k = 1) → Lattice.path (boxX t) x = 0 ∧ Lattice.path (boxY t) x = 0 := by
          intro hk
          have : x = 0 ∨ x = 5 := by
            rcases hk with h | h <;> rw [h] at pz <;> push_cast at pz
            · exact Or.inl (z_start pz)
            · exact Or.inr (z_end pz)
          rcases this with q | q
          · rw [q, show (0:ℝ) = ((0:ℤ):ℝ) by simp, Lattice.path_int, Lattice.path_int]; simp [boxX, boxY]
          · rw [q, show (5:ℝ) = ((5:ℤ):ℝ) by simp, Lattice.path_int, Lattice.path_int]; simp [boxX, boxY]
        obtain ⟨qx, qy⟩ := ends hk
        rw [qx, qy, zero_smul, zero_smul, add_zero, add_zero, pz] at E
        have q := congrArg (fun p : E3 => ⟪p, toE (C.st m).vec⟫) E
        have perp : ⟪w, toE (C.st m).vec⟫ = 0 := by
          rw [hw]; exact inner_perp (fun h => ax h.symm)
        simp only [toE_zero, zero_add, inner_add_left, real_inner_smul_left, inner_step, mul_one] at q
        rw [← hw, perp, mul_zero, inner_toE] at q
        have l' : l = ((-(idot (C.U m) (C.st m).vec) : ℤ) : ℝ) := by push_cast; linarith
        have a : (0:ℤ) < -(idot (C.U m) (C.st m).vec) := by exact_mod_cast (l' ▸ lp)
        have b : -(idot (C.U m) (C.st m).vec) < 1 := by exact_mod_cast (l' ▸ l1)
        omega)
  refine ⟨Q, hE, fun m => ?_⟩
  rw [hQ]
  have a := Int.emod_nonneg m (show (n:ℤ) ≠ 0 by omega)
  split
  swap
  · rename_i c2
    rw [if_neg (by omega)]
  rename_i c2
  have c3 : m % n ≤ 5 := by exact_mod_cast c2
  rw [if_pos c3]
  have : m % n = 0 ∨ m % n = 1 ∨ m % n = 2 ∨ m % n = 3 ∨ m % n = 4 ∨ m % n = 5 := by omega
  rcases this with q | q | q | q | q | q <;> rw [q]
  · rw [W0]; simp
  · rw [W1, sub_self, zero_smul, zero_add, zero_smul, zero_add]; congr 1; norm_num
  · rw [W2, sub_self, zero_smul, zero_add, zero_smul, zero_add]; congr 1; norm_num
  · rw [W3, sub_self, zero_smul, zero_add, zero_smul, zero_add]; congr 1; norm_num
  · rw [W4, sub_self, zero_smul, zero_add, zero_smul, zero_add]; congr 1; norm_num
  · rw [W5]; norm_num [hw]

/-- **The Empty-Box move:** `a,b,c,-a,-b` is replaced by `c`. The moving arc goes through the inside of the cube. -/
theorem box_cut (IE : IsotopyExtensionThm) (ab : (C.st 0).axis ≠ (C.st 1).axis) (ac : (C.st 0).axis ≠ (C.st 2).axis)
    (bc : (C.st 1).axis ≠ (C.st 2).axis) (h3 : C.st 3 = (C.st 0).opp) (h4 : C.st 4 = (C.st 1).opp) (big : 6 < n)
    (M : ℕ) [NeZero M] (hM : M + 4 = n) : ∃ C' : Closed M,
      (∀ j : ℕ, j < M → C'.st j = if j = 0 then C.st 2 else C.st (j+4)) ∧ C.link.Equiv C'.link := by
  obtain ⟨Q, hE, hQ⟩ := C.box_arc IE ab ac bc h3 h4 big
  have U5 : C.U ((5:ℕ):ℤ) = (C.st 2).vec := by
    have o1 : ∀ a b c : Step, a.vec + b.vec + c.vec + a.opp.vec = b.vec + c.vec := by decide
    have o2 : ∀ b c : Step, b.vec + c.vec + b.opp.vec = c.vec := by decide
    have s3 := C.U_succ 2
    have s4 := C.U_succ 3
    have s5 := C.U_succ 4
    rw [C.U_two, show (2:ℤ)+1 = 3 by rfl] at s3
    rw [s3, h3, o1, show (3:ℤ)+1 = 4 by rfl] at s4
    rwa [s4, h4, o2] at s5
  obtain ⟨C', h1, h2⟩ := C.contract 5 M (by omega) (by omega) (by omega) (C.st 2) U5 Q (by exact_mod_cast hQ)
  refine ⟨C', fun j hj => ?_, C.link_poly.trans (hE.trans h2)⟩
  rw [h1 j hj]
  congr 2
  push_cast; ring

/-! ### One side of a square by three -/

/-- **One side of a square is replaced by the other three**, when the two new vertices are free. -/
theorem face_grow (IE : IsotopyExtensionThm) (a : Step) (h : a.axis ≠ (C.st 0).axis)
    (free1 : ∀ m, C.U m ≠ a.vec) (free2 : ∀ m, C.U m ≠ a.vec + (C.st 0).vec) : ∃ C' : Closed (n+2),
      (∀ j : ℕ, j < n+2 → C'.st j = if j = 0 then a else if j = 1 then C.st 0 else if j = 2 then a.opp
        else C.st ((j:ℤ)-2)) ∧ C.link.Equiv C'.link := by
  have four := C.four_le
  have npos : (0:ℤ) < n := by omega
  set b := C.st 0 with hb
  set g : ℤ → Int × Int × Int := fun r => if r = 0 then 0 else if r = 1 then a.vec else
    if r = 2 then a.vec + b.vec else C.U (r-2) with hg
  set s : ℤ → Step := fun r => if r = 0 then a else if r = 1 then b else if r = 2 then a.opp
    else C.st (r-2) with hs
  set N : ℤ := (n:ℤ) + 2 with hN
  have Ncast : ((n+2 : ℕ) : ℤ) = N := by push_cast; rfl
  set V : ℤ → Int × Int × Int := fun m => g (m % N) with hV
  set s' : ℤ → Step := fun m => s (m % N) with hs'
  have U1b : C.U 1 = b.vec := C.U_one
  have o : ∀ a b : Step, a.vec + b.vec + a.opp.vec = b.vec := by decide
  have succ : ∀ m, V (m+1) = V m + (s' m).vec := fun m => by
    have r0 := Int.emod_nonneg m (show N ≠ 0 by omega)
    have r1 := Int.emod_lt_of_pos m (show 0 < N by omega)
    have next : V (m+1) = if m % N + 1 = N then 0 else g (m % N + 1) := by
      simp only [hV]
      rw [← Int.emod_add_emod]
      split
      · rename_i c
        rw [c, Int.emod_self]; simp [hg]
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [next]
    simp only [hV, hs']
    set r := m % N
    have c : r = 0 ∨ r = 1 ∨ r = 2 ∨ (2 < r ∧ r + 1 < N) ∨ (2 < r ∧ r + 1 = N) := by omega
    rcases c with c | c | c | ⟨c, d⟩ | ⟨c, d⟩
    · rw [c, if_neg (by omega)]; simp [hg, hs]
    · rw [c, if_neg (by omega)]; simp [hg, hs]
    · rw [c, if_neg (by omega)]; norm_num [hg, hs]
      rw [o, U1b]
    · rw [if_neg (by omega)]
      simp only [hg, hs, if_neg (show r ≠ 0 by omega), if_neg (show r ≠ 1 by omega), if_neg (show r ≠ 2 by omega),
        if_neg (show r+1 ≠ 0 by omega), if_neg (show r+1 ≠ 1 by omega), if_neg (show r+1 ≠ 2 by omega)]
      rw [show r + 1 - 2 = r - 2 + 1 by ring, C.U_succ]
    · rw [if_pos d]
      simp only [hg, hs, if_neg (show r ≠ 0 by omega), if_neg (show r ≠ 1 by omega), if_neg (show r ≠ 2 by omega)]
      rw [← C.U_succ, show r - 2 + 1 = 0 + n by omega, C.U_per, C.U_zero]
  have per : ∀ m, V (m + (n+2 : ℕ)) = V m := fun m => by simp only [hV, Ncast, Int.add_emod_right]
  -- the vertices of the new polygon are all different
  have ginj : ∀ r r', 0 ≤ r → r < N → 0 ≤ r' → r' < N → g r = g r' → r = r' := by
    have key : ∀ r r', 0 ≤ r → r < N → 0 ≤ r' → r' < N → r < r' → g r ≠ g r' := by
      intro r r' r0 r1 q0 q1 lt e
      have high : ∀ r, 2 < r → g r = C.U (r-2) := fun r h => by
        simp only [hg, if_neg (show r ≠ 0 by omega), if_neg (show r ≠ 1 by omega), if_neg (show r ≠ 2 by omega)]
      have g0 : g 0 = C.U 0 := by simp [hg, C.U_zero]
      have g1 : g 1 = a.vec := by simp [hg]
      have g2 : g 2 = a.vec + b.vec := by simp [hg]
      have c : r = 0 ∨ r = 1 ∨ r = 2 ∨ 2 < r := by omega
      rcases c with c | c | c | c
      · subst c
        have c' : r' = 1 ∨ r' = 2 ∨ 2 < r' := by omega
        rcases c' with d | d | d
        · subst d; rw [g0, g1] at e; exact free1 0 e
        · subst d; rw [g0, g2] at e; exact free2 0 e
        · rw [g0, high r' d] at e
          have := C.U_pin e (by omega) (by omega); omega
      · subst c
        have c' : r' = 2 ∨ 2 < r' := by omega
        rcases c' with d | d
        · subst d; rw [g1, g2] at e
          have nz : ∀ a b : Step, a.vec ≠ a.vec + b.vec := by decide
          exact nz _ _ e
        · rw [g1, high r' d] at e; exact free1 _ e.symm
      · subst c
        rw [g2, high r' (by omega)] at e; exact free2 _ e.symm
      · rw [high r c, high r' (by omega)] at e
        have := C.U_pin e (by omega) (by omega); omega
    intro r r' r0 r1 q0 q1 e
    rcases lt_trichotomy r r' with h | h | h
    · exact absurd e (key r r' r0 r1 q0 q1 h)
    · exact h
    · exact absurd e.symm (key r' r q0 q1 r0 r1 h)
  have inj : ∀ x y, V x = V y → ((n+2 : ℕ):ℤ) ∣ y - x := fun x y e => by
    have h := ginj _ _ (Int.emod_nonneg x (by omega)) (Int.emod_lt_of_pos x (by omega))
      (Int.emod_nonneg y (by omega)) (Int.emod_lt_of_pos y (by omega)) e
    rw [Ncast]
    exact Int.ModEq.dvd h
  have h0 : V 0 = 0 := by simp [hV, hg]
  set D := ofVerts (n+2) (by omega) V s' h0 succ per inj with hD
  have Dst : ∀ j : ℕ, j < n+2 → D.st j = s j := fun j hj => by
    have : D.st j = s' j := by
      change s' (((j:ℤ) : ZMod (n+2))).val = s' j
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt hj]
    rw [this]
    simp only [hs']
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have D0 : D.st 0 = a := by
    have := Dst 0 (by omega); simpa [hs] using this
  have D1 : D.st 1 = b := by
    have := Dst 1 (by omega); simpa [hs] using this
  have D2 : D.st 2 = a.opp := by
    have := Dst 2 (by omega); simpa [hs] using this
  obtain ⟨E, hE, eq⟩ := D.face_cut IE (by rw [D0, D1]; exact h) (by rw [D0, D2]) (by omega) n rfl
  have back : E = C := by
    refine Closed.ext fun i => ?_
    have il := ZMod.val_lt i
    have w : ∀ (F : Closed n), F.w i = F.st i.val := fun F => by
      unfold st; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [w E, w C, hE i.val il]
    split
    · rename_i z
      rw [D1, z, hb]; rfl
    · rename_i z
      rw [show ((i.val:ℤ)+2) = ((i.val+2 : ℕ):ℤ) by push_cast; ring, Dst _ (by omega)]
      simp only [hs]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 1; push_cast; ring
  refine ⟨D, fun j hj => ?_, back ▸ eq.symm⟩
  rw [Dst j hj]
  simp only [hs]
  split_ifs <;> first | rfl | omega

end Closed
end Lattice
