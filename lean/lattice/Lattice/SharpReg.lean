/- The family `Gc d`, `d ∈ [0,1]`, is regular, and at `d = 0` it is the polygon run through by a monotone function. -/
import Lattice.SharpIso
import Lattice.Knot
import Lattice.Poly

open Ropelength Real Set
open scoped RealInnerProductSpace

namespace Lattice
namespace Sharp

variable {n : ℕ} [NeZero n] (P : Polygon n) {e1 e2 v : E3}

/-! ### Levels and vertices -/

theorem zin_next (q : ℤ) : zin P (q+1) = zout P q := by
  unfold zin zout
  rw [cell_succ, P.zin_eq]; rfl

theorem zdiff (q : ℤ) : zout P q = zin P q + (len P q : ℤ) * P.sg (cell P q).1 := P.zout_eq _

theorem rev_len (q : ℤ) (t : τ P q = 2 ∨ τ P q = -2) : 2 ≤ len P q := by
  have back' : step P (q+1) = (step P q).opp := by
    unfold τ at t
    split at t
    · omega
    · split at t
      · assumption
      · split at t <;> omega
  refine P.reversal_len (cell P q) ?_
  rw [← next_step, back']; rfl

/-! ### The polygon in terms of the cells -/

theorem S_vertex (q : ℤ) : S P q = ⟨(P.xy ((cell P q).1+1)).1, (P.xy ((cell P q).1+1)).2⟩ := rfl

variable (C : Closed n) (hv : ∀ i : ZMod n, toE (vertex C.w i)
  = pt e1 e2 v ⟨(P.xy i).1, (P.xy i).2⟩ (P.z i))
include hv

theorem vx_cell (q k : ℤ) : C.vx (E P q + k) = pt e1 e2 v ⟨(P.xy ((cell P q).1 + k)).1, (P.xy ((cell P q).1 + k)).2⟩
    (P.z ((cell P q).1 + k)) := by
  unfold Closed.vx
  rw [hv]
  have : (((E P q + k : ℤ)) : ZMod n) = (cell P q).1 + k := by rw [Int.cast_add, E_cast]
  rw [this]

/-- the edge by which the cell is entered -/
theorem path_in (q : ℤ) (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    C.path ((E P q : ℝ) + s) = pt e1 e2 v (S P q - (1 - s : ℝ) * U P q) (zin P q) := by
  have h : (E P q : ℝ) + s ∈ Icc ((E P q : ℤ) : ℝ) ((E P q : ℤ) + 1) := ⟨by linarith, by linarith⟩
  rw [C.path_cell _ _ h, add_sub_cancel_left]
  have a := vx_cell P C hv q 0
  have b := vx_cell P C hv q 1
  rw [add_zero, Int.cast_zero, add_zero] at a
  rw [Int.cast_one] at b
  have ed : C.ed (E P q) = C.vx (E P q + 1) - C.vx (E P q) := by rw [C.vx_succ]; abel
  rw [ed, a, b]
  have zi : P.z ((cell P q).1 + 1) = zin P q := rfl
  have z0 : P.z (cell P q).1 = zin P q := (P.zin_eq _).symm
  have x0 : (⟨(P.xy (cell P q).1).1, (P.xy (cell P q).1).2⟩ : ℂ) = S P q - U P q := by
    have h := P.xy_succ (cell P q).1
    rw [U_vec, S_vertex, h]
    apply Complex.ext <;> simp [Polygon.hv, step]
  rw [zi, z0, ← S_vertex, x0, pt_sub, pt_smul, pt_add]
  congr 1
  · push_cast; ring
  · ring

/-- the edge by which the cell is left -/
theorem path_out (q : ℤ) (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    C.path ((E P q : ℝ) + (1 + len P q + s)) = pt e1 e2 v (S P q + (s:ℝ) * U P (q+1)) (zout P q) := by
  have e : (E P q : ℝ) + (1 + len P q + s) = (E P (q+1) : ℝ) + s := by rw [E_succ]; push_cast; ring
  rw [e, path_in P C hv (q+1) s s0 s1, zin_next, S_succ]
  congr 1
  push_cast; ring

/-- the vertical run of the cell -/
theorem path_col (q : ℤ) (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ len P q) :
    C.path ((E P q : ℝ) + (1 + s)) = pt e1 e2 v (S P q) (zin P q + P.sg (cell P q).1 * s) := by
  have vert : ∀ k : ℕ, k ≤ len P q → C.vx (E P q + 1 + k)
      = pt e1 e2 v (S P q) (zin P q + P.sg (cell P q).1 * k) := by
    intro k hk
    obtain ⟨a, b⟩ := P.run (cell P q).1 k hk
    rw [add_assoc, vx_cell P C hv q (1 + k)]
    have c : (cell P q).1 + ((1 + (k:ℤ) : ℤ) : ZMod n) = (cell P q).1 + 1 + (k : ZMod n) := by push_cast; ring
    have zi : zin P q = P.z ((cell P q).1 + 1) := rfl
    rw [c, a, b, ← S_vertex, zi]
    push_cast; ring_nf
  have nodes : ∀ k : ℕ, k ≤ len P q → ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (k = len P q → u = 0) →
      C.path ((E P q : ℝ) + (1 + (k + u))) = pt e1 e2 v (S P q) (zin P q + P.sg (cell P q).1 * (k + u)) := by
    intro k hk u u0 u1 last
    have h : (E P q : ℝ) + (1 + (k + u)) ∈ Icc ((E P q + 1 + k : ℤ) : ℝ) ((E P q + 1 + k : ℤ) + 1) := by
      push_cast; constructor <;> linarith
    have d : (E P q : ℝ) + (1 + (k + u)) - ((E P q + 1 + k : ℤ) : ℝ) = u := by push_cast; ring
    rw [C.path_cell _ _ h, d]
    rcases eq_or_lt_of_le hk with c | c
    · rw [last c, zero_smul, add_zero, add_zero, vert k hk]
    have ed : C.ed (E P q + 1 + k) = C.vx (E P q + 1 + k + 1) - C.vx (E P q + 1 + k) := by rw [C.vx_succ]; abel
    have nx : E P q + 1 + (k:ℤ) + 1 = E P q + 1 + ((k+1 : ℕ) : ℤ) := by push_cast; ring
    rw [ed, nx, vert k hk, vert (k+1) c, pt_sub, pt_smul, pt_add]
    congr 1
    · push_cast; ring
    · push_cast; ring
  set k := ⌊s⌋₊ with hk
  have a : (k:ℝ) ≤ s := Nat.floor_le s0
  have b : s < k + 1 := Nat.lt_floor_add_one s
  have kl : k ≤ len P q := Nat.floor_le_of_le s1
  have := nodes k kl (s - k) (by linarith) (by linarith) fun c => by
    have : (k:ℝ) = len P q := by exact_mod_cast c
    linarith
  rwa [add_sub_cancel] at this

omit hv

/-! ### The reparametrization at `d = 0` -/

/-- the position along the polygon (from `E q`) at the time `12 q + k` -/
noncomputable def φ (q : ℤ) (k : ℕ) : ℝ :=
  if k = 0 then 1/2 else if k = 1 then 1
  else if τ P q = 0 then 1 + len P q + ((k-1)/2 : ℕ) / 10
  else if τ P q = 1 ∨ τ P q = -1 then 1 + len P q + ((k-3)/2 : ℕ) / 8
  else if k ≤ 5 then 1 + len P q / 2
  else 1 + len P q + ((k-7)/2 : ℕ) / 4

/-- the point of the curve at `d = 0` at that time -/
noncomputable def pc (q : ℤ) (k : ℕ) : ℂ :=
  if k % 2 = 0 then V P 0 q (k/2)
  else if k = 11 then V P 0 (q+1) 0 else V P 0 q (k/2+1)
noncomputable def pz (q : ℤ) (k : ℕ) : ℝ := (Mp P q (k/2) : ℝ) / 2

/-- the shadow and height of the polygon at the position `E q + s` -/
noncomputable def Φc (q : ℤ) (s : ℝ) : ℂ :=
  if s ≤ 1 then S P q - (1 - s : ℝ) * U P q else if s ≤ 1 + len P q then S P q
  else S P q + (s - (1 + len P q) : ℝ) * U P (q+1)
noncomputable def Φz (q : ℤ) (s : ℝ) : ℝ :=
  if s ≤ 1 then zin P q else if s ≤ 1 + len P q then zin P q + P.sg (cell P q).1 * (s - 1) else zout P q

theorem len_nonneg (q : ℤ) : (0:ℝ) ≤ len P q := Nat.cast_nonneg _

/-- the three pieces of `Φ`, each with its formula on the closed interval -/
theorem Φ_in (q : ℤ) (s : ℝ) (h : s ≤ 1) : Φc P q s = S P q - (1 - s : ℝ) * U P q ∧ Φz P q s = zin P q := by
  unfold Φc Φz; rw [if_pos h, if_pos h]; exact ⟨rfl, rfl⟩

theorem Φ_col (q : ℤ) (s : ℝ) (a : 1 ≤ s) (b : s ≤ 1 + len P q) :
    Φc P q s = S P q ∧ Φz P q s = zin P q + P.sg (cell P q).1 * (s - 1) := by
  unfold Φc Φz
  rcases eq_or_lt_of_le a with c | c
  · rw [← c, if_pos le_rfl, if_pos le_rfl]; simp
  · rw [if_neg (not_le.2 c), if_neg (not_le.2 c), if_pos b, if_pos b]; exact ⟨rfl, rfl⟩

theorem Φ_out (q : ℤ) (s : ℝ) (a : 1 + len P q ≤ s) :
    Φc P q s = S P q + (s - (1 + len P q) : ℝ) * U P (q+1) ∧ Φz P q s = zout P q := by
  have l := len_nonneg P q
  have z : (zout P q : ℝ) = zin P q + P.sg (cell P q).1 * len P q := by
    rw [zdiff]; push_cast; ring
  rcases eq_or_lt_of_le a with c | c
  · obtain ⟨x, y⟩ := Φ_col P q s (by linarith) c.symm.le
    rw [x, y, ← c, z]
    exact ⟨by simp, by ring⟩
  · have c1 : ¬s ≤ 1 := by linarith
    unfold Φc Φz; rw [if_neg c1, if_neg c1, if_neg (not_le.2 c), if_neg (not_le.2 c)]; exact ⟨rfl, rfl⟩

include hv in
theorem path_Φ (q : ℤ) (s : ℝ) (s0 : 0 ≤ s) (s2 : s ≤ 2 + len P q) :
    C.path ((E P q : ℝ) + s) = pt e1 e2 v (Φc P q s) (Φz P q s) := by
  rcases le_total s 1 with a | a
  · rw [path_in P C hv q s s0 a, (Φ_in P q s a).1, (Φ_in P q s a).2]
  rcases le_total s (1 + len P q) with b | b
  · have e : s = 1 + (s - 1) := by ring
    conv_lhs => rw [e]
    rw [path_col P C hv q (s-1) (by linarith) (by linarith), (Φ_col P q s a b).1, (Φ_col P q s a b).2]
  · have e : s = 1 + len P q + (s - (1 + len P q)) := by ring
    conv_lhs => rw [e]
    rw [path_out P C hv q (s - (1 + len P q)) (by linarith) (by linarith), (Φ_out P q s b).1, (Φ_out P q s b).2]

theorem V0 (q : ℤ) (p : ℕ) (p0 : p ≠ 0) :
    (τ P q = 0 → V P 0 q p = S P q + ((((p:ℝ)-1)/10 : ℝ) : ℂ) * U P (q+1)) ∧
    (τ P q = 1 ∨ τ P q = -1 → (p = 1 → V P 0 q p = S P q) ∧
      (p ≠ 1 → V P 0 q p = S P q + ((((p:ℝ)-2)/8 : ℝ) : ℂ) * U P (q+1))) ∧
    (τ P q = 2 ∨ τ P q = -2 → (p ≤ 3 → V P 0 q p = S P q) ∧
      (4 ≤ p → V P 0 q p = S P q + ((((p:ℝ)-4)/4 : ℝ) : ℂ) * U P (q+1))) := by
  refine ⟨fun t => ?_, fun t => ⟨fun p1 => ?_, fun p1 => ?_⟩, fun t => ⟨fun p3 => ?_, fun p4 => ?_⟩⟩
  · simp only [V, if_neg p0, if_pos t, zero_mul, Complex.ofReal_zero, add_zero]
    push_cast; ring
  · have t0 : τ P q ≠ 0 := by omega
    simp only [V, if_neg p0, if_neg t0, if_pos t, if_pos p1, zero_mul, Complex.ofReal_zero, add_zero, sub_zero]
  · have t0 : τ P q ≠ 0 := by omega
    simp only [V, if_neg p0, if_neg t0, if_pos t, if_neg p1, zero_mul, Complex.ofReal_zero, add_zero]
    push_cast; ring
  · have t0 : τ P q ≠ 0 := by omega
    have t1 : ¬(τ P q = 1 ∨ τ P q = -1) := by omega
    have c : p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases c with c | c | c <;> subst c <;>
      simp only [V, if_neg t0, if_neg t1, one_ne_zero, show ¬((2:ℕ) = 0) by omega, show ¬((3:ℕ) = 0) by omega,
        show ¬((2:ℕ) = 1) by omega, show ¬((3:ℕ) = 1) by omega, show ¬((3:ℕ) = 2) by omega, if_false, if_true,
        zero_mul, Complex.ofReal_zero, add_zero, sub_zero]
  · have t0 : τ P q ≠ 0 := by omega
    have t1 : ¬(τ P q = 1 ∨ τ P q = -1) := by omega
    simp only [V, if_neg p0, if_neg t0, if_neg t1, if_neg (show p ≠ 1 by omega), if_neg (show p ≠ 2 by omega),
      if_neg (show p ≠ 3 by omega), zero_mul, Complex.ofReal_zero, add_zero]
    push_cast; ring

theorem V00 (q : ℤ) : V P 0 q 0 = S P q - U P q / 2 ∧ V P 0 (q+1) 0 = S P q + U P (q+1) / 2 := by
  have a : ∀ q, V P 0 q 0 = S P q - U P q / 2 := fun q => by
    simp only [V, if_true, zero_mul, Complex.ofReal_zero, add_zero]
  refine ⟨a q, ?_⟩
  rw [a, S_succ]; ring

/-- the positions are increasing, each step stays on one segment of the polygon, and the points agree -/
def Good (q : ℤ) (k : ℕ) : Prop := pc P q k = Φc P q (φ P q k) ∧ pz P q k = Φz P q (φ P q k)
  ∧ 0 ≤ φ P q k ∧ φ P q k ≤ 2 + len P q

theorem good_start (q : ℤ) (k : ℕ) (hk : k ≤ 1) : Good P q k := by
  have l := len_nonneg P q
  have k01 : k = 0 ∨ k = 1 := by omega
  have z : pz P q k = zin P q := by
    unfold pz Mp
    rw [show k/2 = 0 by omega, if_pos rfl]; push_cast; ring
  have φv : φ P q k = if k = 0 then 1/2 else 1 := by
    unfold φ; rcases k01 with h | h <;> simp [h]
  rcases k01 with h | h
  · have v : φ P q k = 1/2 := by rw [φv, if_pos h]
    have p : pc P q k = V P 0 q 0 := by
      unfold pc; rw [if_pos (show k % 2 = 0 by omega), show k/2 = 0 by omega]
    obtain ⟨a, b⟩ := Φ_in P q (1/2) (by norm_num)
    refine ⟨?_, ?_, by rw [v]; norm_num, by rw [v]; linarith⟩
    · rw [p, v, a, (V00 P q).1]; push_cast; ring
    · rw [z, v, b]
  · have v : φ P q k = 1 := by rw [φv, if_neg (by omega)]
    have p : pc P q k = V P 0 q 1 := by
      unfold pc
      rw [if_neg (show ¬(k % 2 = 0) by omega), if_neg (show k ≠ 11 by omega), show k/2+1 = 1 by omega]
    obtain ⟨a, b⟩ := Φ_in P q 1 le_rfl
    have V1 : V P 0 q 1 = S P q := by
      have w := V0 P q 1 one_ne_zero
      rcases τ_cases P q with t | t | t | t | t
      · rw [w.1 t]; simp
      · exact (w.2.1 (Or.inl t)).1 rfl
      · exact (w.2.1 (Or.inr t)).1 rfl
      · exact (w.2.2 (Or.inl t)).1 (by omega)
      · exact (w.2.2 (Or.inr t)).1 (by omega)
    refine ⟨?_, ?_, by rw [v]; norm_num, by rw [v]; linarith⟩
    · rw [p, v, a, V1]; simp
    · rw [z, v, b]

/-- after the vertical run -/
theorem good_after (q : ℤ) (k : ℕ) (w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) (v : φ P q k = 1 + len P q + w)
    (p : pc P q k = S P q + (w:ℂ) * U P (q+1)) (z : pz P q k = zout P q) : Good P q k := by
  have l := len_nonneg P q
  obtain ⟨a, b⟩ := Φ_out P q (1 + len P q + w) (by linarith)
  refine ⟨?_, ?_, by rw [v]; linarith, by rw [v]; linarith⟩
  · rw [p, v, a]; push_cast; ring
  · rw [z, v, b]

theorem good_straight (q : ℤ) (t : τ P q = 0) (k : ℕ) (k2 : 2 ≤ k) (k11 : k ≤ 11) : Good P q k := by
  set m : ℕ := (k-1)/2 with hm
  have v : φ P q k = 1 + len P q + (m:ℝ)/10 := by
    unfold φ; rw [if_neg (by omega), if_neg (by omega), if_pos t]
  have m5 : m ≤ 5 := by omega
  have m5' : (m:ℝ) ≤ 5 := by exact_mod_cast m5
  have z : pz P q k = zout P q := by
    have c : ¬(τ P q = 2 ∨ τ P q = -2) := by omega
    unfold pz Mp
    rw [if_neg (by omega), if_neg (fun h => c h.1)]; push_cast; ring
  have val : ∀ p : ℕ, p ≠ 0 → p = m+1 → V P 0 q p = S P q + ((m:ℝ)/10 : ℝ) * U P (q+1) := fun p p0 e => by
    rw [(V0 P q p p0).1 t, e]; push_cast; ring
  refine good_after P q k ((m:ℝ)/10) (by positivity) (by linarith) v ?_ z
  unfold pc
  by_cases ev : k % 2 = 0
  · rw [if_pos ev]; exact val _ (by omega) (by omega)
  rw [if_neg ev]
  by_cases last : k = 11
  · rw [if_pos last, (V00 P q).2, show m = 5 by omega]; push_cast; ring
  · rw [if_neg last]; exact val _ (by omega) (by omega)

theorem good_corner (q : ℤ) (t : τ P q = 1 ∨ τ P q = -1) (k : ℕ) (k2 : 2 ≤ k) (k11 : k ≤ 11) : Good P q k := by
  have t0 : τ P q ≠ 0 := by omega
  set m : ℕ := (k-3)/2 with hm
  have v : φ P q k = 1 + len P q + (m:ℝ)/8 := by
    unfold φ; rw [if_neg (by omega), if_neg (by omega), if_neg t0, if_pos t]
  have m4 : m ≤ 4 := by omega
  have m4' : (m:ℝ) ≤ 4 := by exact_mod_cast m4
  have z : pz P q k = zout P q := by
    have c : ¬(τ P q = 2 ∨ τ P q = -2) := by omega
    unfold pz Mp
    rw [if_neg (by omega), if_neg (fun h => c h.1)]; push_cast; ring
  have val : ∀ p : ℕ, p ≠ 0 → (p = 1 ∧ m = 0) ∨ (2 ≤ p ∧ p = m+2) →
      V P 0 q p = S P q + ((m:ℝ)/8 : ℝ) * U P (q+1) := fun p p0 e => by
    rcases e with ⟨e, f⟩ | ⟨e, f⟩
    · rw [((V0 P q p p0).2.1 t).1 e, f]; simp
    · rw [((V0 P q p p0).2.1 t).2 (by omega), f]; push_cast; ring
  refine good_after P q k ((m:ℝ)/8) (by positivity) (by linarith) v ?_ z
  unfold pc
  by_cases ev : k % 2 = 0
  · rw [if_pos ev]; exact val _ (by omega) (by omega)
  rw [if_neg ev]
  by_cases last : k = 11
  · rw [if_pos last, (V00 P q).2, show m = 4 by omega]; push_cast; ring
  · rw [if_neg last]; exact val _ (by omega) (by omega)

theorem good_rev_mid (q : ℤ) (t : τ P q = 2 ∨ τ P q = -2) (k : ℕ) (k2 : 2 ≤ k) (k5 : k ≤ 5) : Good P q k := by
  have t0 : τ P q ≠ 0 := by omega
  have t1 : ¬(τ P q = 1 ∨ τ P q = -1) := by omega
  have l := len_nonneg P q
  have v : φ P q k = 1 + len P q / 2 := by
    unfold φ; rw [if_neg (by omega), if_neg (by omega), if_neg t0, if_neg t1, if_pos k5]
  have z : pz P q k = ((zin P q : ℝ) + zout P q) / 2 := by
    unfold pz Mp
    rw [if_neg (by omega), if_pos ⟨t, by omega⟩]; push_cast; ring
  have val : ∀ p : ℕ, p ≠ 0 → p ≤ 3 → V P 0 q p = S P q := fun p p0 h => ((V0 P q p p0).2.2 t).1 h
  obtain ⟨a, b⟩ := Φ_col P q (1 + len P q / 2) (by linarith) (by linarith)
  refine ⟨?_, ?_, by rw [v]; linarith, by rw [v]; linarith⟩
  · rw [v, a]
    unfold pc
    split
    · exact val _ (by omega) (by omega)
    · rw [if_neg (by omega)]; exact val _ (by omega) (by omega)
  · rw [z, v, b, zdiff]; push_cast; ring

theorem good_rev_out (q : ℤ) (t : τ P q = 2 ∨ τ P q = -2) (k : ℕ) (k6 : 6 ≤ k) (k11 : k ≤ 11) : Good P q k := by
  have t0 : τ P q ≠ 0 := by omega
  have t1 : ¬(τ P q = 1 ∨ τ P q = -1) := by omega
  set m : ℕ := (k-7)/2 with hm
  have v : φ P q k = 1 + len P q + (m:ℝ)/4 := by
    unfold φ; rw [if_neg (by omega), if_neg (by omega), if_neg t0, if_neg t1, if_neg (by omega)]
  have m2 : m ≤ 2 := by omega
  have m2' : (m:ℝ) ≤ 2 := by exact_mod_cast m2
  have z : pz P q k = zout P q := by
    unfold pz Mp
    rw [if_neg (by omega), if_neg (fun h => by omega)]; push_cast; ring
  have val : ∀ p : ℕ, p ≠ 0 → (p = 3 ∧ m = 0) ∨ (4 ≤ p ∧ p = m+4) →
      V P 0 q p = S P q + ((m:ℝ)/4 : ℝ) * U P (q+1) := fun p p0 e => by
    rcases e with ⟨e, f⟩ | ⟨e, f⟩
    · rw [((V0 P q p p0).2.2 t).1 (by omega), f]; simp
    · rw [((V0 P q p p0).2.2 t).2 e, f]; push_cast; ring
  refine good_after P q k ((m:ℝ)/4) (by positivity) (by linarith) v ?_ z
  unfold pc
  by_cases ev : k % 2 = 0
  · rw [if_pos ev]; exact val _ (by omega) (by omega)
  rw [if_neg ev]
  by_cases last : k = 11
  · rw [if_pos last, (V00 P q).2, show m = 2 by omega]; push_cast; ring
  · rw [if_neg last]; exact val _ (by omega) (by omega)

theorem good (q : ℤ) (k : ℕ) (k11 : k ≤ 11) : Good P q k := by
  by_cases k1 : k ≤ 1
  · exact good_start P q k k1
  have k2 : 2 ≤ k := by omega
  rcases τ_cases P q with t | t | t | t | t
  · exact good_straight P q t k k2 k11
  · exact good_corner P q (Or.inl t) k k2 k11
  · exact good_corner P q (Or.inr t) k k2 k11
  all_goals
    have t' : τ P q = 2 ∨ τ P q = -2 := by omega
    by_cases k5 : k ≤ 5
    · exact good_rev_mid P q t' k k2 k5
    · exact good_rev_out P q t' k (by omega) k11

/-- one step of the time -/
theorem segment (q : ℤ) (k : ℕ) (k11 : k ≤ 11) : φ P q k ≤ φ P q (k+1) ∧
    (φ P q (k+1) ≤ 1 ∨ (1 ≤ φ P q k ∧ φ P q (k+1) ≤ 1 + len P q) ∨ 1 + len P q ≤ φ P q k) := by
  have l := len_nonneg P q
  have mono : ∀ a b : ℕ, a ≤ b → ∀ d : ℝ, 0 < d → (a:ℝ)/d ≤ (b:ℝ)/d := fun a b h d d0 =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) d0.le
  rcases Nat.lt_or_ge k 2 with c | c
  · have c' : k = 0 ∨ k = 1 := by omega
    rcases c' with h | h <;> subst h
    · have a : φ P q 0 = 1/2 := by unfold φ; rw [if_pos rfl]
      have b : φ P q (0+1) = 1 := by unfold φ; rw [if_neg (by omega), if_pos (by omega)]
      rw [a, b]; exact ⟨by norm_num, Or.inl le_rfl⟩
    · have a : φ P q 1 = 1 := by unfold φ; rw [if_neg one_ne_zero, if_pos rfl]
      have b : 1 ≤ φ P q (1+1) ∧ φ P q (1+1) ≤ 1 + len P q := by
        unfold φ
        rw [if_neg (by omega), if_neg (by omega)]
        split_ifs
        · norm_num
        · norm_num
        · constructor <;> linarith
        · omega
      rw [a]
      exact ⟨b.1, Or.inr (Or.inl ⟨le_rfl, b.2⟩)⟩
  have after : ∀ a b : ℕ, a ≤ b → ∀ d : ℝ, 0 < d → φ P q k = 1 + len P q + (a:ℝ)/d →
      φ P q (k+1) = 1 + len P q + (b:ℝ)/d → φ P q k ≤ φ P q (k+1) ∧
      (φ P q (k+1) ≤ 1 ∨ (1 ≤ φ P q k ∧ φ P q (k+1) ≤ 1 + len P q) ∨ 1 + len P q ≤ φ P q k) := by
    intro a b ab d d0 h1 h2
    have m := mono a b ab d d0
    have : (0:ℝ) ≤ (a:ℝ)/d := div_nonneg (Nat.cast_nonneg a) d0.le
    exact ⟨by rw [h1, h2]; linarith, Or.inr (Or.inr (by rw [h1]; linarith))⟩
  have k0 : k ≠ 0 := by omega
  have k1 : k ≠ 1 := by omega
  have k0' : k+1 ≠ 0 := by omega
  have k1' : k+1 ≠ 1 := by omega
  by_cases t0 : τ P q = 0
  · exact after ((k-1)/2) ((k+1-1)/2) (by omega) 10 (by norm_num)
      (by unfold φ; rw [if_neg k0, if_neg k1, if_pos t0]) (by unfold φ; rw [if_neg k0', if_neg k1', if_pos t0])
  by_cases t1 : τ P q = 1 ∨ τ P q = -1
  · exact after ((k-3)/2) ((k+1-3)/2) (by omega) 8 (by norm_num)
      (by unfold φ; rw [if_neg k0, if_neg k1, if_neg t0, if_pos t1])
      (by unfold φ; rw [if_neg k0', if_neg k1', if_neg t0, if_pos t1])
  by_cases k5 : k+1 ≤ 5
  · have a : φ P q k = 1 + len P q / 2 := by
      unfold φ; rw [if_neg k0, if_neg k1, if_neg t0, if_neg t1, if_pos (by omega)]
    have b : φ P q (k+1) = 1 + len P q / 2 := by
      unfold φ; rw [if_neg k0', if_neg k1', if_neg t0, if_neg t1, if_pos k5]
    rw [a, b]
    exact ⟨le_rfl, Or.inr (Or.inl ⟨by linarith, by linarith⟩)⟩
  have b : φ P q (k+1) = 1 + len P q + (((k+1-7)/2 : ℕ) : ℝ)/4 := by
    unfold φ; rw [if_neg k0', if_neg k1', if_neg t0, if_neg t1, if_neg k5]
  by_cases k5' : k ≤ 5
  · have a : φ P q k = 1 + len P q / 2 := by
      unfold φ; rw [if_neg k0, if_neg k1, if_neg t0, if_neg t1, if_pos k5']
    have z : (k+1-7)/2 = 0 := by omega
    rw [b, z, a, Nat.cast_zero, zero_div, add_zero]
    exact ⟨by linarith, Or.inr (Or.inl ⟨by linarith, le_rfl⟩)⟩
  exact after ((k-7)/2) ((k+1-7)/2) (by omega) 4 (by norm_num)
    (by unfold φ; rw [if_neg k0, if_neg k1, if_neg t0, if_neg t1, if_neg k5']) b

theorem φ_end (q : ℤ) : φ P q 12 = 1 + len P q + 1/2 := by
  unfold φ
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs
  · norm_num
  · norm_num
  · omega
  · norm_num

/-- the position along the polygon at the integer times -/
noncomputable def σ (m : ℤ) : ℝ := E P (m/12) + φ P (m/12) (m%12).toNat

theorem σ_at (q : ℤ) (k : ℕ) (k12 : k ≤ 12) : σ P (12*q + k) = E P q + φ P q k := by
  unfold σ
  rcases eq_or_lt_of_le k12 with h | h
  · rw [h, show (12*q + ((12:ℕ):ℤ))/12 = q+1 by omega, show ((12*q + ((12:ℕ):ℤ))%12).toNat = 0 by omega]
    have a : φ P (q+1) 0 = 1/2 := by unfold φ; rw [if_pos rfl]
    rw [a, φ_end, E_succ]; push_cast; ring
  · rw [show (12*q + (k:ℤ))/12 = q by omega, show ((12*q + (k:ℤ))%12).toNat = k by omega]

theorem σ_mono : Monotone (σ P) := by
  refine monotone_int_of_le_succ fun m => ?_
  set q := m/12 with hq
  set k := (m%12).toNat with hk
  have k11 : k ≤ 11 := by omega
  have e : m = 12*q + k := by omega
  have e' : m + 1 = 12*q + ((k+1 : ℕ) : ℤ) := by push_cast; omega
  rw [e', σ_at P q (k+1) (by omega)]
  conv_lhs => rw [e]
  rw [σ_at P q k (by omega)]
  have := (segment P q k k11).1
  linarith

/-- the reparametrization -/
noncomputable def rtime (x : ℝ) : ℝ := Lattice.path (σ P) x

theorem rtime_cell (m : ℤ) (x : ℝ) (hx : x ∈ Icc (m:ℝ) (m+1)) : rtime P x = σ P m + (x - m) * (σ P (m+1) - σ P m) := by
  unfold rtime
  rw [Lattice.path_cell (σ P) m hx]; rfl

theorem rtime_cont : Continuous (rtime P) := Lattice.path_cont _

theorem rtime_mono : Monotone (rtime P) := by
  intro x y h
  have inside : ∀ m : ℤ, ∀ x y : ℝ, x ∈ Icc (m:ℝ) (m+1) → y ∈ Icc (m:ℝ) (m+1) → x ≤ y → rtime P x ≤ rtime P y := by
    intro m x y hx hy h
    rw [rtime_cell P m x hx, rtime_cell P m y hy]
    have := σ_mono P (show m ≤ m+1 by omega)
    have := mul_le_mul_of_nonneg_right (show x - m ≤ y - m by linarith) (sub_nonneg.2 this)
    linarith
  have node : ∀ m : ℤ, rtime P m = σ P m := fun m => Lattice.path_int _ m
  have fx := Int.floor_le x
  have fx' := Int.lt_floor_add_one x
  have fy := Int.floor_le y
  have fy' := Int.lt_floor_add_one y
  rcases eq_or_lt_of_le (Int.floor_le_floor h) with c | c
  · refine inside ⌊x⌋ x y ⟨fx, fx'.le⟩ ?_ h
    rw [c]; exact ⟨fy, fy'.le⟩
  have a : rtime P x ≤ σ P (⌊x⌋+1) := by
    have := inside ⌊x⌋ x ((⌊x⌋+1 : ℤ) : ℝ) ⟨fx, fx'.le⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
      (by push_cast; linarith)
    rwa [node] at this
  have b : σ P ⌊y⌋ ≤ rtime P y := by
    have := inside ⌊y⌋ ((⌊y⌋ : ℤ) : ℝ) y ⟨le_rfl, by linarith⟩ ⟨fy, fy'.le⟩ fy
    rwa [node] at this
  exact a.trans ((σ_mono P (by omega)).trans b)

theorem two_N : ((2 * NN P : ℕ) : ℤ) = 12 * K P := by
  have := NN_cast P
  unfold Nn at this
  push_cast; omega

theorem rtime_per (x : ℝ) : rtime P (x + (2 * NN P : ℕ)) = rtime P x + n := by
  have per : ∀ m : ℤ, σ P (m + ((2 * NN P : ℕ) : ℤ)) = σ P m + n := by
    intro m
    rw [two_N]
    unfold σ
    have a : (m + 12 * K P)/12 = m/12 + K P := by omega
    have b : (m + 12 * K P)%12 = m%12 := by omega
    have c : ∀ k, φ P (m/12 + K P) k = φ P (m/12) k := fun k => by
      have t := τ_per P (m/12)
      have l : len P (m/12 + K P) = len P (m/12) := by unfold len; rw [cell_per]
      unfold φ; rw [t, l]
    rw [a, b, c, E_per]; push_cast; ring
  have e : (((2 * NN P : ℕ)) : ℝ) = ((((2 * NN P : ℕ)) : ℤ) : ℝ) := by push_cast; ring
  have s := Lattice.path_shift (σ P) ((2 * NN P : ℕ) : ℤ) x
  unfold rtime
  rw [e, ← s]
  have f : (fun m => σ P (m + ((2 * NN P : ℕ) : ℤ))) = fun m => σ P m + n := funext per
  rw [f]
  unfold Lattice.path
  simp only [smul_eq_mul]; ring

/-! ### The curve at `d = 0` -/

theorem g_zero_d (j : ℤ) (x : ℝ) : g P 0 j x = Vj P 0 j + (x:ℂ) * (Vj P 0 (j+1) - Vj P 0 j) := by
  by_cases h : Arc P j
  · have s := arc_turn P j h
    have nx := arc_next P 0 j h
    rw [arc_eq P 0 j h, nx]; simp
  · have s := (sj_zero P j).2 h
    unfold g; rw [if_pos s]

theorem Gc0_node (q : ℤ) (k : ℕ) (k12 : k ≤ 12) :
    Gc P e1 e2 v 0 ((12*q + k : ℤ) : ℝ) = pt e1 e2 v (if k = 12 then pc P (q+1) 0 else pc P q k)
      (if k = 12 then pz P (q+1) 0 else pz P q k) := by
  have even : ∀ (q : ℤ) (p : ℕ), p < 6 → Gc P e1 e2 v 0 ((12*q + (2*p : ℕ) : ℤ) : ℝ)
      = pt e1 e2 v (V P 0 q p) ((Mp P q p : ℝ)/2) := by
    intro q p p6
    set j : ℤ := 6*q + p with hj
    have x : ((12*q + (2*p : ℕ) : ℤ) : ℝ) = 2*(j:ℝ) := by rw [hj]; push_cast; ring
    have m : (2*(j:ℝ)) ∈ Icc (2*j:ℝ) (2*j+1) := ⟨le_rfl, by linarith⟩
    unfold Gc
    rw [x, cd_cell P 0 j m, ht_cell P j m, sub_self, g_zero]
    unfold Vj Mj
    rw [show j/6 = q by omega, show (j%6).toNat = p by omega]
  have odd : ∀ (q : ℤ) (p : ℕ), p < 6 → Gc P e1 e2 v 0 ((12*q + (2*p+1 : ℕ) : ℤ) : ℝ)
      = pt e1 e2 v (if p = 5 then V P 0 (q+1) 0 else V P 0 q (p+1)) ((Mp P q p : ℝ)/2) := by
    intro q p p6
    set j : ℤ := 6*q + p with hj
    have x : ((12*q + (2*p+1 : ℕ) : ℤ) : ℝ) = 2*(j:ℝ)+1 := by rw [hj]; push_cast; ring
    have m : (2*(j:ℝ)+1) ∈ Icc (2*j+1:ℝ) (2*j+2) := ⟨le_rfl, by linarith⟩
    unfold Gc
    rw [x, cd_joint P 0 j m, ht_joint P j m, sub_self, sub_zero, one_mul, zero_mul, add_zero, g_one]
    unfold Mj
    rw [Vj_succ, show j/6 = q by omega, show (j%6).toNat = p by omega]
    have c : (j % 6 = 5) = (p = 5) := propext (by omega)
    simp only [c]
  rcases eq_or_lt_of_le k12 with h | h
  · rw [if_pos h, if_pos h, h]
    have := even (q+1) 0 (by omega)
    rw [show ((12*q + ((12:ℕ):ℤ) : ℤ)) = 12*(q+1) + ((2*0 : ℕ) : ℤ) by push_cast; ring, this]
    rfl
  rw [if_neg (by omega), if_neg (by omega)]
  unfold pc pz
  rcases Nat.even_or_odd' k with ⟨p, rfl | rfl⟩
  · rw [if_pos (by omega), show 2*p/2 = p by omega, even q p (by omega)]
  · rw [if_neg (by omega), show (2*p+1)/2 = p by omega, odd q p (by omega)]
    have c : (2*p+1 = 11) = (p = 5) := propext (by omega)
    simp only [c]

/-- at `d = 0` the curve is affine on every unit cell -/
theorem Gc0_affine (m : ℤ) (x : ℝ) (hx : x ∈ Icc (m:ℝ) (m+1)) : Gc P e1 e2 v 0 x
    = Gc P e1 e2 v 0 m + (x - m) • (Gc P e1 e2 v 0 ((m+1 : ℤ) : ℝ) - Gc P e1 e2 v 0 m) := by
  have key : ∀ (c c0 c1 : ℂ) (h h0 h1 : ℝ) (u : ℝ), c = c0 + (u:ℂ) * (c1 - c0) → h = h0 + u * (h1 - h0) →
      pt e1 e2 v c h = pt e1 e2 v c0 h0 + u • (pt e1 e2 v c1 h1 - pt e1 e2 v c0 h0) := by
    intro c c0 c1 h h0 h1 u a b
    rw [pt_sub, pt_smul, pt_add, a, b]
  have m1 : ((m+1 : ℤ) : ℝ) = (m:ℝ)+1 := by push_cast; ring
  unfold Gc
  rw [m1]
  obtain ⟨j, h | h⟩ := parity m
  · have mr : (m:ℝ) = 2*(j:ℝ) := by rw [h]; push_cast; ring
    rw [mr] at hx ⊢
    have a : (2*(j:ℝ)) ∈ Icc (2*j:ℝ) (2*j+1) := ⟨le_rfl, by linarith⟩
    have b : (2*(j:ℝ)+1) ∈ Icc (2*j:ℝ) (2*j+1) := ⟨by linarith, le_rfl⟩
    refine key _ _ _ _ _ _ _ ?_ ?_
    · rw [cd_cell P 0 j hx, cd_cell P 0 j a, cd_cell P 0 j b, sub_self, add_sub_cancel_left,
        g_zero_d P j (x - 2*j), g_zero_d P j 0, g_zero_d P j 1]
      push_cast; ring
    · rw [ht_cell P j hx, ht_cell P j a, ht_cell P j b]; ring
  · have mr : (m:ℝ) = 2*(j:ℝ)+1 := by rw [h]; push_cast; ring
    rw [mr] at hx ⊢
    have e : (2*(j:ℝ)+1+1) = 2*j+2 := by ring
    rw [e] at hx ⊢
    have a : (2*(j:ℝ)+1) ∈ Icc (2*j+1:ℝ) (2*j+2) := ⟨le_rfl, by linarith⟩
    have b : (2*(j:ℝ)+2) ∈ Icc (2*j+1:ℝ) (2*j+2) := ⟨by linarith, le_rfl⟩
    refine key _ _ _ _ _ _ _ ?_ ?_
    · rw [cd_joint P 0 j hx, cd_joint P 0 j a, cd_joint P 0 j b]; ring
    · rw [ht_joint P j hx, ht_joint P j a, ht_joint P j b]; ring

include hv in
/-- **At `d = 0` the curve is the polygon.** -/
theorem Gc0_path (x : ℝ) : Gc P e1 e2 v 0 x = C.path (rtime P x) := by
  set m := ⌊x⌋ with hm
  have hx : x ∈ Icc (m:ℝ) (m+1) := ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  set q := m/12 with hq
  set k := (m%12).toNat with hk
  have k11 : k ≤ 11 := by omega
  have e : m = 12*q + k := by omega
  have e' : m + 1 = 12*q + ((k+1 : ℕ) : ℤ) := by push_cast; omega
  obtain ⟨g1, g2, g3, g4⟩ := good P q k k11
  obtain ⟨mono, seg⟩ := segment P q k k11
  -- the point at the end of the step
  have next : Gc P e1 e2 v 0 ((m+1 : ℤ) : ℝ) = pt e1 e2 v (Φc P q (φ P q (k+1))) (Φz P q (φ P q (k+1)))
      ∧ φ P q (k+1) ≤ 2 + len P q := by
    rw [e', Gc0_node P q (k+1) (by omega)]
    by_cases last : k+1 = 12
    · rw [if_pos last, if_pos last, last, φ_end]
      obtain ⟨h1, h2, -, -⟩ := good P (q+1) 0 (by omega)
      have a : φ P (q+1) 0 = 1/2 := by unfold φ; rw [if_pos rfl]
      obtain ⟨o1, o2⟩ := Φ_out P q (1 + len P q + 1/2) (by linarith)
      obtain ⟨i1, i2⟩ := Φ_in P (q+1) (1/2) (by norm_num)
      refine ⟨?_, by linarith⟩
      rw [h1, h2, a, i1, i2, o1, o2, zin_next, S_succ]
      congr 1
      push_cast; ring
    · rw [if_neg last, if_neg last]
      obtain ⟨h1, h2, -, h4⟩ := good P q (k+1) (by omega)
      exact ⟨by rw [h1, h2], h4⟩
  have here : Gc P e1 e2 v 0 m = pt e1 e2 v (Φc P q (φ P q k)) (Φz P q (φ P q k)) := by
    conv_lhs => rw [e]
    rw [Gc0_node P q k (by omega), if_neg (by omega), if_neg (by omega), g1, g2]
  set u := x - (m:ℝ) with hu
  have u0 : 0 ≤ u := by rw [hu]; linarith [hx.1]
  have u1 : u ≤ 1 := by rw [hu]; linarith [hx.2]
  set s0 := φ P q k with hs0
  set s1 := φ P q (k+1) with hs1
  set s := s0 + u * (s1 - s0) with hs
  have s_lo : s0 ≤ s := by have := mul_nonneg u0 (sub_nonneg.2 mono); rw [hs]; linarith
  have s_hi : s ≤ s1 := by
    have := mul_le_mul_of_nonneg_right u1 (sub_nonneg.2 mono)
    rw [hs]; linarith
  have tv : rtime P x = (E P q : ℝ) + s := by
    rw [rtime_cell P m x hx, ← hu, e', σ_at P q (k+1) (by omega), ← hs1]
    have : σ P m = E P q + s0 := by
      conv_lhs => rw [e]
      exact σ_at P q k (by omega)
    rw [this, hs]; ring
  rw [Gc0_affine P m x hx, ← hu, here, next.1, tv, path_Φ P C hv q s (g3.trans s_lo) (s_hi.trans next.2),
    pt_sub, pt_smul, pt_add]
  have lin : Φc P q s = Φc P q s0 + (u:ℂ) * (Φc P q s1 - Φc P q s0) ∧ Φz P q s = Φz P q s0 + u * (Φz P q s1 - Φz P q s0) := by
    have cast : (s:ℂ) = s0 + u * (s1 - s0) := by rw [hs]; push_cast; ring
    rcases seg with c | ⟨c, d⟩ | c
    · obtain ⟨a1, a2⟩ := Φ_in P q s0 (mono.trans c)
      obtain ⟨b1, b2⟩ := Φ_in P q s1 c
      obtain ⟨c1, c2⟩ := Φ_in P q s (s_hi.trans c)
      rw [a1, a2, b1, b2, c1, c2]
      constructor
      · push_cast; rw [cast]; ring
      · ring
    · obtain ⟨a1, a2⟩ := Φ_col P q s0 c (mono.trans d)
      obtain ⟨b1, b2⟩ := Φ_col P q s1 (c.trans mono) d
      obtain ⟨c1, c2⟩ := Φ_col P q s (c.trans s_lo) (s_hi.trans d)
      rw [a1, a2, b1, b2, c1, c2]
      constructor
      · ring
      · rw [hs]; ring
    · obtain ⟨a1, a2⟩ := Φ_out P q s0 c
      obtain ⟨b1, b2⟩ := Φ_out P q s1 (c.trans mono)
      obtain ⟨c1, c2⟩ := Φ_out P q s (c.trans s_lo)
      rw [a1, a2, b1, b2, c1, c2]
      constructor
      · push_cast; rw [cast]; ring
      · ring
  rw [← lin.1, ← lin.2]

end Sharp
end Lattice
