/- A closed self-avoiding lattice polygon as a link in the sense of `Ropelength`. -/
import Lattice.Polygon
import Ropelength.LinkEquiv
import Ropelength.Cells

open Ropelength Real Set
open scoped Topology

namespace Lattice

/-- A closed self-avoiding polygon of the cubic lattice with `n` edges, given by its steps. No other condition. -/
structure Closed (n : ℕ) [NeZero n] where
  w : ZMod n → Step
  /-- more than two edges -/
  two_lt : 2 < n
  /-- the walk closes up -/
  closes : ∑ i, (w i).vec = 0
  /-- the `n` vertices are distinct -/
  simple : Function.Injective (vertex w)

def Polygon.closed {n : ℕ} [NeZero n] (P : Polygon n) : Closed n := ⟨P.w, P.two_lt, P.closes, P.simple⟩

/-- the point of space with the given integer coordinates -/
noncomputable def toE (p : Int × Int × Int) : E3 := !₂[(p.1:ℝ), (p.2.1:ℝ), (p.2.2:ℝ)]

theorem toE_apply (p : Int × Int × Int) :
    toE p 0 = (p.1:ℝ) ∧ toE p 1 = (p.2.1:ℝ) ∧ toE p 2 = (p.2.2:ℝ) := ⟨rfl, rfl, rfl⟩

theorem toE_add (p q : Int × Int × Int) : toE (p + q) = toE p + toE q := by
  ext i; fin_cases i <;> simp [toE]

theorem toE_inj {p q : Int × Int × Int} (h : toE p = toE q) : p = q := by
  have a : (p.1:ℝ) = q.1 := congrArg (fun x : E3 => x 0) h
  have b : (p.2.1:ℝ) = q.2.1 := congrArg (fun x : E3 => x 1) h
  have c : (p.2.2:ℝ) = q.2.2 := congrArg (fun x : E3 => x 2) h
  exact Prod.ext (by exact_mod_cast a) (Prod.ext (by exact_mod_cast b) (by exact_mod_cast c))

namespace Closed
variable {n : ℕ} [NeZero n] (C : Closed n)

theorem v_succ (i : ZMod n) : vertex C.w (i+1) = vertex C.w i + (C.w i).vec := by
  have : Fact (1 < n) := ⟨by have := C.two_lt; omega⟩
  unfold vertex
  by_cases h : i.val + 1 < n
  · rw [ZMod.val_add_of_lt (by rwa [ZMod.val_one]), ZMod.val_one, Finset.sum_range_succ, ZMod.natCast_rightInverse i]
  · have e : i.val + 1 = n := by have := ZMod.val_lt i; omega
    have z : i + 1 = 0 := by
      have : ((i.val + 1 : ℕ) : ZMod n) = 0 := by rw [e, ZMod.natCast_self]
      rwa [Nat.cast_add, ZMod.natCast_rightInverse i, Nat.cast_one] at this
    have s := Finset.sum_range_succ (fun k : ℕ => (C.w k).vec) i.val
    rw [e, sum_range_cast (fun k => (C.w k).vec), C.closes, ZMod.natCast_rightInverse i] at s
    rw [z, ZMod.val_zero, Finset.sum_range_zero]; exact s

/-- the vertex number `m` -/
noncomputable def vx (m : ℤ) : E3 := toE (vertex C.w (m : ZMod n))
/-- the edge number `m`, as a vector -/
noncomputable def ed (m : ℤ) : E3 := toE (C.w (m : ZMod n)).vec

theorem vx_succ (m : ℤ) : C.vx (m+1) = C.vx m + C.ed m := by
  unfold vx ed; rw [Int.cast_add, Int.cast_one, v_succ, toE_add]

/-- the polygon run through at unit speed: the edge `m` on `[m, m+1]` -/
noncomputable def path (t : ℝ) : E3 := C.vx ⌊t⌋ + (t - ⌊t⌋) • C.ed ⌊t⌋

theorem path_cell (m : ℤ) : ∀ t ∈ Icc (m:ℝ) (m+1), C.path t = C.vx m + (t - m) • C.ed m := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with h | h
  · have f : ⌊t⌋ = m := Int.floor_eq_iff.2 ⟨ht.1, h⟩
    unfold path; rw [f]
  · have f : ⌊t⌋ = m+1 := by rw [h]; exact_mod_cast Int.floor_intCast (R := ℝ) (m+1)
    unfold path; rw [f, h]
    push_cast
    rw [sub_self, zero_smul, add_zero, add_sub_cancel_left, one_smul, C.vx_succ]

theorem path_deriv (m : ℤ) (t : ℝ) (ht : t ∈ Icc (m:ℝ) (m+1)) :
    HasDerivWithinAt C.path (C.ed m) (Icc (m:ℝ) (m+1)) t := by
  have d : HasDerivAt (fun t : ℝ => C.vx m + (t - m) • C.ed m) (C.ed m) t := by
    simpa using (((hasDerivAt_id t).sub_const (m:ℝ)).smul_const (C.ed m)).const_add (C.vx m)
  exact d.hasDerivWithinAt.congr (C.path_cell m) (C.path_cell m t ht)

theorem path_cont : Continuous C.path :=
  continuous_of_cells fun m t ht => (C.path_deriv m t ht).continuousWithinAt

theorem cast_add_n (m : ℤ) : ((m + n : ℤ) : ZMod n) = (m : ZMod n) := by
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

theorem path_periodic : Function.Periodic C.path (n:ℝ) := fun t => by
  have f : ⌊t + (n:ℝ)⌋ = ⌊t⌋ + n := Int.floor_add_natCast t n
  unfold path vx ed
  rw [f, cast_add_n]
  congr 2
  push_cast; ring

theorem unit_vec : ∀ a : Step, a.vec ≠ 0 := by decide

theorem ed_ne (m : ℤ) : C.ed m ≠ 0 := fun h => by
  have z : toE 0 = 0 := by ext i; fin_cases i <;> simp [toE]
  exact unit_vec _ (toE_inj (h.trans z.symm))

/-- the coordinates of a point as a function -/
def co (p : Int × Int × Int) : Fin 3 → ℤ := ![p.1, p.2.1, p.2.2]

theorem toE_co (p : Int × Int × Int) (i : Fin 3) : toE p i = (co p i : ℝ) := by fin_cases i <;> rfl

theorem co_add (p q : Int × Int × Int) (i : Fin 3) : co (p + q) i = co p i + co q i := by fin_cases i <;> rfl

theorem co_inj {p q : Int × Int × Int} (h : ∀ i, co p i = co q i) : p = q :=
  Prod.ext (h 0) (Prod.ext (h 1) (h 2))

theorem step_axis : ∀ u : Step, ∃ i : Fin 3, (co u.vec i = 1 ∨ co u.vec i = -1) ∧ ∀ j ≠ i, co u.vec j = 0 := by decide
theorem step_same : ∀ u v : Step, ∀ i : Fin 3, co u.vec i ≠ 0 → co v.vec i = co u.vec i → u = v := by decide
theorem step_opp : ∀ u v : Step, ∀ i : Fin 3, co u.vec i ≠ 0 → co v.vec i = -co u.vec i → v = u.opp := by decide
theorem step_val : ∀ u : Step, ∀ i : Fin 3, co u.vec i = -1 ∨ co u.vec i = 0 ∨ co u.vec i = 1 := by decide

/-- an integer strictly between `-1` and `1` is zero -/
theorem int_small (k : ℤ) (x : ℝ) (h : (k:ℝ) = x) (l : -1 < x) (r : x < 1) : x = 0 := by
  have l' : -1 < k := by exact_mod_cast (h ▸ l : (-1:ℝ) < k)
  have r' : k < 1 := by exact_mod_cast (h ▸ r : (k:ℝ) < 1)
  have : k = 0 := by omega
  rw [← h, this]; simp

/-- two points on lattice edges `p + a·u = q + b·v` with `a, b ∈ [0,1)` -/
theorem meet {p q : Int × Int × Int} {u v : Step} {a b : ℝ} (a0 : 0 ≤ a) (a1 : a < 1) (b0 : 0 ≤ b) (b1 : b < 1)
    (e : toE p + a • toE u.vec = toE q + b • toE v.vec) :
    (a = b ∧ p = q ∧ (a = 0 ∨ u = v)) ∨ (v = u.opp ∧ q = p + u.vec ∧ a + b = 1) := by
  have E : ∀ i, ((co q i - co p i : ℤ) : ℝ) = a * co u.vec i - b * co v.vec i := fun i => by
    have h := congrArg (fun x : E3 => x i) e
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE_co] at h
    push_cast; linarith
  have unit : ∀ (w : Step) (i), |(co w.vec i : ℝ)| ≤ 1 := fun w i => by
    rcases step_val w i with h | h | h <;> rw [h] <;> simp
  obtain ⟨i, ui, uj⟩ := step_axis u
  obtain ⟨k, vk, vj⟩ := step_axis v
  by_cases ha : a = 0
  · have pq : ∀ j, ((co q j - co p j : ℤ) : ℝ) = -(b * co v.vec j) := fun j => by rw [E, ha]; ring
    have z : ∀ j, b * co v.vec j = 0 := fun j => by
      have h := int_small _ _ (pq j)
      have := abs_le.1 (unit v j)
      have := h (by nlinarith) (by nlinarith)
      linarith
    have hb : b = 0 := by
      have := z k
      rcases vk with h | h <;> rw [h] at this <;> simpa using this
    refine Or.inl ⟨by rw [ha, hb], co_inj fun j => ?_, Or.inl ha⟩
    have := pq j
    rw [hb, zero_mul, neg_zero] at this
    have : co q j - co p j = 0 := by exact_mod_cast this
    omega
  have apos : 0 < a := lt_of_le_of_ne a0 (Ne.symm ha)
  have u0 : co u.vec i ≠ 0 := by omega
  have vi : co v.vec i ≠ 0 := by
    intro h
    have h' := E i
    rw [h, Int.cast_zero, mul_zero, sub_zero] at h'
    refine ha ?_
    have key : a * (co u.vec i : ℝ) = 0 := by
      refine int_small _ _ h' ?_ ?_ <;> rcases ui with c | c <;> rw [c] <;> push_cast <;> linarith
    rcases ui with c | c <;> rw [c] at key <;> simpa using key
  have ik : i = k := by
    by_contra h; exact vi (vj i h)
  subst ik
  have off : ∀ j ≠ i, co p j = co q j := fun j hj => by
    have := E j
    rw [uj j hj, vj j hj] at this
    simp only [Int.cast_zero, mul_zero, sub_zero, Int.cast_eq_zero] at this
    omega
  have cases : co v.vec i = co u.vec i ∨ co v.vec i = -co u.vec i := by omega
  rcases cases with c | c
  · have uv := step_same u v i u0 c
    have h := E i
    rw [c, ← sub_mul] at h
    have key : (a - b) * (co u.vec i : ℝ) = 0 := by
      refine int_small _ _ h ?_ ?_ <;> rcases ui with d | d <;> rw [d] <;> push_cast <;> linarith
    have ab : a = b := by
      rcases ui with d | d <;> rw [d] at key <;> push_cast at key <;> linarith
    refine Or.inl ⟨ab, co_inj fun j => ?_, Or.inr uv⟩
    by_cases hj : j = i
    · subst hj
      rw [ab, sub_self, zero_mul] at h
      have : co q j - co p j = 0 := by exact_mod_cast h
      omega
    · exact off j hj
  · have h := E i
    rw [c] at h
    have h' : (((co q i - co p i) * co u.vec i : ℤ) : ℝ) = a + b := by
      rw [Int.cast_mul, h]
      rcases ui with d | d <;> rw [d] <;> push_cast <;> ring
    have lo : 0 < (co q i - co p i) * co u.vec i := by
      have : (0:ℝ) < (((co q i - co p i) * co u.vec i : ℤ) : ℝ) := by rw [h']; linarith
      exact_mod_cast this
    have hi : (co q i - co p i) * co u.vec i < 2 := by
      have : (((co q i - co p i) * co u.vec i : ℤ) : ℝ) < 2 := by rw [h']; linarith
      exact_mod_cast this
    have one : (co q i - co p i) * co u.vec i = 1 := by omega
    refine Or.inr ⟨step_opp u v i u0 c, co_inj fun j => ?_, by rw [one] at h'; push_cast at h'; linarith⟩
    rw [co_add]
    by_cases hj : j = i
    · subst hj
      rcases ui with d | d <;> rw [d] at one ⊢ <;> omega
    · rw [uj j hj, off j hj, add_zero]

theorem path_simple (s s' : ℝ) (e : C.path s = C.path s') : ∃ m : ℤ, s' = s + m * (n:ℝ) := by
  have two := C.two_lt
  have f1 := Int.floor_le s
  have f2 := Int.lt_floor_add_one s
  have g1 := Int.floor_le s'
  have g2 := Int.lt_floor_add_one s'
  have vert : ∀ m m' : ℤ, vertex C.w (m : ZMod n) = vertex C.w (m' : ZMod n) → ∃ k : ℤ, m' = m + k * n :=
    fun m m' h => by
      have := C.simple h
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
      exact ⟨k, by rw [mul_comm]; omega⟩
  rcases meet (by linarith) (by linarith) (by linarith) (by linarith) e with ⟨ab, pq, -⟩ | ⟨o, q, ab⟩
  · obtain ⟨k, hk⟩ := vert _ _ pq
    refine ⟨k, ?_⟩
    have : ((⌊s'⌋ : ℤ) : ℝ) = ⌊s⌋ + k * n := by exact_mod_cast hk
    linarith
  · exfalso
    set m := ⌊s⌋
    set m' := ⌊s'⌋
    have q' : vertex C.w (m' : ZMod n) = vertex C.w ((m+1 : ℤ) : ZMod n) := by
      rw [q, Int.cast_add, Int.cast_one, v_succ]
    obtain ⟨k, hk⟩ := vert _ _ q'.symm
    have back : vertex C.w ((m'+1 : ℤ) : ZMod n) = vertex C.w (m : ZMod n) := by
      rw [Int.cast_add, Int.cast_one, v_succ, o, q, add_assoc]
      have : ∀ u : Step, u.vec + u.opp.vec = 0 := by decide
      rw [this, add_zero]
    obtain ⟨j, hj⟩ := vert _ _ back.symm
    have two' : (2:ℤ) = (j - k) * n := by
      have : m + 2 = m + (j - k) * n := by
        rw [sub_mul]; linarith
      omega
    have n2 : (2:ℤ) < n := by exact_mod_cast two
    rcases le_or_gt (j - k) 0 with h | h
    · nlinarith
    · nlinarith

/-- the polygon as a knot -/
noncomputable def link : Link where
  n := 1
  γ _ := C.path
  ℓ _ := n
  ℓ_pos _ := Nat.cast_pos.2 (by have := C.two_lt; omega)
  cont _ := C.path_cont
  periodic _ := C.path_periodic
  simple i j s s' e := ⟨Subsingleton.elim i j, C.path_simple s s' e⟩
  pieces _ := by
    refine ⟨n, fun j => ((j:ℕ) : ℝ), fun a b ab => by simpa using ab, by simp, fun j => ?_⟩
    have e1 : ((j.castSucc : ℕ) : ℝ) = ((j:ℕ) : ℤ) := by simp
    have e2 : ((j.succ : ℕ) : ℝ) = ((j:ℕ) : ℤ) + 1 := by simp
    simp only [e1, e2]
    generalize (((j:ℕ) : ℤ)) = m
    have lt : (m:ℝ) < m + 1 := by linarith
    have d : ∀ t ∈ Icc (m:ℝ) (m+1), derivWithin C.path (Icc (m:ℝ) (m+1)) t = C.ed m := fun t ht =>
      (C.path_deriv m t ht).derivWithin (uniqueDiffOn_Icc lt t ht)
    refine ⟨?_, fun t ht => by rw [d t ht]; exact C.ed_ne m⟩
    refine ContDiffOn.congr (f := fun t : ℝ => C.vx m + (t - m) • C.ed m) ?_ (C.path_cell m)
    exact (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).contDiffOn

/-- sanity test: the unit square is a closed polygon with 4 edges -/
def square : Closed 4 where
  w := ![0, 2, 1, 3]
  two_lt := by omega
  closes := by decide
  simple := by decide +kernel

end Closed

/-- the unknot: isotopic to the boundary of a unit square -/
def IsUnknot (K : Link) : Prop := K.Equiv Closed.square.link

end Lattice
