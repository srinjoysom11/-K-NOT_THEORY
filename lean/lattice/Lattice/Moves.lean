/- Moves that change a lattice polygon across one unit square, or across one unit cube, without changing its knot
type, and the two shortening moves (`lem:uturn` and the Empty-Box lemma).

* `face_cut`: three sides of a square are replaced by the fourth one (`face_grow`: the reverse);
* `face_flip`: two sides of a square are replaced by the other two;
* `box_cut`: `a,b,c,-a,-b` is replaced by `c`. The moving arc goes through the inside of the cube, so the other
  vertices of the cube may be used;
* `shorten` (`open_moves`), `flip_shortens`.

Everything uses one isotopy lemma, `Poly.iso`, hence the isotopy extension theorem. -/
import Lattice.Poly

open Ropelength Real Set
open scoped RealInnerProductSpace

namespace Lattice

/-! ### Integer vectors -/

/-- the scalar product of two points of the lattice -/
def idot (p q : Int × Int × Int) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

theorem inner_toE (p q : Int × Int × Int) : ⟪toE p, toE q⟫ = (idot p q : ℝ) := by
  simp [toE, idot, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem idot_add_left (p q r : Int × Int × Int) : idot (p + q) r = idot p r + idot q r := by
  simp [idot]; ring
theorem idot_zsmul_left (k : ℤ) (p r : Int × Int × Int) : idot (k • p) r = k * idot p r := by
  simp [idot]; ring

theorem idot_self : ∀ a : Step, idot a.vec a.vec = 1 := by decide
theorem idot_perp : ∀ a b : Step, a.axis ≠ b.axis → idot a.vec b.vec = 0 := by decide
theorem idot_back : ∀ z a : Step, z ≠ a.opp → 0 ≤ idot z.vec a.vec := by decide
theorem vec_ne_zero : ∀ a : Step, a.vec ≠ 0 := by decide
theorem third_axis : ∀ a b : Step, ∃ c : Step, c.axis ≠ a.axis ∧ c.axis ≠ b.axis := by decide

theorem inner_step (a : Step) : ⟪toE a.vec, toE a.vec⟫ = 1 := by rw [inner_toE, idot_self]; simp
theorem inner_perp {a b : Step} (h : a.axis ≠ b.axis) : ⟪toE a.vec, toE b.vec⟫ = 0 := by
  rw [inner_toE, idot_perp a b h]; simp
theorem inner_back {z a : Step} (h : z ≠ a.opp) : 0 ≤ ⟪toE z.vec, toE a.vec⟫ := by
  rw [inner_toE]; exact_mod_cast idot_back z a h
theorem toE_step_ne (a : Step) : toE a.vec ≠ 0 := fun h => by
  have := inner_step a; rw [h] at this; simp at this

/-- two edges with a scalar product that is not negative do not double back -/
theorem fwd_of {e f : E3} (he : e ≠ 0) (hf : f ≠ 0) (h : 0 ≤ ⟪e, f⟫) : Poly.Fwd e f := by
  refine ⟨e + f, ?_, ?_⟩
  · rw [inner_add_left, real_inner_comm e f]
    exact add_pos_of_pos_of_nonneg (real_inner_self_pos.2 he) h
  · rw [inner_add_left]
    exact add_pos_of_nonneg_of_pos h (real_inner_self_pos.2 hf)

/-! ### A lattice edge and the unit cube -/

theorem decomp (a b c : Step) (ab : a.axis ≠ b.axis) (ac : a.axis ≠ c.axis) (bc : b.axis ≠ c.axis)
    (d : Int × Int × Int) : d = idot d a.vec • a.vec + idot d b.vec • b.vec + idot d c.vec • c.vec := by
  obtain ⟨x, y, z⟩ := d
  fin_cases a <;> fin_cases b <;> (first | exact absurd rfl ab | skip) <;> fin_cases c <;>
    (first | exact absurd rfl ac | exact absurd rfl bc | simp [idot, Step.vec])

theorem step_of_axes : ∀ a b c e : Step, a.axis ≠ b.axis → a.axis ≠ c.axis → b.axis ≠ c.axis →
    (e = a ∨ e = a.opp) ∨ (e = b ∨ e = b.opp) ∨ (e = c ∨ e = c.opp) := by decide
theorem axis_opp : ∀ a : Step, a.opp.axis = a.axis := by decide
theorem vec_opp' : ∀ a : Step, a.opp.vec = (-1 : ℤ) • a.vec := by decide

/-- the corner of the cube at `p` with sides `a, b, c` -/
def corner3 (p : Int × Int × Int) (a b c : Step) (i j k : ℤ) : Int × Int × Int :=
  p + i • a.vec + j • b.vec + k • c.vec

/-- a coordinate that the edge does not change -/
theorem coord_fixed (α : ℤ) (x : ℝ) (h : (α:ℝ) = x) (x0 : 0 ≤ x) (x1 : x ≤ 1) : (α = 0 ∨ α = 1) ∧ x = α := by
  have a : 0 ≤ α := by exact_mod_cast (h ▸ x0 : (0:ℝ) ≤ α)
  have b : α ≤ 1 := by exact_mod_cast (h ▸ x1 : (α:ℝ) ≤ 1)
  exact ⟨by omega, h.symm⟩

/-- the coordinate along the edge -/
theorem coord_moves (α s : ℤ) (hs : s = 1 ∨ s = -1) (l x : ℝ) (l0 : 0 < l) (l1 : l < 1) (h : (α:ℝ) + l * s = x)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) : (α = 0 ∨ α = 1) ∧ (α + s = 0 ∨ α + s = 1) ∧ 0 < x ∧ x < 1 := by
  rcases hs with s1 | s1 <;> subst s1 <;> push_cast at h
  · have a : -1 < α := by exact_mod_cast (show (-1:ℝ) < α by linarith)
    have b : α < 1 := by exact_mod_cast (show (α:ℝ) < 1 by linarith)
    have : α = 0 := by omega
    subst this; push_cast at h
    exact ⟨Or.inl rfl, Or.inr rfl, by linarith, by linarith⟩
  · have a : 0 < α := by exact_mod_cast (show (0:ℝ) < α by linarith)
    have b : α < 2 := by exact_mod_cast (show (α:ℝ) < 2 by linarith)
    have : α = 1 := by omega
    subst this; push_cast at h
    exact ⟨Or.inr rfl, Or.inl (by norm_num), by linarith, by linarith⟩

/-- **A lattice edge that meets the closed unit cube** meets it in a corner, or is one of its edges. -/
theorem meet_cube (p A : Int × Int × Int) (a b c e : Step) (ab : a.axis ≠ b.axis) (ac : a.axis ≠ c.axis)
    (bc : b.axis ≠ c.axis) (l x y z : ℝ) (l0 : 0 ≤ l) (l1 : l < 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (E : toE A + l • toE e.vec = toE p + x • toE a.vec + y • toE b.vec + z • toE c.vec) :
    ∃ i j k : ℤ, (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ (k = 0 ∨ k = 1) ∧ A = corner3 p a b c i j k ∧
      ((l = 0 ∧ x = i ∧ y = j ∧ z = k) ∨
        (0 < l ∧ ∃ i' j' k' : ℤ, (i' = 0 ∨ i' = 1) ∧ (j' = 0 ∨ j' = 1) ∧ (k' = 0 ∨ k' = 1) ∧
          A + e.vec = corner3 p a b c i' j' k' ∧
          ((e.axis = c.axis ∧ x = i ∧ y = j ∧ 0 < z ∧ z < 1 ∧ i' = i ∧ j' = j) ∨
            (e.axis ≠ c.axis ∧ z = k ∧ k' = k)))) := by
  set α := idot (A + -p) a.vec with hα
  set β := idot (A + -p) b.vec with hβ
  set γ := idot (A + -p) c.vec with hγ
  have hA : A = corner3 p a b c α β γ := by
    have d := decomp a b c ab ac bc (A + -p)
    rw [← hα, ← hβ, ← hγ] at d
    unfold corner3
    rw [add_assoc, add_assoc, ← add_assoc (α • a.vec), ← d]; abel
  -- the three coordinates of the point
  have proj : ∀ d : Step, (idot (A + -p) d.vec : ℝ) + l * ⟪toE e.vec, toE d.vec⟫
      = x * ⟪toE a.vec, toE d.vec⟫ + y * ⟪toE b.vec, toE d.vec⟫ + z * ⟪toE c.vec, toE d.vec⟫ := fun d => by
    have h := congrArg (fun q : E3 => ⟪q, toE d.vec⟫) E
    simp only [inner_add_left, real_inner_smul_left, inner_toE] at h
    simp only [inner_toE, idot_add_left]
    have n : idot (-p) d.vec = -idot p d.vec := by simp [idot]; ring
    rw [n]; push_cast; linarith
  have pa := proj a
  have pb := proj b
  have pc := proj c
  rw [← hα, inner_step, inner_perp ab.symm, inner_perp ac.symm] at pa
  rw [← hβ, inner_perp ab, inner_step, inner_perp bc.symm] at pb
  rw [← hγ, inner_perp ac, inner_perp bc, inner_step] at pc
  simp only [mul_one, mul_zero, add_zero, zero_add] at pa pb pc
  rcases eq_or_lt_of_le l0 with lz | lp
  · rw [← lz, zero_mul, add_zero] at pa pb pc
    obtain ⟨u1, v1⟩ := coord_fixed α x pa x0 x1
    obtain ⟨u2, v2⟩ := coord_fixed β y pb y0 y1
    obtain ⟨u3, v3⟩ := coord_fixed γ z pc z0 z1
    exact ⟨α, β, γ, u1, u2, u3, hA, Or.inl ⟨lz.symm, v1, v2, v3⟩⟩
  have Ae : ∀ s : ℤ, ∀ d : Step, e.vec = s • d.vec → A + e.vec = corner3 p a b c α β γ + s • d.vec :=
    fun s d h => by rw [h, ← hA]
  have sgn : ∀ d : Step, (e = d ∨ e = d.opp) → ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ e.vec = s • d.vec ∧
      ⟪toE e.vec, toE d.vec⟫ = (s:ℝ) ∧ e.axis = d.axis := by
    rintro d (h | h) <;> subst h
    · exact ⟨1, Or.inl rfl, (one_zsmul _).symm, by rw [inner_step]; simp, rfl⟩
    · refine ⟨-1, Or.inr rfl, vec_opp' d, ?_, axis_opp d⟩
      rw [inner_toE, vec_opp', idot_zsmul_left, idot_self]; simp
  have perp : ∀ d d' : Step, e.axis = d.axis → d.axis ≠ d'.axis → ⟪toE e.vec, toE d'.vec⟫ = 0 :=
    fun d d' h h' => inner_perp (h ▸ h')
  rcases step_of_axes a b c e ab ac bc with h | h | h
  · obtain ⟨s, hs, ev, ip, ax⟩ := sgn a h
    rw [ip] at pa
    rw [perp a b ax ab, mul_zero, add_zero] at pb
    rw [perp a c ax ac, mul_zero, add_zero] at pc
    obtain ⟨u1, u1', -, -⟩ := coord_moves α s hs l x lp l1 pa x0 x1
    obtain ⟨u2, v2⟩ := coord_fixed β y pb y0 y1
    obtain ⟨u3, v3⟩ := coord_fixed γ z pc z0 z1
    refine ⟨α, β, γ, u1, u2, u3, hA, Or.inr ⟨lp, α + s, β, γ, u1', u2, u3, ?_, Or.inr ⟨ax ▸ ac, v3, rfl⟩⟩⟩
    rw [Ae s a ev]; unfold corner3; module
  · obtain ⟨s, hs, ev, ip, ax⟩ := sgn b h
    rw [ip] at pb
    rw [perp b a ax ab.symm, mul_zero, add_zero] at pa
    rw [perp b c ax bc, mul_zero, add_zero] at pc
    obtain ⟨u1, v1⟩ := coord_fixed α x pa x0 x1
    obtain ⟨u2, u2', -, -⟩ := coord_moves β s hs l y lp l1 pb y0 y1
    obtain ⟨u3, v3⟩ := coord_fixed γ z pc z0 z1
    refine ⟨α, β, γ, u1, u2, u3, hA, Or.inr ⟨lp, α, β + s, γ, u1, u2', u3, ?_, Or.inr ⟨ax ▸ bc, v3, rfl⟩⟩⟩
    rw [Ae s b ev]; unfold corner3; module
  · obtain ⟨s, hs, ev, ip, ax⟩ := sgn c h
    rw [ip] at pc
    rw [perp c a ax ac.symm, mul_zero, add_zero] at pa
    rw [perp c b ax bc.symm, mul_zero, add_zero] at pb
    obtain ⟨u1, v1⟩ := coord_fixed α x pa x0 x1
    obtain ⟨u2, v2⟩ := coord_fixed β y pb y0 y1
    obtain ⟨u3, u3', w0, w1⟩ := coord_moves γ s hs l z lp l1 pc z0 z1
    refine ⟨α, β, γ, u1, u2, u3, hA, Or.inr ⟨lp, α, β, γ + s, u1, u2, u3', ?_, Or.inl ⟨ax, v1, v2, w0, w1, rfl, rfl⟩⟩⟩
    rw [Ae s c ev]; unfold corner3; module

/-! ### Closed polygons and their vertices -/

namespace Closed
variable {n : ℕ} [NeZero n] (C : Closed n)

/-- the vertex number `m` in the lattice -/
def U (m : ℤ) : Int × Int × Int := vertex C.w (m : ZMod n)
/-- the step number `m` -/
def st (m : ℤ) : Step := C.w (m : ZMod n)

theorem vx_eq (m : ℤ) : C.vx m = toE (C.U m) := rfl
theorem U_succ (m : ℤ) : C.U (m+1) = C.U m + (C.st m).vec := by
  unfold U st; rw [Int.cast_add, Int.cast_one, v_succ]
theorem U_zero : C.U 0 = 0 := by unfold U vertex; simp
theorem U_per (m : ℤ) : C.U (m + n) = C.U m := by unfold U; rw [cast_add_n]
theorem st_per (m : ℤ) : C.st (m + n) = C.st m := by unfold st; rw [cast_add_n]
theorem U_dvd {a b : ℤ} (h : C.U a = C.U b) : (n:ℤ) ∣ b - a :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (C.simple h)
theorem U_ne {a b : ℤ} (h1 : a < b) (h2 : b < a + n) : C.U a ≠ C.U b := fun h => by
  have := Int.le_of_dvd (by omega) (C.U_dvd h); omega
theorem U_emod (m : ℤ) : C.U (m % n) = C.U m := by
  unfold U; rw [ZMod.intCast_mod]
theorem st_emod (m : ℤ) : C.st (m % n) = C.st m := by
  unfold st; rw [ZMod.intCast_mod]
/-- no step is followed by its opposite -/
theorem no_back (m : ℤ) : C.st (m+1) ≠ (C.st m).opp := fun h => by
  have two : (2:ℤ) < n := by exact_mod_cast C.two_lt
  have z : ∀ a : Step, a.vec + a.opp.vec = 0 := by decide
  have e : C.U (m+2) = C.U m := by
    rw [show m + 2 = m + 1 + 1 by ring, C.U_succ, C.U_succ, h, add_assoc, z, add_zero]
  exact C.U_ne (a := m) (b := m+2) (by omega) (by omega) e.symm

theorem st_val (j : ℕ) (h : j < n) : C.st j = C.w (j : ZMod n) := by unfold st; rw [Int.cast_natCast]

theorem ext {C D : Closed n} (h : ∀ j, C.w j = D.w j) : C = D := by
  obtain ⟨w, _, _, _⟩ := C
  obtain ⟨w', _, _, _⟩ := D
  have : w = w' := funext h
  subst this; rfl

include C in
theorem four_le : 4 ≤ n := by
  have two := C.two_lt
  by_contra h
  have n3 : n = 3 := by omega
  have e : C.U 3 = C.U 0 := by
    have a := C.U_per 0
    have c : (n:ℤ) = 3 := by omega
    rwa [zero_add, c] at a
  have h3 : C.U 3 = C.U 0 + (C.st 0).vec + (C.st 1).vec + (C.st 2).vec := by
    rw [← C.U_succ, show (0:ℤ)+1 = 1 by ring, ← C.U_succ, show (1:ℤ)+1 = 2 by ring, ← C.U_succ]
    rfl
  have no : ∀ a b c : Step, a.vec + b.vec + c.vec ≠ 0 := by decide
  rw [h3, C.U_zero, zero_add] at e
  exact no _ _ _ e

/-- the closed polygon with the given vertices and steps -/
def ofVerts (N : ℕ) [NeZero N] (two : 2 < N) (V : ℤ → Int × Int × Int) (s : ℤ → Step) (h0 : V 0 = 0)
    (succ : ∀ m, V (m+1) = V m + (s m).vec) (per : ∀ m, V (m + N) = V m)
    (inj : ∀ a b, V a = V b → (N:ℤ) ∣ b - a) : Closed N where
  w j := s j.val
  two_lt := two
  closes := by
    have tele : ∀ k : ℕ, ∑ j ∈ Finset.range k, (s j).vec = V k := fun k => by
      induction k with
      | zero => simp [h0]
      | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ, succ]
    have : ∑ i : ZMod N, (s i.val).vec = ∑ j ∈ Finset.range N, (s j).vec := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (s j).vec)]
      obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by have := NeZero.ne N; omega⟩
      rfl
    rw [this, tele]
    have := per 0
    rwa [zero_add, h0] at this
  simple a b h := by
    have val : ∀ i : ZMod N, vertex (fun j : ZMod N => s j.val) i = V i.val := fun i => by
      have key : ∀ k : ℕ, k < N → ∑ j ∈ Finset.range k, (s ((j : ZMod N)).val).vec = V k := fun k hk => by
        induction k with
        | zero => simp [h0]
        | succ k ih => rw [Finset.sum_range_succ, ih (by omega), ZMod.val_natCast_of_lt (by omega), Nat.cast_succ, succ]
      exact key i.val (ZMod.val_lt i)
    rw [val, val] at h
    have d := inj _ _ h
    have la := ZMod.val_lt a
    have lb := ZMod.val_lt b
    have : (b.val:ℤ) - a.val = 0 := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; omega)
    exact ZMod.val_injective N (by omega)

theorem ofVerts_U {N : ℕ} [NeZero N] (two : 2 < N) (V s h0 succ per inj) (m : ℤ) :
    (ofVerts N two V s h0 succ per inj).U m = V m := by
  set D := ofVerts N two V s h0 succ per inj with hD
  have per' : Function.Periodic V (N:ℤ) := per
  have nn : (0:ℤ) ≤ m % N := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne N)
  have lt : m % N < N := Int.emod_lt_of_pos _ (by have := NeZero.pos N; omega)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le nn
  have kN : k < N := by omega
  have a : V m = V k := by
    have := per'.sub_int_mul_eq (x := m) (m / N)
    rw [← this, ← hk, Int.emod_def, mul_comm]
    norm_cast
  have b : D.U m = V k := by
    rw [← D.U_emod, hk]
    unfold U vertex
    rw [Int.cast_natCast, ZMod.val_natCast_of_lt kN]
    have key : ∀ i : ℕ, i ≤ k → ∑ j ∈ Finset.range i, (D.w (j : ZMod N)).vec = V i := fun i hi => by
      induction i with
      | zero => simp [h0]
      | succ i ih =>
        have : D.w (i : ZMod N) = s i := by
          change s ((i : ZMod N)).val = s i
          rw [ZMod.val_natCast_of_lt (by omega)]
        rw [Finset.sum_range_succ, ih (by omega), this, Nat.cast_succ, succ]
    exact key k le_rfl
  rw [b, a]

/-! ### The polygon as a polyline -/

theorem path_eq : C.path = Lattice.path C.vx := by
  funext t
  unfold Closed.path Lattice.path
  rw [C.vx_succ, add_sub_cancel_left]

noncomputable def poly : Poly n where
  V := C.vx
  pos := NeZero.pos n
  per m := by rw [C.vx_eq, C.vx_eq, C.U_per]
  ne m := by rw [C.vx_succ]; intro h; exact C.ed_ne m (add_left_cancel (h.trans (add_zero _).symm))
  simple s s' e := C.path_simple s s' (by rwa [C.path_eq])

theorem link_poly : C.link.Equiv C.poly.link :=
  ⟨fun _ => Homeomorph.refl E3, continuous_snd, continuous_snd, rfl, Equiv.refl _, fun _ =>
    ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun s => congrFun C.path_eq s⟩⟩

/-! ### Cyclic shift -/

/-- the same polygon, started at the vertex `i` -/
def shift (i : ℤ) : Closed n :=
  ofVerts n C.two_lt (fun m => C.U (i + m) + -C.U i) (fun m => C.st (i + m))
    (by simp) (fun m => by beta_reduce; rw [← add_assoc i, C.U_succ]; abel) (fun m => by beta_reduce; rw [← add_assoc i, C.U_per])
    (fun a b h => by
      have := C.U_dvd (add_right_cancel h)
      rwa [show i + b - (i + a) = b - a by ring] at this)

theorem shift_st (i m : ℤ) : (C.shift i).st m = C.st (i + m) := by
  change C.st (i + ((m : ZMod n)).val) = _
  rw [ZMod.val_intCast, ← add_comm ((m % (n:ℤ)) : ℤ)]
  unfold st
  rw [Int.cast_add, ZMod.intCast_mod, ← Int.cast_add, add_comm m]

theorem shift_U (i m : ℤ) : (C.shift i).U m = C.U (i + m) + -C.U i := ofVerts_U _ _ _ _ _ _ _ m

theorem link_shift (i : ℤ) : C.link.Equiv (C.shift i).link := by
  refine C.link_poly.trans (Link.Equiv.trans ?_ (C.shift i).link_poly.symm)
  have per : ∀ m, C.vx (m + n + i) = C.vx (m + i) := fun m => by
    rw [add_right_comm, C.vx_eq, C.vx_eq, C.U_per]
  let R : Poly n :=
    { V := fun m => C.vx (m + i)
      pos := NeZero.pos n
      per := per
      ne := fun m => by
        have := C.poly.ne (m + i)
        rwa [show m + i + 1 = m + 1 + i by ring] at this
      simple := fun s s' e => by
        rw [Lattice.path_shift, Lattice.path_shift] at e
        obtain ⟨k, hk⟩ := C.poly.simple _ _ e
        exact ⟨k, by linarith⟩ }
  refine (C.poly.equiv_param R (fun x => x - i) (by fun_prop) (fun a b h => by simpa using h)
    (fun s => by ring) fun s => ?_).trans (R.equiv_translate (C.shift i).poly (-C.vx i) fun m => ?_)
  · change Lattice.path C.vx s = Lattice.path (fun m => C.vx (m + i)) (s - i)
    rw [Lattice.path_shift, sub_add_cancel]
  · change (C.shift i).vx m = C.vx (m + i) + -C.vx i
    have neg : ∀ p : Int × Int × Int, toE (-p) = -toE p := fun p => by
      ext j; fin_cases j <;> simp [toE]
    rw [(C.shift i).vx_eq, shift_U, toE_add, neg, C.vx_eq, C.vx_eq, add_comm i]

/-! ### Moving an arc -/

/-- **Moving an arc.** The first `k` edges are replaced by a moving polyline `W t` with the same two ends. -/
theorem arc (IE : IsotopyExtensionThm) (k : ℕ) (k0 : 0 < k) (kn : k < n) (W : ℝ → ℤ → E3)
    (cont : ∀ j, Continuous fun t => W t j) (start : ∀ j : ℤ, 0 ≤ j → j ≤ k → W 0 j = C.vx j)
    (w0 : ∀ t, W t 0 = C.vx 0) (wk : ∀ t, W t k = C.vx k)
    (ne : ∀ t ∈ I01, ∀ j : ℤ, 0 ≤ j → j < k → W t (j+1) - W t j ≠ 0)
    (fwd : ∀ t ∈ I01, ∀ j : ℤ, 0 ≤ j → j+1 < k → Poly.Fwd (W t (j+1) - W t j) (W t (j+2) - W t (j+1)))
    (fwd0 : ∀ t ∈ I01, Poly.Fwd (C.vx 0 - C.vx (-1)) (W t 1 - W t 0))
    (fwd1 : ∀ t ∈ I01, Poly.Fwd (W t k - W t (k-1)) (C.vx (k+1) - C.vx k))
    (inj : ∀ t ∈ I01, ∀ x y : ℝ, 0 ≤ x → x ≤ k → 0 ≤ y → y ≤ k → Lattice.path (W t) x = Lattice.path (W t) y → x = y)
    (meet : ∀ t ∈ I01, ∀ x y : ℝ, 0 ≤ x → x ≤ k → (k:ℝ) ≤ y → y ≤ n → Lattice.path (W t) x = Lattice.path C.vx y →
      (x = 0 ∧ y = n) ∨ (x = k ∧ y = k)) :
    ∃ Q : Poly n, (∀ m : ℤ, Q.V m = if m % n ≤ k then W 1 (m % n) else C.vx m) ∧ C.poly.link.Equiv Q.link := by
  have n0 : (n:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have npos : (0:ℤ) < n := by have := NeZero.pos n; omega
  have vx_mod : ∀ m, C.vx (m % n) = C.vx m := fun m => by rw [C.vx_eq, C.vx_eq, C.U_emod]
  set f : ℝ → ℤ → E3 := fun t r => if r ≤ k then W t r else C.vx r with hf
  set V : ℝ → ℤ → E3 := fun t m => f t (m % n) with hV
  have vn : C.vx n = C.vx 0 := by rw [← vx_mod, Int.emod_self]
  -- the values on one period, including its end
  have val : ∀ t (r : ℤ), 0 ≤ r → r ≤ n → V t r = f t r := fun t r a b => by
    rcases lt_or_eq_of_le b with h | h
    · simp only [hV, Int.emod_eq_of_lt a h]
    · subst h
      simp only [hV, Int.emod_self, hf]
      rw [if_pos (by omega), if_neg (by omega), w0, vn]
  have shiftV : ∀ t (m j : ℤ), V t (m + j) = V t (m % n + j) := fun t m j => by
    simp only [hV, Int.emod_add_emod]
  have per : ∀ t m, V t (m + n) = V t m := fun t m => by simp only [hV, Int.add_emod_right]
  have low : ∀ t (r : ℤ), r ≤ k → f t r = W t r := fun t r h => if_pos h
  have high : ∀ t (r : ℤ), (k:ℤ) ≤ r → f t r = C.vx r := fun t r h => by
    rcases lt_or_eq_of_le h with h' | h'
    · exact if_neg (by omega)
    · rw [← h', low t k le_rfl, wk]
  -- the two parts of the moving polyline
  have part1 : ∀ t (x : ℝ), 0 ≤ x → x ≤ k → Lattice.path (V t) x = Lattice.path (W t) x := fun t x a b => by
    obtain ⟨m, m0, m1, hm⟩ : ∃ m : ℤ, 0 ≤ m ∧ m < k ∧ x ∈ Icc (m:ℝ) (m+1) := by
      rcases lt_or_eq_of_le b with h | h
      · refine ⟨⌊x⌋, Int.floor_nonneg.2 a, Int.floor_lt.2 (by exact_mod_cast h), mem_cell x⟩
      · refine ⟨(k:ℤ)-1, by omega, by omega, ?_⟩
        rw [h]; push_cast; exact ⟨by linarith, by linarith⟩
    rw [Lattice.path_cell _ m hm, Lattice.path_cell _ m hm, val t m m0 (by omega), val t (m+1) (by omega) (by omega),
      low t m (by omega), low t (m+1) (by omega)]
  have part2 : ∀ t (x : ℝ), (k:ℝ) ≤ x → x ≤ n → Lattice.path (V t) x = Lattice.path C.vx x := fun t x a b => by
    obtain ⟨m, m0, m1, hm⟩ : ∃ m : ℤ, (k:ℤ) ≤ m ∧ m < n ∧ x ∈ Icc (m:ℝ) (m+1) := by
      rcases lt_or_eq_of_le b with h | h
      · refine ⟨⌊x⌋, Int.le_floor.2 (by exact_mod_cast a), Int.floor_lt.2 (by exact_mod_cast h), mem_cell x⟩
      · refine ⟨(n:ℤ)-1, by omega, by omega, ?_⟩
        rw [h]; push_cast; exact ⟨by linarith, by linarith⟩
    rw [Lattice.path_cell _ m hm, Lattice.path_cell _ m hm, val t m (by omega) (by omega), val t (m+1) (by omega) (by omega),
      high t m m0, high t (m+1) (by omega)]
  have orig_fwd : ∀ m : ℤ, Poly.Fwd (C.vx (m+1) - C.vx m) (C.vx (m+2) - C.vx (m+1)) := fun m => by
    have e : ∀ m, C.vx (m+1) - C.vx m = toE (C.st m).vec := fun m => by
      rw [C.vx_eq, C.vx_eq, C.U_succ, toE_add, add_sub_cancel_left]
    rw [show m + 2 = m + 1 + 1 by ring, e, e]
    refine fwd_of (toE_step_ne _) (toE_step_ne _) ?_
    rw [real_inner_comm]; exact inner_back (C.no_back m)
  have ne' : ∀ t ∈ I01, ∀ m, V t (m+1) ≠ V t m := fun t ht m => by
    have a := Int.emod_nonneg m n0
    have b := Int.emod_lt_of_pos m npos
    have h0 : V t m = V t (m % n) := by
      have := shiftV t m 0; rwa [add_zero, add_zero] at this
    rw [shiftV, h0]
    set r := m % n
    rw [val t r a b.le, val t (r+1) (by omega) (by omega)]
    by_cases h : r < k
    · rw [low t r h.le, low t (r+1) (by omega)]
      exact sub_ne_zero.1 (ne t ht r a h)
    · rw [high t r (by omega), high t (r+1) (by omega)]; exact C.poly.ne r
  have fwd' : ∀ t ∈ I01, ∀ m, Poly.Fwd (V t (m+1) - V t m) (V t (m+2) - V t (m+1)) := fun t ht m => by
    have a := Int.emod_nonneg m n0
    have b := Int.emod_lt_of_pos m npos
    have h0 : V t m = V t (m % n) := by
      have := shiftV t m 0; rwa [add_zero, add_zero] at this
    rw [shiftV t m 1, shiftV t m 2, h0]
    set r := m % n
    rw [val t r a b.le, val t (r+1) (by omega) (by omega)]
    by_cases h2 : r + 2 ≤ n
    · rw [val t (r+2) (by omega) h2]
      by_cases c1 : r + 1 < k
      · rw [low t r (by omega), low t (r+1) (by omega), low t (r+2) (by omega)]
        exact fwd t ht r a c1
      by_cases c2 : r + 1 = k
      · have e1 : r = k - 1 := by omega
        rw [low t r (by omega), c2, high t (r+2) (by omega), show r + 2 = (k:ℤ) + 1 by omega, low t k le_rfl, e1]
        have f1 := fwd1 t ht
        rwa [wk] at f1 ⊢
      · rw [high t r (by omega), high t (r+1) (by omega), high t (r+2) (by omega)]; exact orig_fwd r
    · have rn : r = n - 1 := by omega
      have e2 : V t (r+2) = W t 1 := by
        rw [show r + 2 = 1 + n by omega, per, val t 1 (by omega) (by omega), low t 1 (by omega)]
      have e1 : r + 1 = n := by omega
      have c : C.vx n - C.vx r = C.vx 0 - C.vx (-1) := by
        have m1 : C.vx (-1) = C.vx r := by
          rw [← vx_mod (-1), rn]
          congr 1
        rw [vn, m1]
      rw [e2, e1, high t r (by omega), high t n (by omega), c, vn, ← w0 t]
      have f0 := fwd0 t ht
      rwa [← w0 t] at f0
  have simple' : ∀ t ∈ I01, ∀ s s', Lattice.path (V t) s = Lattice.path (V t) s' → ∃ j : ℤ, s' = s + j * (n:ℝ) := by
    intro t ht s s' e
    have nr : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    have P := Lattice.path_periodic (V t) n (per t)
    have red : ∀ s : ℝ, ∃ j : ℤ, ∃ x : ℝ, 0 ≤ x ∧ x < n ∧ s = x + j * n ∧ Lattice.path (V t) s = Lattice.path (V t) x := by
      intro s
      refine ⟨⌊s / n⌋, s - ⌊s / n⌋ * n, ?_, ?_, by ring, (P.sub_int_mul_eq _).symm⟩
      · have := Int.floor_le (s / n); rw [le_div_iff₀ nr] at this; linarith
      · have := Int.lt_floor_add_one (s / n); rw [div_lt_iff₀ nr] at this; linarith
    obtain ⟨j, x, x0, xn, sx, px⟩ := red s
    obtain ⟨j', y, y0, yn, sy, py⟩ := red s'
    rw [px, py] at e
    suffices ∃ i : ℤ, y = x + i * n by
      obtain ⟨i, hi⟩ := this
      exact ⟨i + j' - j, by rw [sx, sy, hi]; push_cast; ring⟩
    have mixed : ∀ x y : ℝ, 0 ≤ x → x ≤ k → (k:ℝ) < y → y < n → Lattice.path (V t) x = Lattice.path (V t) y → False := by
      intro x y a b c d e
      rw [part1 t x a b, part2 t y c.le d.le] at e
      rcases meet t ht x y a b c.le d.le e with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
    by_cases hx : x ≤ k <;> by_cases hy : y ≤ k
    · rw [part1 t x x0 hx, part1 t y y0 hy] at e
      exact ⟨0, by rw [inj t ht x y x0 hx y0 hy e]; simp⟩
    · exact (mixed x y x0 hx (not_le.1 hy) yn e).elim
    · exact (mixed y x y0 hy (not_le.1 hx) xn e.symm).elim
    · rw [part2 t x (not_le.1 hx).le xn.le, part2 t y (not_le.1 hy).le yn.le] at e
      exact C.poly.simple x y e
  have V0 : V 0 = C.poly.V := by
    funext m
    have a := Int.emod_nonneg m n0
    change f 0 (m % n) = C.vx m
    rw [← vx_mod m]
    by_cases h : m % n ≤ k
    · rw [low _ _ h, start _ a h]
    · rw [high _ _ (by omega)]
  have cont' : ∀ m, Continuous fun t => V t m := fun m => by
    simp only [hV, hf]
    split
    · exact cont _
    · exact continuous_const
  let Q : Poly n :=
    { V := V 1
      pos := NeZero.pos n
      per := per 1
      ne := ne' 1 ⟨zero_le_one, le_rfl⟩
      simple := simple' 1 ⟨zero_le_one, le_rfl⟩ }
  refine ⟨Q, fun m => ?_, Poly.iso IE C.poly Q V cont' V0 rfl per ne' fwd' simple'⟩
  change f 1 (m % n) = _
  simp only [hf, vx_mod]

/-! ### Contracting a straight arc -/

/-- A polyline whose first `k` pieces are equal parts of one lattice edge `d` is the lattice polygon that has this
edge instead of the first `k` edges. -/
theorem contract (k M : ℕ) [NeZero M] (k0 : 0 < k) (h : M + k = n + 1) (M2 : 2 < M) (d : Step)
    (hd : C.U k = d.vec) (Q : Poly n)
    (hQ : ∀ m : ℤ, Q.V m = if m % n ≤ k then (((m % n : ℤ) : ℝ) / k) • toE d.vec else C.vx m) :
    ∃ C' : Closed M, (∀ j : ℕ, j < M → C'.st j = if j = 0 then d else C.st (j + k - 1)) ∧
      Q.link.Equiv C'.link := by
  have npos : (0:ℤ) < n := by have := NeZero.pos n; omega
  have Mpos : (0:ℤ) < M := by omega
  have hn : (M:ℤ) + k = n + 1 := by exact_mod_cast h
  have kn : k + 1 < n := by omega
  set g : ℤ → ℤ := fun r => if r = 0 then 0 else r + k - 1 with hg
  set σ : ℤ → ℤ := fun m => (m / M) * n + g (m % M) with hσ
  set V' : ℤ → Int × Int × Int := fun m => C.U (σ m) with hV'
  set s' : ℤ → Step := fun m => if m % M = 0 then d else C.st (m % M + k - 1) with hs'
  have Uq : ∀ q r : ℤ, C.U (q * n + r) = C.U r := fun q r => by
    have p : Function.Periodic C.U (n:ℤ) := C.U_per
    have := p.int_mul q r
    rwa [add_comm] at this
  have V'eq : ∀ q r : ℤ, 0 ≤ r → r < M → V' (q * M + r) = C.U (g r) := fun q r a b => by
    have e1 : (q * M + r) / M = q := by
      rw [add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt a b, zero_add]
    have e2 : (q * M + r) % M = r := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt a b]
    simp only [hV', hσ, e1, e2, Uq]
  have split : ∀ m : ℤ, ∃ q r : ℤ, 0 ≤ r ∧ r < M ∧ m = q * M + r := fun m =>
    ⟨m / M, m % M, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ Mpos, (Int.ediv_mul_add_emod m M).symm⟩
  have g0 : g 0 = 0 := by simp [hg]
  have gpos : ∀ r, r ≠ 0 → g r = r + k - 1 := fun r h => by simp [hg, h]
  have succ : ∀ m, V' (m+1) = V' m + (s' m).vec := fun m => by
    obtain ⟨q, r, a, b, rfl⟩ := split m
    have e2 : (q * M + r) % M = r := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt a b]
    have next : V' (q * M + r + 1) = C.U (g r + if r = 0 then (k:ℤ) else 1) := by
      by_cases c : r + 1 < M
      · rw [add_assoc, V'eq q (r+1) (by omega) c, gpos (r+1) (by omega)]
        split
        · subst r; rw [g0]; congr 1; ring
        · rw [gpos r ‹_›]; congr 1; ring
      · have rM : r = M - 1 := by omega
        have r0 : r ≠ 0 := by omega
        rw [show q * (M:ℤ) + r + 1 = (q+1) * M + 0 by rw [rM]; ring, V'eq (q+1) 0 le_rfl Mpos, g0, if_neg r0,
          gpos r r0, show r + (k:ℤ) - 1 + 1 = 1 * n + 0 by omega, Uq]
    rw [next, V'eq q r a b]
    simp only [hs', e2]
    split
    · subst r; rw [g0, zero_add, hd, C.U_zero, zero_add]
    · rw [C.U_succ, gpos r ‹_›]
  have per : ∀ m, V' (m + M) = V' m := fun m => by
    obtain ⟨q, r, a, b, rfl⟩ := split m
    rw [show q * (M:ℤ) + r + M = (q+1) * M + r by ring, V'eq _ _ a b, V'eq _ _ a b]
  have inj : ∀ a b, V' a = V' b → (M:ℤ) ∣ b - a := fun a b e => by
    obtain ⟨q, r, a0, a1, rfl⟩ := split a
    obtain ⟨q', r', b0, b1, rfl⟩ := split b
    rw [V'eq _ _ a0 a1, V'eq _ _ b0 b1] at e
    have range : ∀ r : ℤ, 0 ≤ r → r < M → 0 ≤ g r ∧ g r < n := fun r a b => by
      simp only [hg]; split <;> omega
    have eg : g r = g r' := by
      have x := range r a0 a1
      have y := range r' b0 b1
      have := Int.eq_zero_of_abs_lt_dvd (C.U_dvd e) (by rw [abs_lt]; omega)
      omega
    have : r = r' := by
      simp only [hg] at eg
      split at eg <;> split at eg <;> omega
    exact ⟨q' - q, by rw [this]; ring⟩
  have h0 : V' 0 = 0 := by
    have := V'eq 0 0 le_rfl Mpos
    rw [zero_mul, zero_add, g0, C.U_zero] at this
    exact this
  set C' := ofVerts M M2 V' s' h0 succ per inj with hC'
  refine ⟨C', fun j hj => ?_, ?_⟩
  · have jm : ((j:ℤ)) % M = j := Int.emod_eq_of_lt (by omega) (by omega)
    have : C'.st j = s' j := by
      change s' (((j:ℤ) : ZMod M)).val = s' j
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt hj]
    rw [this]
    simp only [hs', jm, Nat.cast_eq_zero]
  refine Link.Equiv.trans ?_ C'.link_poly.symm
  have C'v : ∀ m, C'.poly.V m = toE (V' m) := fun m => by
    change C'.vx m = _
    rw [C'.vx_eq, hC', ofVerts_U]
  -- the parameter
  set τ : ℤ → ℝ := fun m => ((m / n : ℤ) : ℝ) * M
    + if m % n ≤ k then ((m % n : ℤ) : ℝ) / k else ((m % n : ℤ) : ℝ) - k + 1 with hτ
  have kr : (0:ℝ) < k := by exact_mod_cast k0
  have split' : ∀ m : ℤ, ∃ q r : ℤ, 0 ≤ r ∧ r < n ∧ m = q * n + r := fun m =>
    ⟨m / n, m % n, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ npos, (Int.ediv_mul_add_emod m n).symm⟩
  set φ : ℤ → ℝ := fun r => if r ≤ k then (r:ℝ) / k else (r:ℝ) - k + 1 with hφ
  have τeq : ∀ q r : ℤ, 0 ≤ r → r ≤ n → τ (q * n + r) = q * M + φ r := fun q r a b => by
    have base : ∀ q r : ℤ, 0 ≤ r → r < n → τ (q * n + r) = q * M + φ r := fun q r a b => by
      have e1 : (q * n + r) / n = q := by
        rw [add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt a b, zero_add]
      have e2 : (q * n + r) % n = r := by
        rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt a b]
      simp only [hτ, hφ, e1, e2]
    rcases lt_or_eq_of_le b with c | c
    · exact base q r a c
    · subst r
      rw [show q * (n:ℤ) + n = (q+1) * n + 0 by ring, base (q+1) 0 le_rfl npos]
      have p0 : φ 0 = 0 := by simp [hφ]
      have pn : φ n = M := by
        have : (M:ℝ) + k = n + 1 := by exact_mod_cast h
        simp only [hφ, if_neg (show ¬(n:ℤ) ≤ k by omega), Int.cast_natCast]; linarith
      rw [p0, pn]; push_cast; ring
  have step : ∀ r : ℤ, 0 ≤ r → φ r < φ (r+1) := fun r a => by
    simp only [hφ]
    by_cases c : r + 1 ≤ k
    · rw [if_pos (show r ≤ k by omega), if_pos c, div_lt_div_iff_of_pos_right kr]; push_cast; linarith
    · by_cases c' : r ≤ k
      · have rk : r = k := by omega
        rw [if_pos c', if_neg c, rk]; push_cast; rw [div_self kr.ne']; linarith
      · rw [if_neg c', if_neg c]; push_cast; linarith
  have mono : StrictMono τ := strictMono_int_of_lt_succ fun m => by
    obtain ⟨q, r, a, b, rfl⟩ := split' m
    rw [add_assoc, τeq q r a b.le, τeq q (r+1) (by omega) (by omega)]
    linarith [step r a]
  have τper : ∀ m, τ (m + n) = τ m + M := fun m => by
    obtain ⟨q, r, a, b, rfl⟩ := split' m
    rw [show q * (n:ℤ) + r + n = (q+1) * n + r by ring, τeq _ _ a b.le, τeq _ _ a b.le]
    push_cast; ring
  have Qval : ∀ q r : ℤ, 0 ≤ r → r ≤ n → Q.V (q * n + r)
      = if r ≤ k then ((r:ℝ) / k) • toE d.vec else toE (C.U r) := fun q r a b => by
    have base : ∀ q r : ℤ, 0 ≤ r → r < n → Q.V (q * n + r)
        = if r ≤ k then ((r:ℝ) / k) • toE d.vec else toE (C.U r) := fun q r a b => by
      have e2 : (q * n + r) % n = r := by
        rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt a b]
      rw [hQ, e2, C.vx_eq, Uq]
    rcases lt_or_eq_of_le b with c | c
    · exact base q r a c
    · subst r
      rw [show q * (n:ℤ) + n = (q+1) * n + 0 by ring, base (q+1) 0 le_rfl npos,
        if_pos (by omega), if_neg (show ¬(n:ℤ) ≤ k by omega)]
      have := Uq 1 0
      rw [one_mul, add_zero] at this
      have z : toE (0 : Int × Int × Int) = 0 := by ext j; fin_cases j <;> simp [toE]
      rw [this, C.U_zero, z]; simp
  refine Q.equiv_reparam C'.poly τ mono τper fun m => ?_
  obtain ⟨q, r, a, b, rfl⟩ := split' m
  rw [add_assoc, τeq q r a b.le, τeq q (r+1) (by omega) (by omega), Qval q r a b.le,
    Qval q (r+1) (by omega) (by omega)]
  by_cases c : r < k
  · -- inside the contracted edge
    have p0 : C'.poly.V (q * M) = 0 := by
      have := V'eq q 0 le_rfl Mpos
      rw [add_zero, g0, C.U_zero] at this
      rw [C'v, this]; ext j; fin_cases j <;> simp [toE]
    have p1 : C'.poly.V (q * M + 1) = toE d.vec := by
      rw [C'v, V'eq q 1 (by omega) (by omega), gpos 1 one_ne_zero, show (1:ℤ) + k - 1 = k by ring, hd]
    have f0 : φ r = (r:ℝ) / k := if_pos c.le
    have f1 : φ (r+1) = ((r+1 : ℤ) : ℝ) / k := if_pos (by omega)
    have le1 : ((r+1 : ℤ) : ℝ) / k ≤ 1 := by
      rw [div_le_one kr]; exact_mod_cast (show r + 1 ≤ (k:ℤ) by omega)
    have ge0 : (0:ℝ) ≤ (r:ℝ) / k := div_nonneg (by exact_mod_cast a) kr.le
    refine ⟨q * M, ?_, ?_, ?_, ?_⟩
    · push_cast; rw [f0]; linarith
    · push_cast at le1 ⊢; rw [f1]; push_cast; linarith
    · rw [if_pos c.le, p0, p1, f0]; push_cast; module
    · rw [if_pos (show r+1 ≤ (k:ℤ) by omega), p0, p1, f1]; push_cast; module
  · -- an edge that stays
    have r0 : r - k + 1 ≠ 0 := by omega
    have f0 : φ r = ((r - k + 1 : ℤ) : ℝ) := by
      simp only [hφ]
      split
      · have : r = k := by omega
        rw [this]; push_cast; rw [div_self kr.ne']; ring
      · push_cast; ring
    have f1 : φ (r+1) = ((r - k + 1 : ℤ) : ℝ) + 1 := by
      simp only [hφ, if_neg (show ¬r+1 ≤ (k:ℤ) by omega)]; push_cast; ring
    set j : ℤ := q * M + (r - k + 1) with hj
    have pj : C'.poly.V j = toE (C.U r) := by
      rw [C'v, hj, V'eq q (r-k+1) (by omega) (by omega), gpos _ r0, show r - (k:ℤ) + 1 + k - 1 = r by ring]
    have pj1 : C'.poly.V (j+1) = toE (C.U (r+1)) := by
      rw [C'v]
      congr 1
      by_cases e : r - k + 1 + 1 < M
      · rw [hj, add_assoc, V'eq q (r-k+1+1) (by omega) e, gpos _ (by omega),
          show r - (k:ℤ) + 1 + 1 + k - 1 = r + 1 by ring]
      · have rn : r = n - 1 := by omega
        rw [show j + 1 = (q+1) * M + 0 by rw [hj]; linear_combination rn + -1 * hn, V'eq (q+1) 0 le_rfl Mpos, g0,
          rn, show (n:ℤ) - 1 + 1 = 1 * n + 0 by ring, Uq]
    have left : (if r ≤ (k:ℤ) then ((r:ℝ) / k) • toE d.vec else toE (C.U r)) = toE (C.U r) := by
      split
      · have : r = k := by omega
        rw [this, hd]; push_cast; rw [div_self kr.ne', one_smul]
      · rfl
    refine ⟨j, ?_, ?_, ?_, ?_⟩
    · rw [f0, hj]; push_cast; linarith
    · rw [f1, hj]; push_cast; linarith
    · rw [left, pj, f0]
      have : (q:ℝ) * M + ((r - k + 1 : ℤ) : ℝ) - j = 0 := by rw [hj]; push_cast; ring
      rw [this, zero_smul, add_zero]
    · rw [if_neg (show ¬r+1 ≤ (k:ℤ) by omega), pj, pj1, f1]
      have : (q:ℝ) * M + (((r - k + 1 : ℤ) : ℝ) + 1) - j = 1 := by rw [hj]; push_cast; ring
      rw [this, one_smul]; abel

end Closed
end Lattice
