/- **The all-sharp curve has the knot type of the polygon.** The offsets and radii are scaled by `d ∈ [0,1]`: a
regular family from the polygon itself (`d = 0`, reparametrized) to the curve (`d = 1`). -/
import Lattice.SharpFront
import Ropelength.IsotopyThm

open Ropelength Real Set
open scoped RealInnerProductSpace

namespace Lattice
namespace Sharp

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### The pieces depend affinely on `d` -/

theorem V_affine (d : ℝ) (q : ℤ) (p : ℕ) : V P d q p = V P 0 q p + (d:ℂ) * (V P 1 q p - V P 0 q p) := by
  unfold V
  by_cases a : p = 0 <;> by_cases b : τ P q = 0 <;> by_cases c : τ P q = 1 ∨ τ P q = -1 <;>
    by_cases e1 : p = 1 <;> by_cases e2 : p = 2 <;> by_cases e3 : p = 3 <;>
    simp only [a, b, c, e1, e2, e3, if_true, if_false, one_ne_zero, show ¬((2:ℕ) = 0) by omega,
      show ¬((3:ℕ) = 0) by omega, show ¬((2:ℕ) = 1) by omega, show ¬((3:ℕ) = 1) by omega,
      show ¬((3:ℕ) = 2) by omega] <;> push_cast <;> ring

theorem Vj_affine (d : ℝ) (j : ℤ) : Vj P d j = Vj P 0 j + (d:ℂ) * (Vj P 1 j - Vj P 0 j) := V_affine P d _ _

theorem g_affine (d : ℝ) (j : ℤ) (x : ℝ) : g P d j x = g P 0 j x + (d:ℂ) * (g P 1 j x - g P 0 j x) := by
  unfold g
  split
  · rw [Vj_affine P d j, Vj_affine P d (j+1)]; ring
  · rw [Vj_affine P d j]; push_cast; ring

/-! ### The shadow and the height as functions of one parameter -/

noncomputable def cd (d : ℝ) : ℝ → ℂ := zig (g P d) fun j _ => g P d j 1
noncomputable def ht : ℝ → ℝ := (front P 0).height0

theorem cd_one : cd P 1 = (front P 0).c := rfl

theorem cd_join (d : ℝ) (j : ℤ) : g P d j 1 = g P d (j+1) 0 := by rw [g_one, g_zero]

theorem cd_cell (d : ℝ) (j : ℤ) {x : ℝ} (hx : x ∈ Icc (2*j:ℝ) (2*j+1)) : cd P d x = g P d j (x - 2*j) :=
  zig_even (E := g P d) (O := fun j _ => g P d j 1) (fun _ => rfl) (cd_join P d) j hx
theorem cd_joint (d : ℝ) (j : ℤ) {x : ℝ} (hx : x ∈ Icc (2*j+1:ℝ) (2*j+2)) : cd P d x = g P d j 1 :=
  zig_odd (E := g P d) (O := fun j _ => g P d j 1) (fun _ => rfl) (cd_join P d) j hx
theorem ht_cell (j : ℤ) {x : ℝ} (hx : x ∈ Icc (2*j:ℝ) (2*j+1)) : ht P x = (Mj P j : ℝ) / 2 :=
  zig_even (front P 0).z_h1 (front P 0).z_h2 j hx
theorem ht_joint (j : ℤ) {x : ℝ} (hx : x ∈ Icc (2*j+1:ℝ) (2*j+2)) :
    ht P x = (1 - (x - (2*j+1))) * ((Mj P j : ℝ) / 2) + (x - (2*j+1)) * ((Mj P (j+1) : ℝ) / 2) :=
  zig_odd (front P 0).z_h1 (front P 0).z_h2 j hx

theorem cd_affine (d x : ℝ) : cd P d x = cd P 0 x + (d:ℂ) * (cd P 1 x - cd P 0 x) := by
  unfold cd zig zcell
  split
  · exact g_affine P d _ _
  · exact g_affine P d _ _

theorem cd_cont (d : ℝ) : Continuous (cd P d) := by
  refine continuous_of_cells fun m => ?_
  have key : ContinuousOn (zcell (g P d) (fun j _ => g P d j 1) m) (Icc (m:ℝ) (m+1)) :=
    zcell_cont (fun k => (smooth_g P d k).continuous.continuousOn) (fun _ => continuousOn_const) m
  exact key.congr fun x hx => zig_eq (E := g P d) (O := fun j _ => g P d j 1) (fun _ => rfl) (cd_join P d) m hx

theorem ht_cont : Continuous (ht P) := by
  refine continuous_of_cells fun m => ?_
  have key : ContinuousOn (zcell (front P 0).z (front P 0).zO m) (Icc (m:ℝ) (m+1)) := by
    refine zcell_cont (fun k => ((front P 0).smooth_z k).continuous.continuousOn) (fun k => ?_) m
    unfold Front.zO; fun_prop
  exact key.congr fun x hx => zig_eq (front P 0).z_h1 (front P 0).z_h2 m hx

theorem cd_per (d : ℝ) (x : ℝ) : cd P d (x + (2 * NN P : ℕ)) = cd P d x := by
  have e : ((2 * NN P : ℕ) : ℝ) = 2 * ((NN P : ℤ) : ℝ) := by push_cast; ring
  unfold cd
  rw [e, Lattice.zig_shift]
  have E : (fun k => g P d (k + (NN P : ℤ))) = g P d := funext fun k => by
    have := g_per P d k 1
    rwa [one_mul, ← NN_cast] at this
  congr 1
  congr 1
  funext k _
  rw [show g P d (k + (NN P : ℤ)) = g P d k from congrFun E k]

/-! ### Coordinates in a frame -/

variable {e1 e2 v : E3}

theorem inner_pt (F : Frame e1 e2 v) (u u' : ℂ) (h h' : ℝ) :
    ⟪pt e1 e2 v u h, pt e1 e2 v u' h'⟫ = u.re * u'.re + u.im * u'.im + h * h' := by
  have n1 : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.n1, one_pow]
  have n2 : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.n2, one_pow]
  have nv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.nv, one_pow]
  have o21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact F.o12
  have ov1 : ⟪v, e1⟫ = 0 := by rw [real_inner_comm]; exact F.o1v
  have ov2 : ⟪v, e2⟫ = 0 := by rw [real_inner_comm]; exact F.o2v
  unfold pt
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, n1, n2, nv, F.o12, F.o1v,
    F.o2v, o21, ov1, ov2]
  ring

theorem pt_inj (F : Frame e1 e2 v) {u u' : ℂ} {h h' : ℝ} (e : pt e1 e2 v u h = pt e1 e2 v u' h') : u = u' ∧ h = h' := by
  have k : ∀ a b, ⟪pt e1 e2 v u h, pt e1 e2 v a b⟫ = ⟪pt e1 e2 v u' h', pt e1 e2 v a b⟫ := fun a b => by rw [e]
  have r := k 1 0
  have i := k Complex.I 0
  have z := k 0 1
  rw [inner_pt F, inner_pt F] at r i z
  simp at r i z
  exact ⟨Complex.ext r i, z⟩

/-- the curve at the offsets `d` -/
noncomputable def Gc (e1 e2 v : E3) (d x : ℝ) : E3 := pt e1 e2 v (cd P d x) (ht P x)

theorem Gc_one : Gc P e1 e2 v 1 = (front P 0).curve e1 e2 v := rfl

theorem Gc_per (d : ℝ) : Function.Periodic (Gc P e1 e2 v d) ((2 * NN P : ℕ) : ℝ) := fun x => by
  unfold Gc ht; rw [cd_per, (front P 0).z_per x]

theorem cont_pt {X : Type*} [TopologicalSpace X] (f : X → ℂ) (h : X → ℝ) (cf : Continuous f) (ch : Continuous h) :
    Continuous fun q => pt e1 e2 v (f q) (h q) :=
  by
  have a : Continuous fun q => (f q).re := Complex.continuous_re.comp cf
  have b : Continuous fun q => (f q).im := Complex.continuous_im.comp cf
  unfold pt
  exact ((a.smul continuous_const).add (b.smul continuous_const)).add (ch.smul continuous_const)

theorem Gc_cont : Continuous fun q : ℝ × ℝ => Gc P e1 e2 v q.1 q.2 := by
  have e : (fun q : ℝ × ℝ => Gc P e1 e2 v q.1 q.2)
      = fun q => pt e1 e2 v (cd P 0 q.2 + (q.1:ℂ) * (cd P 1 q.2 - cd P 0 q.2)) (ht P q.2) := by
    funext q; unfold Gc; rw [cd_affine]
  rw [e]
  have c0 : Continuous fun q : ℝ × ℝ => cd P 0 q.2 := (cd_cont P 0).comp continuous_snd
  have c1 : Continuous fun q : ℝ × ℝ => cd P 1 q.2 := (cd_cont P 1).comp continuous_snd
  have h : Continuous fun q : ℝ × ℝ => ht P q.2 := (ht_cont P).comp continuous_snd
  have c : Continuous fun q : ℝ × ℝ => cd P 0 q.2 + (q.1:ℂ) * (cd P 1 q.2 - cd P 0 q.2) :=
    c0.add ((Complex.continuous_ofReal.comp continuous_fst).mul (c1.sub c0))
  exact cont_pt _ _ c h

/-! ### Simple for `d > 0` -/

theorem NN_pos : 0 < NN P := (front P 0).N_pos

/-- a joint is a vertical segment, run through at constant speed -/
theorem joint_const (F : Frame e1 e2 v) (d : ℝ) (j : ℤ) (x y : ℝ) (hx : x ∈ Icc (2*j+1:ℝ) (2*j+2))
    (hy : y ∈ Icc (2*j+1:ℝ) (2*j+2)) (e : Gc P e1 e2 v d x = Gc P e1 e2 v d y) :
    ∀ w ∈ uIcc x y, Gc P e1 e2 v d w = Gc P e1 e2 v d x := by
  intro w hw
  have hw' : w ∈ Icc (2*j+1:ℝ) (2*j+2) := by
    refine ⟨le_trans (le_min hx.1 hy.1) hw.1, le_trans hw.2 (max_le hx.2 hy.2)⟩
  have h := (pt_inj F e).2
  rw [ht_joint P j hx, ht_joint P j hy] at h
  unfold Gc
  rw [cd_joint P d j hx, cd_joint P d j hw', ht_joint P j hx, ht_joint P j hw']
  have : (w - x) * ((Mj P (j+1) : ℝ) / 2 - (Mj P j : ℝ) / 2) = 0 := by
    rcases eq_or_ne ((Mj P (j+1) : ℝ) / 2 - (Mj P j : ℝ) / 2) 0 with z | z
    · rw [z, mul_zero]
    have xy : x = y := by
      have : (x - y) * ((Mj P (j+1) : ℝ) / 2 - (Mj P j : ℝ) / 2) = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right z)
    rw [← xy, uIcc_self, mem_singleton_iff] at hw
    rw [hw, sub_self, zero_mul]
  congr 1
  linear_combination this

theorem simple_pos (F : Frame e1 e2 v) (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (x y : ℝ)
    (e : Gc P e1 e2 v d x = Gc P e1 e2 v d y) :
    ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * (2 * NN P : ℕ)), Gc P e1 e2 v d w = Gc P e1 e2 v d x := by
  obtain ⟨ec, eh⟩ := pt_inj F e
  have cg : ∀ x, cd P d x = g P d (pj x) (uj x) := fun x => by
    unfold cd zig zcell pj uj
    split <;> rfl
  rw [cg, cg] at ec
  have finish : (front P 0).Same x y →
      ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * (2 * NN P : ℕ)), Gc P e1 e2 v d w = Gc P e1 e2 v d x := by
    rintro ⟨m, h | ⟨j, hx, hy⟩⟩
    · refine ⟨m, fun w hw => ?_⟩
      rw [← h, uIcc_self, mem_singleton_iff] at hw
      rw [hw]
    · refine ⟨m, joint_const P F d j x _ hx hy ?_⟩
      have p := (Gc_per P (e1 := e1) (e2 := e2) (v := v) d).int_mul m y
      rw [p]; exact e
  rcases meet P d d0 d1 _ _ _ _ (uj_mem x) (uj_mem y) ec with h | h | h | ⟨-, -, -, lev, xo, yo⟩
  · exact finish (same_of P 0 x y (Or.inl h))
  · exact finish (same_of P 0 x y (Or.inr (Or.inl h)))
  · exact finish (same_of P 0 x y (Or.inr (Or.inr h)))
  exfalso
  have z : ∀ x : ℝ, uj x < 1 → ht P x = (Mj P (pj x) : ℝ) / 2 := fun x l => by
    have p := (piece_param x).1 l
    have m := uj_mem x
    exact ht_cell P _ ⟨by linarith [m.1], by linarith [m.2]⟩
  rw [z x xo.2, z y yo.2] at eh
  have : Mj P (pj x) = Mj P (pj y) := by
    have : (Mj P (pj x) : ℝ) = Mj P (pj y) := by linarith
    exact_mod_cast this
  rw [this, sub_self, abs_zero] at lev
  omega

/-! ### The curve is a graph over a line near every rest -/

/-- the increments of one stretch of the curve: nonnegative combinations of two perpendicular horizontal directions
(`H0`, `H1` in quarter turns) and one vertical direction -/
def Cone (e1 e2 v : E3) (H0 H1 s : ℤ) (w : E3) : Prop := ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
  w = pt e1 e2 v ((a:ℂ) * dir ((H0:ℝ)/2) + (b:ℂ) * dir ((H1:ℝ)/2)) (s * c)

theorem cone_add {H0 H1 s : ℤ} {w w' : E3} (h : Cone e1 e2 v H0 H1 s w) (h' : Cone e1 e2 v H0 H1 s w') :
    Cone e1 e2 v H0 H1 s (w + w') := by
  obtain ⟨a, b, c, a0, b0, c0, e⟩ := h
  obtain ⟨a', b', c', a0', b0', c0', e'⟩ := h'
  refine ⟨a+a', b+b', c+c', add_nonneg a0 a0', add_nonneg b0 b0', add_nonneg c0 c0', ?_⟩
  rw [e, e', pt_add]; congr 1
  · push_cast; ring
  · ring

theorem cone_zero {H0 H1 s : ℤ} : Cone e1 e2 v H0 H1 s 0 :=
  ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by unfold pt; simp⟩

theorem cone_graph (F : Frame e1 e2 v) (H0 H1 s : ℤ) (odd : (H1 - H0) % 2 = 1) (s1 : s = 1 ∨ s = -1) :
    ∃ l : E3, ∀ w, Cone e1 e2 v H0 H1 s w → (1:ℝ) * ‖w‖ ≤ ⟪l, w⟫ := by
  set U0 := dir ((H0:ℝ)/2) with hU0
  set U1 := dir ((H1:ℝ)/2) with hU1
  have unit : ∀ h : ℤ, (dir ((h:ℝ)/2)).re * (dir ((h:ℝ)/2)).re + (dir ((h:ℝ)/2)).im * (dir ((h:ℝ)/2)).im = 1 := by
    intro h
    rw [dir_pnt, pnt_re_im.1, pnt_re_im.2]
    rcases eps_cases h with k | k <;> split <;> rw [k] <;> norm_num
  have n0 : U0.re * U0.re + U0.im * U0.im = 1 := unit H0
  have n1 : U1.re * U1.re + U1.im * U1.im = 1 := unit H1
  have perp : U0.re * U1.re + U0.im * U1.im = 0 := by
    rw [hU0, hU1, dir_pnt, dir_pnt, pnt_re_im.1, pnt_re_im.2, pnt_re_im.1, pnt_re_im.2]
    have : (H1 % 2 = 0) ↔ ¬(H0 % 2 = 0) := by omega
    by_cases c : H0 % 2 = 0
    · have c' : ¬H1 % 2 = 0 := fun k => this.1 k c
      simp [c, c']
    · simp [c, this.2 c]
  have ss : (s:ℝ) * s = 1 := by rcases s1 with k | k <;> rw [k] <;> norm_num
  refine ⟨pt e1 e2 v (U0 + U1) s, fun w ⟨a, b, c, a0, b0, c0, e⟩ => ?_⟩
  have ip : ⟪pt e1 e2 v (U0 + U1) s, w⟫ = a + b + c := by
    rw [e, inner_pt F, ← hU0, ← hU1]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination a * n0 + b * n1 + (a+b) * perp + c * ss
  have nw : ‖w‖^2 = a^2 + b^2 + c^2 := by
    rw [← real_inner_self_eq_norm_sq, e, inner_pt F, ← hU0, ← hU1]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination a^2 * n0 + b^2 * n1 + 2*a*b * perp + c^2 * ss
  rw [ip, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 ?_
  rw [nw]
  nlinarith [mul_nonneg a0 b0, mul_nonneg a0 c0, mul_nonneg b0 c0]

/-- a straight piece moves forwards, for every `d` -/
theorem straight_mono (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) (j : ℤ) (h : ¬Arc P j) :
    ∃ r : ℝ, 0 ≤ r ∧ (¬Conn P j → 0 < r) ∧ (0 < d → 0 < r)
      ∧ Vj P d (j+1) - Vj P d j = (r:ℂ) * dir ((Hj P j : ℝ) / 2) := by
  obtain ⟨r1, p1, e1⟩ := straight_step P j h
  -- the step for `d = 0`
  have s := (sj_zero P j).2 h
  have e00 := ends P 0 j s 0 (Or.inl rfl)
  have e01 := ends P 0 j s 1 (Or.inr rfl)
  rw [if_pos rfl, add_zero] at e00
  rw [if_neg one_ne_zero] at e01
  have zero : ∃ r : ℝ, 0 ≤ r ∧ (¬Conn P j → 0 < r) ∧ Vj P 0 (j+1) - Vj P 0 j = (r:ℂ) * dir ((Hj P j : ℝ) / 2) := by
    rcases straight_dir P j h with ⟨c, dv⟩ | ⟨c, dv⟩
    · rw [if_neg c] at e00 e01
      have pos : 0 < lim P 0 j 1 - lim P 0 j 0 := by
        rcases kinds P j h with k | ⟨-, p | ⟨p, t⟩ | ⟨p, t⟩ | ⟨p, t⟩⟩
        · exact absurd k c
        · obtain ⟨a, b⟩ := lim0 P 0 j p
          rw [a, b]; split_ifs <;> norm_num
        · rw [limS P 0 j p t, limS P 0 j p t]; linarith
        · have p0 : j % 6 ≠ 0 := by omega
          rw [limC P 0 j p0 t, limC P 0 j p0 t]
          ring_nf; norm_num
        · have p0 : j % 6 ≠ 0 := by omega
          have p2 : j % 6 ≠ 2 := by omega
          rw [limR P 0 j p0 t p2, limR P 0 j p0 t p2]
          ring_nf; norm_num
      refine ⟨_, pos.le, fun _ => pos, ?_⟩
      rw [e00, e01, dv]; push_cast; ring
    · rw [if_pos c] at e00 e01
      refine ⟨0, le_rfl, fun k => absurd c k, ?_⟩
      rw [e00, e01, limK P 0 j c, limK P 0 j c]; push_cast; ring
  obtain ⟨r0, p0, q0, z0⟩ := zero
  refine ⟨(1-d) * r0 + d * r1, add_nonneg (mul_nonneg (by linarith) p0) (mul_nonneg d0 p1.le), fun c => ?_, fun dp => ?_, ?_⟩
  · have := q0 c
    rcases eq_or_lt_of_le d1 with k | k
    · rw [k]; simpa using p1
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) this) (mul_nonneg d0 p1.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) p0) (mul_pos dp p1)
  · rw [Vj_affine P d j, Vj_affine P d (j+1)]
    have a : Vj P 1 (j+1) - Vj P 1 j = (r1:ℂ) * dir ((Hj P j : ℝ) / 2) := e1
    push_cast
    linear_combination (1 - (d:ℂ)) * z0 + (d:ℂ) * a

/-- the increments inside a cell of a piece -/
theorem piece_cone (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) (j H0 H1 s : ℤ)
    (h0 : dir ((Hj P j : ℝ)/2) = dir ((H0:ℝ)/2) ∨ dir ((Hj P j : ℝ)/2) = dir ((H1:ℝ)/2))
    (h1 : Arc P j → (dir ((Hj P j : ℝ)/2) = dir ((H0:ℝ)/2) ∧ dir (((Hj P j + sj P j : ℤ) : ℝ)/2) = dir ((H1:ℝ)/2)) ∨
      (dir ((Hj P j : ℝ)/2) = dir ((H1:ℝ)/2) ∧ dir (((Hj P j + sj P j : ℤ) : ℝ)/2) = dir ((H0:ℝ)/2)))
    (x y : ℝ) (x2 : (2*j:ℝ) ≤ x) (xy : x ≤ y) (y2 : y ≤ 2*j+1) :
    Cone e1 e2 v H0 H1 s (Gc P e1 e2 v d y - Gc P e1 e2 v d x) := by
  have xm : x ∈ Icc (2*j:ℝ) (2*j+1) := ⟨x2, le_trans xy y2⟩
  have ym : y ∈ Icc (2*j:ℝ) (2*j+1) := ⟨le_trans x2 xy, y2⟩
  have diff : Gc P e1 e2 v d y - Gc P e1 e2 v d x = pt e1 e2 v (g P d j (y - 2*j) - g P d j (x - 2*j)) (s * 0) := by
    unfold Gc
    rw [cd_cell P d j xm, cd_cell P d j ym, ht_cell P j xm, ht_cell P j ym, pt_sub, sub_self, mul_zero]
  have key : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ g P d j (y - 2*j) - g P d j (x - 2*j)
      = (a:ℂ) * dir ((H0:ℝ)/2) + (b:ℂ) * dir ((H1:ℝ)/2) := by
    by_cases h : Arc P j
    · have du : 0 ≤ d * unit P := mul_nonneg d0 (unit_pos P).le
      have pp := Real.pi_pos
      set θ := π * (x - 2*j) / 2 with hθ
      set φ := π * (y - 2*j) / 2 with hφ
      have t0 : 0 ≤ θ := by have := mul_nonneg pp.le (show 0 ≤ x - 2*j by linarith); rw [hθ]; linarith
      have tp : θ ≤ φ := by
        have := mul_le_mul_of_nonneg_left (show x - 2*j ≤ y - 2*j by linarith) pp.le
        rw [hθ, hφ]; linarith
      have p1 : φ ≤ π/2 := by
        have := mul_le_mul_of_nonneg_left (show y - 2*j ≤ 1 by linarith) pp.le
        rw [hφ]; linarith
      have sm : Real.sin θ ≤ Real.sin φ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) p1 tp
      have cm : Real.cos φ ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi t0 (by linarith) tp
      have e : g P d j (y - 2*j) - g P d j (x - 2*j)
          = ((d * unit P * (Real.sin φ - Real.sin θ) : ℝ) : ℂ) * dir ((Hj P j : ℝ)/2)
            + ((d * unit P * (Real.cos θ - Real.cos φ) : ℝ) : ℂ) * dir (((Hj P j + sj P j : ℤ) : ℝ)/2) := by
        rw [arc_eq P d j h, arc_eq P d j h, ← hθ, ← hφ]; push_cast; ring
      have a0 := mul_nonneg du (sub_nonneg.2 sm)
      have b0 := mul_nonneg du (sub_nonneg.2 cm)
      rcases h1 h with ⟨k0, k1⟩ | ⟨k0, k1⟩
      · exact ⟨_, _, a0, b0, by rw [e, k0, k1]⟩
      · exact ⟨_, _, b0, a0, by rw [e, k0, k1, add_comm]⟩
    · have sz := (sj_zero P j).2 h
      obtain ⟨r, r0, -, -, st⟩ := straight_mono P d d0 d1 j h
      have e : g P d j (y - 2*j) - g P d j (x - 2*j) = ((r * (y - x) : ℝ) : ℂ) * dir ((Hj P j : ℝ)/2) := by
        unfold g; rw [if_pos sz, if_pos sz, st]; push_cast; ring
      have a0 : 0 ≤ r * (y - x) := mul_nonneg r0 (sub_nonneg.2 xy)
      rcases h0 with k | k
      · exact ⟨_, 0, a0, le_rfl, by rw [e, k]; push_cast; ring⟩
      · exact ⟨0, _, le_rfl, a0, by rw [e, k]; push_cast; ring⟩
  obtain ⟨a, b, a0, b0, k⟩ := key
  exact ⟨a, b, 0, a0, b0, le_rfl, by rw [diff, k]⟩

/-- the increments inside a cell of a joint -/
theorem joint_cone (d : ℝ) (j H0 H1 s : ℤ) (h : ∃ k : ℤ, 0 ≤ k ∧ Mj P (j+1) - Mj P j = k * s)
    (x y : ℝ) (x2 : (2*j+1:ℝ) ≤ x) (xy : x ≤ y) (y2 : y ≤ 2*j+2) :
    Cone e1 e2 v H0 H1 s (Gc P e1 e2 v d y - Gc P e1 e2 v d x) := by
  obtain ⟨k, k0, hk⟩ := h
  have xm : x ∈ Icc (2*j+1:ℝ) (2*j+2) := ⟨x2, le_trans xy y2⟩
  have ym : y ∈ Icc (2*j+1:ℝ) (2*j+2) := ⟨le_trans x2 xy, y2⟩
  refine ⟨0, 0, (y - x) * ((k:ℝ)/2), le_rfl, le_rfl,
    mul_nonneg (sub_nonneg.2 xy) (by have : (0:ℝ) ≤ k := (by exact_mod_cast k0); linarith), ?_⟩
  unfold Gc
  rw [cd_joint P d j xm, cd_joint P d j ym, ht_joint P j xm, ht_joint P j ym, pt_sub, sub_self]
  congr 1
  · simp
  · have : (Mj P (j+1) : ℝ) = Mj P j + k * s := by
      have : Mj P (j+1) = Mj P j + k * s := by omega
      exact_mod_cast this
    rw [this]; ring

end Sharp
end Lattice
