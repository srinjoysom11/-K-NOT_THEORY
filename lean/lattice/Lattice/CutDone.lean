/- **`Shape` holds**, so `OpenCurve` follows from `Doubles` alone. -/
import Lattice.CutHtpy

open Ropelength Real Set
open scoped RealInnerProductSpace ContDiff

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cc pt_inj cont_pt)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n)
variable (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100) (δ : ℝ) (δ0 : 0 < δ) (δ4 : δ ≤ 1/100)
  (per : Function.Periodic o (N P))
variable {e1 e2 v : E3} (C : Closed n) (hv : ∀ i : ZMod n, toE (vertex C.w i)
  = pt e1 e2 v ⟨(P.xy i).1, (P.xy i).2⟩ (P.z i))

/-- the isotopy, from the polygon (`t = 0`) to the cut curve (`t = 1`) -/
noncomputable def Ht (t x : ℝ) : E3 :=
  (1-t) • C.path (tau0 P x) + t • (front P o δ small δ0 (δ4.trans (by norm_num)) per 0).curve e1 e2 v x

include hv in
theorem Ht_pt (t x : ℝ) : Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C t x
    = pt e1 e2 v (shH P o δ t x) (zzH P t x) := by
  unfold Ht Front.curve shH zzH
  rw [path_tau P C hv, front_c P o small δ δ0 δ4 per, front_h P o small δ δ0 δ4 per, pt_smul, pt_smul, pt_add]

theorem Ht_per (t : ℝ) : Function.Periodic (Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C t)
    ((2 * N P : ℕ) : ℝ) := fun x => by
  unfold Ht Front.curve
  set F := front P o δ small δ0 (δ4.trans (by norm_num)) per 0 with hF
  rw [tau0_per, C.path_periodic (tau0 P x), F.c_per x, F.z_per x]

include hv in
theorem Ht_simple_zero (x y : ℝ) (e : Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C 0 x
    = Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C 0 y) :
    ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * (2 * N P : ℕ)),
      Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C 0 w
        = Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C 0 x := by
  have z : ∀ x, Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C 0 x = C.path (tau0 P x) := fun x => by
    unfold Ht; rw [sub_zero, one_smul, zero_smul, add_zero]
  rw [z, z] at e
  obtain ⟨m, hm⟩ := C.path_simple _ _ e
  refine ⟨-m, fun w hw => ?_⟩
  set y' := y + ((-m : ℤ) : ℝ) * ((2 * N P : ℕ) : ℝ) with hy'
  have per' : Function.Periodic (fun x => tau0 P x - (x / ((2 * N P : ℕ) : ℝ)) * n) ((2 * N P : ℕ) : ℝ) := fun x => by
    have N0 : ((2 * N P : ℕ) : ℝ) ≠ 0 := by
      have := N_pos P
      exact Nat.cast_ne_zero.2 (by omega)
    simp only [tau0_per]
    rw [add_div, div_self N0]; ring
  have ty : tau0 P y' = tau0 P x := by
    have h := per'.int_mul (-m) y
    have N0 : ((2 * N P : ℕ) : ℝ) ≠ 0 := by
      have := N_pos P
      exact Nat.cast_ne_zero.2 (by omega)
    simp only at h
    rw [← hy'] at h
    have d : y' / ((2 * N P : ℕ) : ℝ) = y / ((2 * N P : ℕ) : ℝ) + ((-m : ℤ) : ℝ) := by
      rw [hy', add_div, mul_div_cancel_right₀ _ N0]
    rw [d] at h
    push_cast at h hm ⊢
    linear_combination h + hm
  have mono := tau0_mono P
  have tw : tau0 P w = tau0 P x := by
    rcases le_total x y' with k | k
    · rw [uIcc_of_le k] at hw
      exact le_antisymm (ty ▸ mono hw.2) (mono hw.1)
    · rw [uIcc_of_ge k] at hw
      exact le_antisymm (mono hw.2) (ty ▸ mono hw.1)
  rw [z, z, tw]

include hv in
theorem Ht_simple_pos (F : Frame e1 e2 v) (t : ℝ) (t0 : 0 < t) (t1 : t ≤ 1) (x y : ℝ)
    (e : Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C t x
      = Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C t y) :
    ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * (2 * N P : ℕ)),
      Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C t w
        = Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C t x := by
  set H := Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C t with hH
  have coords : ∀ a b : ℝ, H a = H b → shH P o δ t a = shH P o δ t b ∧ zzH P t a = zzH P t b := fun a b h => by
    rw [hH, Ht_pt P o small δ δ0 δ4 per C hv, Ht_pt P o small δ δ0 δ4 per C hv] at h
    exact pt_inj F h
  have shift : ∀ (m : ℤ) (y : ℝ), H (y + m * ((2 * N P : ℕ) : ℝ)) = H y := fun m y =>
    (Ht_per P o small δ δ0 δ4 per C t).int_mul m y
  -- it is enough to find `y'` in the period class of `y` with the curve constant from `x` to `y'`
  have finm : ∀ m : ℤ, x = y + m * ((2 * N P : ℕ) : ℝ) → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * (2 * N P : ℕ)), H w = H x := by
    intro m h
    refine ⟨m, fun w hw => ?_⟩
    rw [← h, uIcc_self, mem_singleton_iff] at hw
    rw [hw]
  -- the position of a parameter
  have pos : ∀ x : ℝ, ∃ j : ℤ, (∃ r, 0 < r ∧ r < 1 ∧ x = 2*j+r) ∨ (∃ y, 0 ≤ y ∧ y ≤ 1 ∧ x = 2*j+1+y) := by
    intro x
    obtain ⟨j, hj⟩ := parity ⌊x⌋
    have fl := Int.floor_le x
    have fu := Int.lt_floor_add_one x
    rcases hj with k | k
    · have k' : (⌊x⌋ : ℝ) = 2*(j:ℝ) := by rw [k]; push_cast; ring
      rcases eq_or_lt_of_le fl with c | c
      · refine ⟨j-1, Or.inr ⟨1, zero_le_one, le_rfl, ?_⟩⟩
        rw [← c, k']; push_cast; ring
      · exact ⟨j, Or.inl ⟨x - 2*j, by linarith, by linarith, by ring⟩⟩
    · have k' : (⌊x⌋ : ℝ) = 2*(j:ℝ)+1 := by rw [k]; push_cast; ring
      exact ⟨j, Or.inr ⟨x - (2*j+1), by linarith, by linarith, by ring⟩⟩
  -- moving a block to another one that differs by periods
  have move : ∀ (j s : ℤ) (a : ℝ), 2*((j + s * N P : ℤ) : ℝ) + a - (s:ℝ) * ((2 * N P : ℕ) : ℝ) = 2*(j:ℝ) + a := by
    intro j s a; push_cast; ring
  have move1 : ∀ (j s : ℤ) (a : ℝ), 2*((j + s * N P : ℤ) : ℝ) + 1 + a - (s:ℝ) * ((2 * N P : ℕ) : ℝ)
      = 2*(j:ℝ) + 1 + a := by
    intro j s a; push_cast; ring
  have back : ∀ (s : ℤ) (y : ℝ), H (y - s * ((2 * N P : ℕ) : ℝ)) = H y := fun s y => by
    have := shift (-s) y
    rwa [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this
  have fin : ∀ (s : ℤ), x = y - s * ((2 * N P : ℕ) : ℝ) → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * (2 * N P : ℕ)), H w = H x :=
    fun s h => finm (-s) (by rw [h]; push_cast; ring)
  -- two points of one block of a piece
  have pieces : ∀ (j : ℤ) (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → H (2*j+a) = H (2*j+b) → a = b := by
    intro j a b a0 a1 b0 b1 h
    have c := (coords _ _ h).1
    rcases lt_trichotomy a b with k | k | k
    · exact (piece_inj P o small δ δ0 δ4 per t t0 t1 j a0 k b1 c).elim
    · exact k
    · exact (piece_inj P o small δ δ0 δ4 per t t0 t1 j b0 k a1 c.symm).elim
  have joints : ∀ (j : ℤ), 0 < Vj P j → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      H (2*j+1+a) = H (2*j+1+b) → a = b := by
    intro j V a b a0 a1 b0 b1 h
    have c := (coords _ _ h).2
    rcases lt_trichotomy a b with k | k | k
    · exact (joint_inj P t t0 t1 j V a0 k b1 c).elim
    · exact k
    · exact (joint_inj P t t0 t1 j V b0 k a1 c.symm).elim
  -- cells
  have same : ∀ (a b : ℝ) (q r : ℤ), InCell P o δ t a q → InCell P o δ t b r → H a = H b → cell P q = cell P r := by
    intro a b q r ha hb h
    obtain ⟨c1, c2⟩ := coords _ _ h
    have s : site P q = site P r := by
      have := ha.1; rw [c1] at this
      exact inside_site P this hb.1
    by_contra ne
    have z1 := ha.2
    rw [c2] at z1
    rcases P.disjoint_columns _ _ ne s with k | k
    · have k' : (P.hi (cell P q) : ℝ) < P.lo (cell P r) := by exact_mod_cast k
      linarith [z1.2, hb.2.1]
    · have k' : (P.hi (cell P r) : ℝ) < P.lo (cell P q) := by exact_mod_cast k
      linarith [z1.1, hb.2.2]
  have nofi : ∀ (a b : ℝ) (j q : ℤ), OnFace P o δ t a j → InCell P o δ t b q → H a = H b → False := by
    rintro a b j q ⟨⟨c, hc, e1⟩, -⟩ hb h
    have c1 := (coords _ _ h).1
    have := hb.1
    rw [← c1, e1] at this
    exact face_not_inside P q _ hc this
  -- every parameter is in a cell, or on a face
  have kind : ∀ x : ℝ,
      (∃ (j : ℤ) (r : ℝ), 0 < r ∧ r < 1 ∧ x = 2*j+r ∧ InCell P o δ t x (p P j)) ∨
      (∃ (j : ℤ) (y : ℝ), 0 ≤ y ∧ y ≤ 1 ∧ x = 2*j+1+y ∧
        ∃ m ∈ Finset.Ioo (p P j) (p P (j+1)), InCell P o δ t x m) ∨
      (∃ (j : ℤ) (y : ℝ), 0 ≤ y ∧ y ≤ 1 ∧ x = 2*j+1+y ∧ OnFace P o δ t x j) := by
    intro x
    obtain ⟨j, ⟨r, r0, r1, k⟩ | ⟨y, y0, y1, k⟩⟩ := pos x
    · exact Or.inl ⟨j, r, r0, r1, k, k ▸ piece_in P o small δ δ0 δ4 per t t0 t1 j r0 r1⟩
    · rcases joint_where P o small δ δ0 δ4 per t t0 t1 j y0 y1 with h | ⟨m, mm, h⟩
      · exact Or.inr (Or.inr ⟨j, y, y0, y1, k, k ▸ h⟩)
      · exact Or.inr (Or.inl ⟨j, y, y0, y1, k, m, mm, k ▸ h⟩)
  have mixed : ∀ (a b : ℝ) (j k m : ℤ), InCell P o δ t a (p P j) → m ∈ Finset.Ioo (p P k) (p P (k+1)) →
      InCell P o δ t b m → H a = H b → False := by
    intro a b j k m ha mm hb h
    have c := same a b _ _ ha hb h
    have mm' := Finset.mem_Ioo.1 mm
    have rv : IsR P m := between P mm'.1 mm'.2
    apply p_piece P j
    unfold IsR cin cout at rv ⊢; rwa [c]
  rcases kind x with ⟨j, a, a0, a1, ex, hx⟩ | ⟨j, a, a0, a1, ex, m, mm, hx⟩ | ⟨j, a, a0, a1, ex, hx⟩ <;>
    rcases kind y with ⟨k, b, b0, b1, ey, hy⟩ | ⟨k, b, b0, b1, ey, m', mm', hy⟩ | ⟨k, b, b0, b1, ey, hy⟩
  · -- two pieces
    obtain ⟨s, hs⟩ := p_cell P (same x y _ _ hx hy e)
    have ek : k = j + s * N P := by rw [mul_comm]; omega
    have ey' : y - s * ((2 * N P : ℕ) : ℝ) = 2*j+b := by rw [ey, ek, move]
    have h : H (2*j+a) = H (2*j+b) := by rw [← ey', back, ← ex]; exact e
    have ab := pieces j a b a0.le a1.le b0.le b1.le h
    exact fin s (by rw [ey', ex, ab])
  · exact (mixed x y j k m' hx mm' hy e).elim
  · exact (nofi y x k _ hy hx e.symm).elim
  · exact (mixed y x k j m hy mm hx e.symm).elim
  · -- two reversals
    have c := same x y _ _ hx hy e
    obtain ⟨s, hs⟩ := (cell_eq P).1 c
    have P1 := p_shift_mul P s j
    have P2 := p_shift_mul P s (j+1)
    have m1 := Finset.mem_Ioo.1 mm
    have m2 := Finset.mem_Ioo.1 mm'
    have ek : k = j + s * N P := by
      have e2 : j + 1 + s * (N P:ℤ) = j + s * N P + 1 := by ring
      rw [e2] at P2
      have em : m' = m + s * K P := by rw [mul_comm]; omega
      have x1 : p P (j + s * N P) < p P (k+1) := by omega
      have x2 : p P k < p P (j + s * N P + 1) := by omega
      have y1 := (p_mono P).lt_iff_lt.1 x1
      have y2 := (p_mono P).lt_iff_lt.1 x2
      omega
    have ey' : y - s * ((2 * N P : ℕ) : ℝ) = 2*j+1+b := by rw [ey, ek, move1]
    have h : H (2*j+1+a) = H (2*j+1+b) := by rw [← ey', back, ← ex]; exact e
    have V := Vj_pos P j (by omega)
    have ab := joints j V a b a0 a1 b0 b1 h
    exact fin s (by rw [ey', ex, ab])
  · exact (nofi y x k _ hy hx e.symm).elim
  · exact (nofi x y j _ hx hy e).elim
  · exact (nofi x y j _ hx hy e).elim
  · -- two faces
    obtain ⟨⟨c, hc, e1'⟩, z1⟩ := hx
    obtain ⟨⟨c', hc', e2'⟩, z2⟩ := hy
    obtain ⟨es, ez⟩ := coords _ _ e
    rw [e1', e2'] at es
    have m := face_mid P hc hc' es
    rw [← ez] at z2
    by_cases d : (N P : ℤ) ∣ k - j
    swap
    · exact (hulls_apart P m d z1 z2).elim
    obtain ⟨s, hs⟩ := d
    have ek : k = j + s * N P := by rw [mul_comm]; omega
    have ey' : y - s * ((2 * N P : ℕ) : ℝ) = 2*j+1+b := by rw [ey, ek, move1]
    have h : H (2*j+1+a) = H (2*j+1+b) := by rw [← ey', back, ← ex]; exact e
    by_cases V : 0 < Vj P j
    · have ab := joints j V a b a0 a1 b0 b1 h
      exact fin s (by rw [ey', ex, ab])
    -- a joint that does not climb is a point of the curve
    have g := gap_one P j V
    have V0 : Vj P j = 0 := le_antisymm (not_lt.1 V) (Vj_nonneg P j)
    have flat : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → H (2*j+1+u) = H (2*j+1+a) := by
      intro u u0 u1
      have mem : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 2*(j:ℝ)+1+u ∈ Icc (2*(j:ℝ)+1) (2*j+2) := fun u u0 u1 =>
        ⟨by linarith, by linarith⟩
      have val : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → shH P o δ t (2*j+1+u)
            = ((1-t : ℝ):ℂ) * mid P (p P j) + (t:ℂ) * Fp P o j
          ∧ zzH P t (2*j+1+u) = (1-t) * zin P (p P j + 1) + t * zb P j 0 := by
        intro u u0 u1
        obtain ⟨a', b'⟩ := sh0_joint P j (mem u u0 u1)
        obtain ⟨c'', d''⟩ := c1_joint P o small δ δ0 δ4 per j (mem u u0 u1)
        have ey : 2*(j:ℝ)+1+u - (2*j+1) = u := by ring
        rw [ey] at a' b' d''
        have flatz : zb P j u = zb P j 0 := by
          have e : ∀ v : ℝ, (sig P j : ℝ) * zb P j v = sig P j * zb P j 0 + Vj P j * v := fun v => by
            unfold zb Vj; ring
          have h := e u
          rw [V0, zero_mul, add_zero] at h
          have s0 : (sig P j : ℝ) ≠ 0 := by
            intro z; have := sig_sq P j; rw [z, zero_mul] at this; exact zero_ne_one this
          exact mul_left_cancel₀ s0 h
        have empty := joint_empty P j g
        constructor
        · unfold shH js at *
          rw [a', c'', empty, Finset.sum_empty, add_zero]
        · unfold zzH
          rw [b', d'', flatz]
          unfold jz
          rw [empty, Finset.sum_empty, add_zero]
      rw [hH, Ht_pt P o small δ δ0 δ4 per C hv, Ht_pt P o small δ δ0 δ4 per C hv,
        (val u u0 u1).1, (val u u0 u1).2, (val a a0 a1).1, (val a a0 a1).2]
    refine ⟨-s, fun w hw => ?_⟩
    have e' : y + ((-s : ℤ) : ℝ) * ((2 * N P : ℕ) : ℝ) = 2*j+1+b := by rw [← ey']; push_cast; ring
    rw [e', ex] at hw
    have hw' : w ∈ Icc (2*(j:ℝ)+1) (2*j+2) := by
      have i : uIcc (2*(j:ℝ)+1+a) (2*j+1+b) ⊆ Icc (2*(j:ℝ)+1) (2*j+2) :=
        uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      exact i hw
    have := flat (w - (2*j+1)) (by linarith [hw'.1]) (by linarith [hw'.2])
    rw [add_sub_cancel] at this
    rw [this, ex]

include hv in
theorem Ht_regular (F : Frame e1 e2 v) :
    RegularFamily (fun _ : Fin 1 => ((2 * N P : ℕ) : ℝ))
      (fun t _ => Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C t) where
  pos _ := Nat.cast_pos.2 (by have := N_pos P; omega)
  cont _ := by
    have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
    have a : Continuous fun q : ℝ × ℝ => C.path (tau0 P q.2) := C.path_cont.comp ((tau0_cont P).comp continuous_snd)
    set Fr := front P o δ small δ0 (δ4.trans (by norm_num)) per 0 with hFr
    have cc' : Continuous Fr.c := cont_zig _ _ Fr.g_h1 Fr.g_h2 (fun j => (Fr.smooth_g j).continuous)
      fun _ => continuous_const
    have ch : Continuous Fr.height0 := cont_zig _ _ Fr.z_h1 Fr.z_h2 (fun j => (Fr.smooth_z j).continuous)
      fun j => by unfold Front.zO; fun_prop
    have b : Continuous fun q : ℝ × ℝ => Fr.curve e1 e2 v q.2 :=
      (cont_pt (e1 := e1) (e2 := e2) (v := v) _ _ cc' ch).comp continuous_snd
    exact ((continuous_const.sub continuous_fst).smul a).add (continuous_fst.smul b)
  per t _ := Ht_per P o small δ δ0 δ4 per C t
  simple t ht i j x y e := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at e ⊢; exact Ht_simple_zero P o small δ δ0 δ4 per C hv x y e
    · exact Ht_simple_pos P o small δ δ0 δ4 per C hv F t h ht.2 x y e
  loc t0 ht0 side _ _ x0 x1 h01 rest := by
    have r : Rest P o δ t0 x0 x1 := fun x hx => by
      have h := rest x hx
      rw [Ht_pt P o small δ δ0 δ4 per C hv, Ht_pt P o small δ δ0 δ4 per C hv] at h
      exact pt_inj F h
    obtain ⟨w, σ, α, β, nw, sσ, a, b, mon⟩ := cover P o small δ δ0 δ4 per t0 ht0.1 ht0.2 x0 x1 h01 r
    refine ⟨pt e1 e2 v w σ, 1/9, by norm_num, min (x0 - α) (β - x1), lt_min (by linarith) (by linarith),
      fun t ht _ _ x y ax xy yb => ?_⟩
    have mx : x ∈ Icc α β := ⟨by linarith [min_le_left (x0-α) (β-x1)], by linarith [min_le_right (x0-α) (β-x1)]⟩
    have my : y ∈ Icc α β := ⟨mx.1.trans xy, by linarith [min_le_right (x0-α) (β-x1)]⟩
    rw [Ht_pt P o small δ δ0 δ4 per C hv, Ht_pt P o small δ δ0 δ4 per C hv, pt_sub]
    set Δ := shH P o δ t y - shH P o δ t x with hΔ
    set Δz := zzH P t y - zzH P t x with hz
    have cone : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ dt Δ (mf w s) := by
      intro s hs
      have a := (mon.1 s hs).1 mx my xy
      have b := (mon.1 s hs).2 mx my xy
      simp only at a b
      rw [hΔ, dot_sub_left (shH P o δ t y), dt_shH, dt_shH]
      have u := mul_le_mul_of_nonneg_left a (sub_nonneg.2 ht.2)
      have v' := mul_le_mul_of_nonneg_left b ht.1
      linarith
    have up : 0 ≤ σ * Δz := by
      have a := mon.2.1 mx my xy
      have b := mon.2.2 mx my xy
      simp only at a b
      have u := mul_le_mul_of_nonneg_left a (sub_nonneg.2 ht.2)
      have v' := mul_le_mul_of_nonneg_left b ht.1
      have e : σ * Δz = ((1-t) * (σ * hh0 P y) + t * (σ * h1 P y))
          - ((1-t) * (σ * hh0 P x) + t * (σ * h1 P x)) := by
        rw [hz]; unfold zzH; ring
      rw [e]; linarith
    have c1 := cone 1 (Or.inl rfl)
    have c2 := cone (-1) (Or.inr rfl)
    rw [dot_mf] at c1 c2
    set A := dt Δ w with hA
    set B := dt Δ (Complex.I * w) with hB
    have Bb : |B| ≤ 8 * A := abs_le.2 ⟨by linarith, by linarith⟩
    have A0 : 0 ≤ A := by linarith [abs_nonneg B]
    have lag : A^2 + B^2 = ‖Δ‖^2 * ‖w‖^2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hA, hB, Complex.normSq_apply,
        Complex.normSq_apply]
      unfold dt; simp; ring
    have nΔ : ‖Δ‖ ≤ 9 * A := by
      have s1 : ‖Δ‖^2 ≤ ‖Δ‖^2 * ‖w‖^2 := le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
      have s2 : B^2 ≤ (8*A)^2 := by
        rw [← sq_abs B]
        exact pow_le_pow_left₀ (abs_nonneg _) Bb 2
      have s3 : ‖Δ‖^2 ≤ (9*A)^2 := by nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 s3
    have sq1 : σ * σ = 1 := by rcases sσ with k | k <;> rw [k] <;> norm_num
    have az : |Δz| = σ * Δz := by
      rcases sσ with k | k <;> rw [k] at up ⊢
      · rw [one_mul] at up ⊢; exact abs_of_nonneg up
      · rw [neg_one_mul] at up ⊢; exact abs_of_nonpos (by linarith)
    have ip : ⟪pt e1 e2 v w σ, pt e1 e2 v Δ Δz⟫ = A + σ * Δz := by
      rw [F.inner_pt, hA]; unfold dt; ring
    have np : ‖pt e1 e2 v Δ Δz‖ ≤ ‖Δ‖ + |Δz| := by
      have s : ‖pt e1 e2 v Δ Δz‖^2 = ‖Δ‖^2 + |Δz|^2 := by
        rw [← real_inner_self_eq_norm_sq, F.inner_pt, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))).1 ?_
      rw [s]
      nlinarith [mul_nonneg (norm_nonneg Δ) (abs_nonneg Δz)]
    rw [ip]
    rw [az] at np
    linarith

theorem Ht_reg_one (F : Frame e1 e2 v) :
    PieceReg ((2 * N P : ℕ) : ℝ) (Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C 1) := by
  have d4 : δ ≤ 1/4 := δ4.trans (by norm_num)
  have one : Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C 1
      = (front P o δ small δ0 (δ4.trans (by norm_num)) per 0).curve e1 e2 v := by
    funext x; unfold Ht; rw [sub_self, zero_smul, zero_add, one_smul]
  rw [one]
  set Fr := front P o δ small δ0 (δ4.trans (by norm_num)) per 0 with hFr
  have val : ∀ x, Fr.curve e1 e2 v x = pt e1 e2 v (c1 P o δ x) (h1 P x) := fun x => by
    unfold Front.curve
    rw [hFr, front_c P o small δ δ0 δ4 per, front_h P o small δ δ0 δ4 per]
  have zpt : pt e1 e2 v (0:ℂ) 0 = 0 := by unfold pt; simp
  refine pieceReg_of_cells fun m => ?_
  obtain ⟨j, h | h⟩ := parity m
  · right
    have e : (m:ℝ) = 2*(j:ℝ) := by rw [h]; push_cast; ring
    rw [e]
    refine ⟨fun x => pt e1 e2 v (g' P o δ j (x - 2*j)) 0, ?_, fun x hx => ⟨?_, ?_⟩⟩
    · have c : Continuous fun x : ℝ => g' P o δ j (x - 2*j) :=
        (G'_smooth _ _ _ _ _).continuous.comp (continuous_id.sub continuous_const)
      exact (cont_pt (e1 := e1) (e2 := e2) (v := v) _ _ c continuous_const).continuousOn
    · have d : HasDerivAt (fun x : ℝ => g P o δ j (x - 2*j)) (g' P o δ j (x - 2*j)) x := by
        have a : HasDerivAt (g P o δ j) (g' P o δ j (x - 2*j)) (x - 2*j) := G_deriv δ0 _
        exact a.comp_sub_const x (2*(j:ℝ))
      have hp := hasDerivWithinAt_pt (e1 := e1) (e2 := e2) (v := v) d.hasDerivWithinAt
        (hasDerivWithinAt_const x (Icc (2*(j:ℝ)) (2*j+1)) ((Mc P (p P j) : ℝ)/2))
      have eq : ∀ y ∈ Icc (2*(j:ℝ)) (2*j+1), Fr.curve e1 e2 v y
          = pt e1 e2 v (g P o δ j (y - 2*j)) ((Mc P (p P j) : ℝ)/2) := fun y hy => by
        obtain ⟨a, b⟩ := c1_piece P o small δ δ0 δ4 per j hy
        rw [val, a, b]
      exact hp.congr eq (eq x hx)
    · intro z
      rw [← zpt] at z
      exact g'_ne P o δ small δ0 d4 j _ (pt_inj F z).1
  · have e : (m:ℝ) = 2*(j:ℝ)+1 := by rw [h]; push_cast; ring
    rw [e]
    have e' : 2*(j:ℝ)+1+1 = 2*j+2 := by ring
    rw [e']
    have eq : ∀ y ∈ Icc (2*(j:ℝ)+1) (2*j+2), Fr.curve e1 e2 v y
        = pt e1 e2 v (Fp P o j) (zb P j (y - (2*j+1))) := fun y hy => by
      obtain ⟨a, b⟩ := c1_joint P o small δ δ0 δ4 per j hy
      rw [val, a, b]
    have lo : (2*(j:ℝ)+1) ∈ Icc (2*(j:ℝ)+1) (2*j+2) := ⟨le_rfl, by linarith⟩
    set D : ℝ := (Mc P (p P (j+1)) : ℝ)/2 - (Mc P (p P j) : ℝ)/2 with hD
    have zbv : ∀ x, zb P j x = (Mc P (p P j) : ℝ)/2 + x * D := fun x => by rw [hD]; unfold zb; ring
    by_cases c : D = 0
    · left
      intro x hx
      rw [eq x hx, eq _ lo, zbv, zbv, c, mul_zero, mul_zero]
    · right
      refine ⟨fun _ => pt e1 e2 v 0 D, continuousOn_const, fun x hx => ⟨?_, ?_⟩⟩
      · have d : HasDerivAt (fun x : ℝ => zb P j (x - (2*j+1))) D x := by
          have a : HasDerivAt (fun x : ℝ => (Mc P (p P j) : ℝ)/2 + (x - (2*j+1)) * D) D x := by
            have := (((hasDerivAt_id x).sub_const (2*(j:ℝ)+1)).mul_const D).const_add ((Mc P (p P j) : ℝ)/2)
            simpa using this
          exact a.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => zbv _)
        have hp := hasDerivWithinAt_pt (e1 := e1) (e2 := e2) (v := v)
          (hasDerivWithinAt_const x (Icc (2*(j:ℝ)+1) (2*j+2)) (Fp P o j)) d.hasDerivWithinAt
        exact hp.congr eq (eq x hx)
      · intro z
        rw [← zpt] at z
        exact c (pt_inj F z).2

include hv in
theorem has_type (IE : IsotopyExtensionThm) (F : Frame e1 e2 v) :
    HasType C.link (fun _ : Fin 1 => ((2 * N P : ℕ) : ℝ))
      fun _ => (front P o δ small δ0 (δ4.trans (by norm_num)) per 0).curve e1 e2 v := by
  have zero : HasType C.link (fun _ : Fin 1 => ((2 * N P : ℕ) : ℝ))
      fun _ => Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C 0 := by
    refine ⟨C.link, Link.equiv_refl _, Equiv.refl _, fun i => ?_⟩
    refine ⟨tau0 P, tau0_cont P, tau0_mono P, tau0_per P, fun x => ?_⟩
    show Ht P o small δ δ0 δ4 per C 0 x = C.path (tau0 P x)
    unfold Ht; rw [sub_zero, one_smul, zero_smul, add_zero]
  have r := isotopyExtension_of_thm IE 1 _
    (fun t _ => Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C t)
    (Ht_regular P o small δ δ0 δ4 per C hv F) (fun _ => Ht_reg_one P o small δ δ0 δ4 per C F) C.link zero
  have one : Ht P o small δ δ0 δ4 per (e1 := e1) (e2 := e2) (v := v) C 1
      = (front P o δ small δ0 (δ4.trans (by norm_num)) per 0).curve e1 e2 v := by
    funext x; unfold Ht; rw [sub_self, zero_smul, zero_add, one_smul]
  exact one ▸ r

/-- **Lemma 1 of file 10**: the curve has the knot type of the polygon. -/
theorem shape : Shape := fun n _ P e1 e2 v F C hv o δ small δ0 δ4 per IE => has_type P o small δ δ0 δ4 per C hv IE F

/-- **`OpenCurve` from the statement about the double points alone.** -/
theorem open_curve_of_doubles (doubles : ∀ (n : ℕ) [NeZero n] (P : Polygon n), Doubles P) : OpenCurve :=
  open_curve_of shape doubles

/-- the target, from the published theorems and `Doubles` -/
theorem lattice_bound_of_doubles (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm)
    (doubles : ∀ (n : ℕ) [NeZero n] (P : Polygon n), Doubles P)
    (K : Link) (nontrivial : ¬IsUnknot K) {n : ℕ} [NeZero n] (C : Closed n) (type : K.Equiv C.link) :
    34 * K.arcIndex ≤ 9 * n :=
  lattice_bound IE DP (open_curve_of_doubles doubles) K nontrivial C type

end Cut
end Lattice
