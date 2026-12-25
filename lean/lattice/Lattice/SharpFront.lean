/- The all-sharp curve is a `Front`; its double points satisfy the hypothesis of the front bound. -/
import Lattice.SharpArc
import Lattice.Sense

open Ropelength Real Set
open scoped ContDiff

namespace Lattice
namespace Sharp

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### Periodicity and joins -/

theorem H_per' (q m : ℤ) : H P (q + m * K P) = H P q + m * (4 * wturn P) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show q + ((k:ℤ)+1) * K P = q + k * K P + K P by ring, H_per, ih]; ring
  | pred k ih =>
    have := H_per P (q + (-(k:ℤ)-1) * K P)
    rw [show q + (-(k:ℤ)-1) * K P + K P = q + -(k:ℤ) * K P by ring, ih] at this
    linear_combination -this

theorem dir_period (H k : ℤ) : dir (((H + 4 * k : ℤ) : ℝ) / 2) = dir ((H:ℝ) / 2) := by
  rw [dir_mod, dir_mod, show (H + 4 * k) % 4 = H % 4 by omega]

theorem V_per (d : ℝ) (q m : ℤ) (p : ℕ) : V P d (q + m * K P) p = V P d q p := by
  have h1 : q + m * K P + 1 = q + 1 + m * K P := by ring
  have hv : dir (((H P (q + m * K P) + τ P (q + m * K P) / 2 : ℤ) : ℝ) / 2)
      = dir (((H P q + τ P q / 2 : ℤ) : ℝ) / 2) := by
    rw [H_per', τ_per', show H P q + m * (4 * wturn P) + τ P q / 2
      = H P q + τ P q / 2 + 4 * (m * wturn P) by ring, dir_period]
  unfold V ρ ξ
  simp only [hv]
  simp only [h1, τ_per', ρn_per', ξn_per', S_per', U_per', Nv_per']

theorem Vj_per (d : ℝ) (j m : ℤ) : Vj P d (j + m * Nn P) = Vj P d j := by
  unfold Vj; rw [(per6 P j m).1, (per6 P j m).2, V_per]

theorem sj_per (j m : ℤ) : sj P (j + m * Nn P) = sj P j := by
  unfold sj sp; simp only [(per6 P j m).1, (per6 P j m).2, τ_per']

theorem Hj_per (j m : ℤ) : Hj P (j + m * Nn P) = Hj P j + m * (4 * wturn P) := by
  unfold Hj Hp
  simp only [(per6 P j m).1, (per6 P j m).2, τ_per', show j/6 + m * K P + 1 = j/6 + 1 + m * K P by ring, H_per']
  split_ifs <;> ring

theorem g_per (d : ℝ) (j m : ℤ) : g P d (j + m * Nn P) = g P d j := by
  funext x
  have e : j + m * Nn P + 1 = j + 1 + m * Nn P := by ring
  unfold g
  rw [sj_per, Vj_per, e, Vj_per, Hj_per]
  have a : dir (((((Hj P j + m * (4 * wturn P) : ℤ)) : ℝ) + sj P j * x) / 2)
      = dir (((Hj P j : ℝ) + sj P j * x) / 2) := by
    unfold dir
    have : ((π * ((((Hj P j + m * (4 * wturn P) : ℤ) : ℝ) + sj P j * x) / 2) : ℝ) : ℂ) * Complex.I
        = ((π * (((Hj P j : ℝ) + sj P j * x) / 2) : ℝ) : ℂ) * Complex.I
          + ((m * wturn P : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have b : dir (((Hj P j + m * (4 * wturn P) : ℤ) : ℝ) / 2) = dir ((Hj P j : ℝ) / 2) := by
    rw [show Hj P j + m * (4 * wturn P) = Hj P j + 4 * (m * wturn P) by ring, dir_period]
  rw [a, b]

theorem Hj_next (j : ℤ) : Hj P (j+1) = Hj P j + sj P j := by
  have t := τ_cases P (j/6)
  have p : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
  have Hs := H_succ P (j/6)
  have e : (j % 6 ≠ 5 ∧ (j+1)/6 = j/6 ∧ ((j+1) % 6).toNat = (j%6).toNat + 1) ∨
      (j % 6 = 5 ∧ (j+1)/6 = j/6+1 ∧ ((j+1) % 6).toNat = 0) := by omega
  unfold Hj sj
  rcases e with ⟨c, e1, e2⟩ | ⟨c, e1, e2⟩
  · rw [e1, e2]
    have q : (j%6).toNat = 0 ∨ (j%6).toNat = 1 ∨ (j%6).toNat = 2 ∨ (j%6).toNat = 3 ∨ (j%6).toNat = 4 := by omega
    rcases t with t | t | t | t | t <;> rcases q with q | q | q | q | q <;> rw [q] <;>
      simp [Hp, sp, t] <;> omega
  · rw [e1, e2, show (j%6).toNat = 5 by omega]
    rcases t with t | t | t | t | t <;> simp [Hp, sp, t] <;> omega

/-! ### The pieces move in the direction `a` -/

theorem smooth_dir {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => dir (f x) := by
  unfold dir
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h)).mul contDiff_const).cexp

theorem smooth_a (j : ℤ) : ContDiff ℝ ∞ (a P j) := by
  unfold a; exact (contDiff_const.add (contDiff_const.mul contDiff_id)).div_const 2

theorem smooth_g (d : ℝ) (j : ℤ) : ContDiff ℝ ∞ (g P d j) := by
  unfold g
  split
  · exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  · exact contDiff_const.sub (contDiff_const.mul ((smooth_dir
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const 2)).sub contDiff_const))

/-- the direction of a straight piece -/
theorem straight_dir (j : ℤ) (h : ¬Arc P j) :
    (¬Conn P j ∧ dir ((Hj P j : ℝ) / 2) = U P (own P j)) ∨
    (Conn P j ∧ dir ((Hj P j : ℝ) / 2)
      = ((if ρn P (j/6) < ρn P (j/6+1) then 1 else -1 : ℝ) : ℂ) * Nv P (own P j)) := by
  have Uq : ∀ q, dir ((H P q : ℝ) / 2) = U P q := fun q => rfl
  have Hs := H_succ P (j/6)
  have l : 0 ≤ j % 6 ∧ j % 6 < 6 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  rcases kinds P j h with c | ⟨c, k⟩
  · right
    refine ⟨c, ?_⟩
    have t := c.1
    have o : own P j = j/6 := by unfold own; rw [if_pos (Or.inr c)]
    have v : Hj P j = H P (j/6) + τ P (j/6) / 2 := by
      unfold Hj Hp
      rw [c.2, show (2:ℤ).toNat = 2 by rfl, if_neg (show ¬((2:ℕ) = 0) by omega),
        if_neg (show τ P (j/6) ≠ 0 by omega), if_neg (show ¬(τ P (j/6) = 1 ∨ τ P (j/6) = -1) by omega),
        if_neg (show ¬((2:ℕ) = 1) by omega), if_pos (show (2:ℕ) ≤ 3 by omega)]
    rw [v, o]
    exact (rev_v P _ t).1
  left
  refine ⟨c, ?_⟩
  rw [own_nc P j c]
  rcases k with p | ⟨p, t⟩ | ⟨p, t⟩ | ⟨p, t⟩
  · have v : Hj P j = H P (j/6) := by unfold Hj Hp; rw [p]; rfl
    rw [v, if_pos p, Uq]
  · have v : Hj P j = H P (j/6) := by
      unfold Hj Hp; rw [if_neg (show (j%6).toNat ≠ 0 by omega), if_pos t]
    rw [v, if_neg p, ← Uq (j/6+1), Hs, t, add_zero]
  · have v : Hj P j = H P (j/6+1) := by
      unfold Hj Hp
      rw [if_neg (show (j%6).toNat ≠ 0 by omega), if_neg (show τ P (j/6) ≠ 0 by omega), if_pos t,
        if_neg (show (j%6).toNat ≠ 1 by omega)]
    rw [v, if_neg (show j % 6 ≠ 0 by omega), Uq]
  · have v : Hj P j = H P (j/6+1) := by
      unfold Hj Hp
      rw [if_neg (show (j%6).toNat ≠ 0 by omega), if_neg (show τ P (j/6) ≠ 0 by omega),
        if_neg (show ¬(τ P (j/6) = 1 ∨ τ P (j/6) = -1) by omega), if_neg (show (j%6).toNat ≠ 1 by omega),
        if_neg (show ¬((j%6).toNat ≤ 3) by omega)]
    rw [v, if_neg (show j % 6 ≠ 0 by omega), Uq]

theorem straight_step (j : ℤ) (h : ¬Arc P j) :
    ∃ r > (0:ℝ), Vj P 1 (j+1) - Vj P 1 j = (r:ℂ) * dir ((Hj P j : ℝ) / 2) := by
  have s := (sj_zero P j).2 h
  have e0 := ends P 1 j s 0 (Or.inl rfl)
  have e1 := ends P 1 j s 1 (Or.inr rfl)
  rw [if_pos rfl, add_zero] at e0
  rw [if_neg one_ne_zero] at e1
  rcases straight_dir P j h with ⟨c, dv⟩ | ⟨c, dv⟩
  · rw [if_neg c] at e0 e1
    refine ⟨lim P 1 j 1 - lim P 1 j 0, sub_pos.2 (lim_lt P 1 one_pos le_rfl j h c), ?_⟩
    rw [e0, e1, dv]; push_cast; ring
  · rw [if_pos c] at e0 e1
    obtain ⟨u0, -, -, -, -, -⟩ := sizes P 1 one_pos le_rfl (j/6)
    have ne := rev_ne P (j/6) c.1
    have rq := ρn_bounds P (j/6)
    have rq' := ρn_bounds P (j/6+1)
    set σ : ℝ := if ρn P (j/6) < ρn P (j/6+1) then 1 else -1 with hσ
    have key : 0 < σ * (lim P 1 j 1 - lim P 1 j 0) ∧ σ * σ = 1 := by
      rw [limK P 1 j c, limK P 1 j c, ← hσ, hσ]
      unfold ρ
      split
      · have : (ρn P (j/6) : ℝ) + 10 ≤ ρn P (j/6+1) := by
          exact_mod_cast (show ρn P (j/6) + 10 ≤ ρn P (j/6+1) by omega)
        have := mul_le_mul_of_nonneg_left this u0.le
        constructor
        · nlinarith
        · norm_num
      · have : (ρn P (j/6+1) : ℝ) + 10 ≤ ρn P (j/6) := by
          exact_mod_cast (show ρn P (j/6+1) + 10 ≤ ρn P (j/6) by omega)
        have := mul_le_mul_of_nonneg_left this u0.le
        constructor
        · nlinarith
        · norm_num
    refine ⟨σ * (lim P 1 j 1 - lim P 1 j 0), key.1, ?_⟩
    have ss : (σ:ℂ) * σ = 1 := by exact_mod_cast key.2
    rw [e0, e1, dv]
    push_cast
    linear_combination (-(((lim P 1 j 1 : ℝ) : ℂ) - (lim P 1 j 0 : ℝ)) * Nv P (own P j)) * ss

theorem tangent (j : ℤ) (x : ℝ) : ∃ r > (0:ℝ), deriv (g P 1 j) x = r * dir (a P j x) := by
  by_cases h : Arc P j
  · have s := arc_turn P j h
    have s0 : sj P j ≠ 0 := by omega
    obtain ⟨u0, -, -, -, -, -⟩ := sizes P 1 one_pos le_rfl 0
    refine ⟨1 * unit P * (π/2), mul_pos u0 (by have := Real.pi_pos; linarith), ?_⟩
    have inner : HasDerivAt (fun x : ℝ => ((π * (((Hj P j : ℝ) + sj P j * x) / 2) : ℝ) : ℂ) * Complex.I)
        (((π * ((sj P j : ℝ) / 2) : ℝ) : ℂ) * Complex.I) x := by
      have r : HasDerivAt (fun x : ℝ => π * (((Hj P j : ℝ) + sj P j * x) / 2)) (π * ((sj P j : ℝ) / 2)) x := by
        have := ((((hasDerivAt_id x).const_mul (sj P j : ℝ)).const_add (Hj P j : ℝ)).div_const 2).const_mul π
        simpa using this
      exact r.ofReal_comp.mul_const Complex.I
    have d1 : HasDerivAt (fun x : ℝ => dir (((Hj P j : ℝ) + sj P j * x) / 2))
        (dir (a P j x) * (((π * ((sj P j : ℝ) / 2) : ℝ) : ℂ) * Complex.I)) x := inner.cexp
    have d2 := ((d1.sub_const (dir ((Hj P j : ℝ) / 2))).const_mul
      (Complex.I * (sj P j : ℂ) * ((1 * unit P : ℝ) : ℂ))).const_sub (Vj P 1 j)
    have e : g P 1 j = fun x => Vj P 1 j - Complex.I * (sj P j : ℂ) * ((1 * unit P : ℝ) : ℂ)
        * (dir (((Hj P j : ℝ) + sj P j * x) / 2) - dir ((Hj P j : ℝ) / 2)) := by
      funext y; unfold g; rw [if_neg s0]
    rw [e, d2.deriv]
    have sq : ((sj P j : ℤ) : ℂ) * (sj P j : ℂ) = 1 := by rcases s with s | s <;> rw [s] <;> simp
    have I2 := Complex.I_mul_I
    push_cast
    linear_combination (-(((unit P : ℂ)) * dir (a P j x) * (π/2) * ((sj P j : ℂ) * (sj P j : ℂ)))) * I2
      + (((unit P : ℂ)) * dir (a P j x) * (π/2)) * sq
  · have s := (sj_zero P j).2 h
    obtain ⟨r, r0, e⟩ := straight_step P j h
    refine ⟨r, r0, ?_⟩
    have f : g P 1 j = fun x : ℝ => Vj P 1 j + (x:ℂ) * (Vj P 1 (j+1) - Vj P 1 j) := by
      funext y; unfold g; rw [if_pos s]
    have d := (((hasDerivAt_id x).ofReal_comp.mul_const (Vj P 1 (j+1) - Vj P 1 j)).const_add (Vj P 1 j))
    have av : a P j x = (Hj P j : ℝ) / 2 := by unfold a; rw [s]; simp
    rw [f, av, ← e]
    simpa using d.deriv

/-! ### The front -/

/-- the constants at which the heights are taken -/
noncomputable def cc (i : ℕ) : ℝ := (2*i+1) / 8

noncomputable def NN : ℕ := (Nn P).toNat
theorem NN_cast : ((NN P : ℕ) : ℤ) = Nn P :=
  Int.toNat_of_nonneg (by unfold Nn; have := K_pos P; omega)

noncomputable def front (i : ℕ) : Front (NN P) where
  g := g P 1
  a := a P
  z j _ := (Mj P j : ℝ) / 2
  kR j := ⌈cc i + (Mj P j : ℝ) / 4 - a P j 1⌉
  kL j := -⌈cc i + (Mj P j : ℝ) / 4 + a P j 1⌉
  w := wturn P
  N_pos := by
    have a := NN_cast P
    have b : 0 < Nn P := by unfold Nn; have := K_pos P; omega
    omega
  smooth_g := smooth_g P 1
  smooth_a := smooth_a P
  smooth_z _ := contDiff_const
  tangent j x _ := tangent P j x
  per_g j := by
    have := g_per P 1 j 1
    rwa [one_mul, ← NN_cast] at this
  per_a j x := by
    have h := Hj_per P j 1
    have s := sj_per P j 1
    rw [one_mul, ← NN_cast] at h s
    unfold a; rw [h, s]; push_cast; ring
  per_z j := by
    have := Mj_per P j 1
    rw [one_mul, ← NN_cast] at this
    funext x; rw [this]
  per_kR j := by
    have h := Hj_per P j 1
    have s := sj_per P j 1
    have m := Mj_per P j 1
    rw [one_mul, ← NN_cast] at h s m
    have e : cc i + (Mj P j : ℝ) / 4 - a P (j + (NN P : ℤ)) 1
        = cc i + (Mj P j : ℝ) / 4 - a P j 1 - ((2 * wturn P : ℤ) : ℝ) := by
      unfold a; rw [h, s]; push_cast; ring
    rw [m, e, Int.ceil_sub_intCast]
  per_kL j := by
    have h := Hj_per P j 1
    have s := sj_per P j 1
    have m := Mj_per P j 1
    rw [one_mul, ← NN_cast] at h s m
    have e : cc i + (Mj P j : ℝ) / 4 + a P (j + (NN P : ℤ)) 1
        = cc i + (Mj P j : ℝ) / 4 + a P j 1 + ((2 * wturn P : ℤ) : ℝ) := by
      unfold a; rw [h, s]; push_cast; ring
    rw [m, e, Int.ceil_add_intCast]; ring
  join_g j := by rw [g_one, g_zero]
  join_a j := by unfold a; rw [Hj_next]; push_cast; ring

/-! ### Parameters and pieces -/

/-- the piece of a parameter, and the point of the piece (the end, on a joint) -/
noncomputable def pj (x : ℝ) : ℤ := ⌊x⌋ / 2
noncomputable def uj (x : ℝ) : ℝ := if ⌊x⌋ % 2 = 0 then x - ⌊x⌋ else 1

theorem uj_mem (x : ℝ) : uj x ∈ Icc (0:ℝ) 1 := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  unfold uj; split
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem c_eq (i : ℕ) (x : ℝ) : (front P i).c x = g P 1 (pj x) (uj x) := by
  unfold Front.c zig zcell pj uj
  split
  · rename_i h
    have : (2:ℝ) * ((⌊x⌋/2 : ℤ) : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast (show 2 * (⌊x⌋/2) = ⌊x⌋ by omega)
    show g P 1 _ (x - ⌊x⌋) = _
    rfl
  · rfl

theorem piece_param (x : ℝ) : (uj x < 1 → x = 2 * (pj x : ℝ) + uj x) ∧
    (uj x = 1 → x ∈ Icc (2 * (pj x : ℝ) + 1) (2 * (pj x : ℝ) + 2)) := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  unfold uj pj
  by_cases h : ⌊x⌋ % 2 = 0
  · have e : (2:ℝ) * ((⌊x⌋/2 : ℤ) : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast (show 2 * (⌊x⌋/2) = ⌊x⌋ by omega)
    rw [if_pos h, e]
    exact ⟨fun _ => by ring, fun k => ⟨by linarith, by linarith⟩⟩
  · have e : (2:ℝ) * ((⌊x⌋/2 : ℤ) : ℝ) + 1 = (⌊x⌋ : ℝ) := by
      exact_mod_cast (show 2 * (⌊x⌋/2) + 1 = ⌊x⌋ by omega)
    rw [if_neg h]
    exact ⟨fun k => absurd k (lt_irrefl _), fun _ => ⟨by linarith, by linarith⟩⟩

theorem shift_param (x : ℝ) (m : ℤ) : pj (x + m * (2 * NN P : ℕ)) = pj x + m * Nn P
    ∧ uj (x + m * (2 * NN P : ℕ)) = uj x := by
  have e : (m:ℝ) * ((2 * NN P : ℕ) : ℝ) = ((2 * (m * Nn P) : ℤ) : ℝ) := by
    rw [← NN_cast]; push_cast; ring
  unfold pj uj
  rw [e, Int.floor_add_intCast]
  have p : (⌊x⌋ + 2 * (m * Nn P)) % 2 = ⌊x⌋ % 2 := by omega
  have d : (⌊x⌋ + 2 * (m * Nn P)) / 2 = ⌊x⌋ / 2 + m * Nn P := by omega
  rw [p, d]
  refine ⟨rfl, ?_⟩
  split
  · push_cast; ring
  · rfl

/-- the two parameters are of one point or one joint -/
theorem same_of (i : ℕ) (x y : ℝ)
    (h : (∃ m : ℤ, pj y = pj x + m * Nn P ∧ uj y = uj x) ∨
      (∃ m : ℤ, pj y = pj x + 1 + m * Nn P ∧ uj x = 1 ∧ uj y = 0) ∨
      (∃ m : ℤ, pj x = pj y + 1 + m * Nn P ∧ uj x = 0 ∧ uj y = 1)) : (front P i).Same x y := by
  unfold Front.Same
  rcases h with ⟨m, a, b⟩ | ⟨m, a, b, c⟩ | ⟨m, a, b, c⟩
  · refine ⟨-m, ?_⟩
    obtain ⟨p, u⟩ := shift_param P y (-m)
    have p' : pj (y + (-m : ℤ) * (2 * NN P : ℕ)) = pj x := by rw [p, a]; ring
    have u' : uj (y + (-m : ℤ) * (2 * NN P : ℕ)) = uj x := by rw [u, b]
    rcases lt_or_eq_of_le (uj_mem x).2 with l | l
    · left
      have e : y + (-m : ℤ) * (2 * NN P : ℕ) = x := by
        have a1 := (piece_param (y + (-m : ℤ) * (2 * NN P : ℕ))).1 (by rw [u']; exact l)
        rw [p', u', ← (piece_param x).1 l] at a1
        exact a1
      exact e.symm
    · right
      refine ⟨pj x, (piece_param x).2 l, ?_⟩
      have := (piece_param (y + (-m : ℤ) * (2 * NN P : ℕ))).2 (by rw [u']; exact l)
      rwa [p'] at this
  · refine ⟨-m, Or.inr ⟨pj x, (piece_param x).2 b, ?_⟩⟩
    obtain ⟨p, u⟩ := shift_param P y (-m)
    have p' : pj (y + (-m : ℤ) * (2 * NN P : ℕ)) = pj x + 1 := by rw [p, a]; ring
    have u' : uj (y + (-m : ℤ) * (2 * NN P : ℕ)) = 0 := by rw [u, c]
    have e := (piece_param (y + (-m : ℤ) * (2 * NN P : ℕ))).1 (by rw [u']; exact one_pos)
    rw [p', u'] at e
    rw [e]; push_cast; constructor <;> linarith
  · refine ⟨m, Or.inr ⟨pj y + m * Nn P, ?_, ?_⟩⟩
    · have e := (piece_param x).1 (by rw [b]; exact one_pos)
      rw [b, a] at e
      rw [e]; push_cast; constructor <;> linarith
    · obtain ⟨p, u⟩ := shift_param P y m
      have := (piece_param (y + (m : ℤ) * (2 * NN P : ℕ))).2 (by rw [u, c])
      rwa [p] at this

theorem straight_hor (j : ℤ) (h : ¬Arc P j) : Hor P j ↔ Hj P j % 2 = 0 := by
  have U2 : ∀ q : ℤ, (dir ((q:ℝ)/2)).im = 0 ↔ q % 2 = 0 := fun q => by
    rw [dir_pnt, pnt_re_im.2]
    split
    · rename_i c; exact ⟨fun _ => c, fun _ => rfl⟩
    · rename_i c
      have : (eps q : ℝ) ≠ 0 := by rcases eps_cases q with k | k <;> rw [k] <;> norm_num
      exact ⟨fun k => absurd k this, fun k => absurd k c⟩
  have axis : ∀ q : ℤ, (U P q).im = 0 ↔ H P q % 2 = 0 := fun q => U2 (H P q)
  have nv : ∀ q : ℤ, (Nv P q).im = 0 ↔ H P q % 2 = 1 := fun q => by
    unfold Nv
    split
    · rw [Complex.I_im]; constructor
      · intro k; exact absurd k one_ne_zero
      · intro k; omega
    · rw [Complex.one_im]; constructor
      · intro _; omega
      · intro _; rfl
  rcases straight_dir P j h with ⟨c, dv⟩ | ⟨c, dv⟩
  · unfold Hor; rw [if_neg c, ← axis, ← dv, U2]
  · unfold Hor; rw [if_pos c, ← nv, ← U2 (Hj P j), dv, Complex.im_ofReal_mul]
    have : (if ρn P (j/6) < ρn P (j/6+1) then (1:ℝ) else -1) ≠ 0 := by split <;> norm_num
    exact ⟨fun k => by rw [k, mul_zero], fun k => (mul_eq_zero.1 k).resolve_left this⟩

/-- at a double point the order of the heights is the order of both lifts -/
theorem sep (i : ℕ) (x y : ℝ) (e : (front P i).c x = (front P i).c y) : (front P i).Same x y ∨
    (0 < ((front P i).height0 x - (front P i).height0 y) * ((front P i).hR x - (front P i).hR y) ∧
      0 < ((front P i).height0 x - (front P i).height0 y) * ((front P i).hL x - (front P i).hL y)) := by
  rw [c_eq, c_eq] at e
  rcases meet P 1 one_pos le_rfl _ _ _ _ (uj_mem x) (uj_mem y) e with
    h | h | h | ⟨a1, a2, perp, lev, xo, yo⟩
  · exact Or.inl (same_of P i x y (Or.inl h))
  · exact Or.inl (same_of P i x y (Or.inr (Or.inl h)))
  · exact Or.inl (same_of P i x y (Or.inr (Or.inr h)))
  right
  -- both parameters lie on pieces
  have vals : ∀ x : ℝ, ¬Arc P (pj x) → uj x ∈ Ioo (0:ℝ) 1 →
      (front P i).height0 x = (Mj P (pj x) : ℝ) / 2 ∧
      (front P i).hR x = height 1 ((Mj P (pj x) : ℝ) / 2) ((Hj P (pj x) : ℝ) / 2) (cc i) ∧
      (front P i).hL x = height (-1) ((Mj P (pj x) : ℝ) / 2) ((Hj P (pj x) : ℝ) / 2) (cc i) := by
    intro x ar o
    have s := (sj_zero P _).2 ar
    have ev : ⌊x⌋ % 2 = 0 := by
      by_contra c
      have := o.2
      unfold uj at this
      rw [if_neg c] at this
      exact lt_irrefl _ this
    have av : ∀ t : ℝ, a P (pj x) t = (Hj P (pj x) : ℝ) / 2 := fun t => by unfold a; rw [s]; simp
    have m4 : (Mj P (pj x) : ℝ) / 4 = (Mj P (pj x) : ℝ) / 2 / 2 := by ring
    refine ⟨?_, ?_, ?_⟩
    · unfold Front.height0 zig zcell; rw [if_pos ev]; rfl
    · unfold Front.hR Front.lift zig zcell Front.lE; rw [if_pos ev]
      show 1 * (a P (pj x) _ + ((⌈cc i + (Mj P (pj x) : ℝ) / 4 - a P (pj x) 1⌉ : ℤ) : ℝ)) = _
      rw [av, av, m4]; unfold height; simp only [one_mul]
    · unfold Front.hL Front.lift zig zcell Front.lE; rw [if_pos ev]
      show (-1) * (a P (pj x) _ + ((-⌈cc i + (Mj P (pj x) : ℝ) / 4 + a P (pj x) 1⌉ : ℤ) : ℝ)) = _
      rw [av, av, m4]; unfold height
      have e : ∀ u v : ℝ, u - -1 * v = u + v := fun u v => by ring
      rw [e]; push_cast; ring
  obtain ⟨z1, r1, l1⟩ := vals x a1 xo
  obtain ⟨z2, r2, l2⟩ := vals y a2 yo
  rw [z1, z2, r1, r2, l1, l2]
  have odd : (Hj P (pj x) - Hj P (pj y)) % 2 = 1 := by
    have h1 := straight_hor P _ a1
    have h2 := straight_hor P _ a2
    have : ¬(Hj P (pj x) % 2 = 0 ↔ Hj P (pj y) % 2 = 0) := fun k => perp (h1.trans (k.trans h2.symm))
    omega
  -- the lower piece is lower for both lifts
  have key : ∀ (m1 m2 h1 h2 : ℤ), (h1 - h2) % 2 = 1 → m1 + 2 ≤ m2 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      height σ ((m1:ℝ)/2) ((h1:ℝ)/2) (cc i) < height σ ((m2:ℝ)/2) ((h2:ℝ)/2) (cc i) := by
    intro m1 m2 h1 h2 o l σ hσ
    have g1 : (1:ℝ) ≤ (m2:ℝ)/2 - (m1:ℝ)/2 := by
      have : (m1:ℝ) + 2 ≤ m2 := by exact_mod_cast l
      linarith
    refine below_of_perp σ _ _ _ _ _ hσ g1 ((h1 - h2) / 2) ?_
    have : h1 - h2 = 2 * ((h1-h2)/2) + 1 := by omega
    have : (h1:ℝ) - h2 = 2 * (((h1-h2)/2 : ℤ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have pos : ∀ (m1 m2 h1 h2 : ℤ), (h1 - h2) % 2 = 1 → m1 + 2 ≤ m2 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      0 < ((m1:ℝ)/2 - (m2:ℝ)/2) * (height σ ((m1:ℝ)/2) ((h1:ℝ)/2) (cc i) - height σ ((m2:ℝ)/2) ((h2:ℝ)/2) (cc i)) := by
    intro m1 m2 h1 h2 o l σ hσ
    have a : (m1:ℝ) + 2 ≤ m2 := by exact_mod_cast l
    have b := key m1 m2 h1 h2 o l σ hσ
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rcases le_abs.1 lev with c | c
  · have l : Mj P (pj y) + 2 ≤ Mj P (pj x) := by omega
    have o' : (Hj P (pj y) - Hj P (pj x)) % 2 = 1 := by omega
    have flip : ∀ a b c d : ℝ, 0 < (b - a) * (d - c) → 0 < (a - b) * (c - d) := fun a b c d h => by
      rwa [show (a - b) * (c - d) = (b - a) * (d - c) by ring]
    exact ⟨flip _ _ _ _ (pos _ _ _ _ o' l 1 (Or.inl rfl)), flip _ _ _ _ (pos _ _ _ _ o' l (-1) (Or.inr rfl))⟩
  · have l : Mj P (pj x) + 2 ≤ Mj P (pj y) := by omega
    exact ⟨pos _ _ _ _ odd l 1 (Or.inl rfl), pos _ _ _ _ odd l (-1) (Or.inr rfl)⟩

/-! ### The bound, averaged over the four constants -/

theorem ceil_quarter (i : ℕ) (hi : i < 4) (p : ℤ) : ⌈cc i + (p:ℝ)/4⌉ = ((i:ℤ) + p + 4) / 4 := by
  rw [Int.ceil_eq_iff]
  set m : ℤ := ((i:ℤ) + p + 4) / 4 with hm
  have a : 4 * m ≤ i + p + 4 := by omega
  have b : (i:ℤ) + p + 4 ≤ 4 * m + 3 := by omega
  have a' : 4 * (m:ℝ) ≤ i + p + 4 := by exact_mod_cast a
  have b' : (i:ℝ) + p + 4 ≤ 4 * m + 3 := by exact_mod_cast b
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have i3 : (i:ℝ) ≤ 3 := by exact_mod_cast (show i ≤ 3 by omega)
  unfold cc
  constructor <;> linarith

theorem hermite4 (p : ℤ) : (0 + p + 4) / 4 + (1 + p + 4) / 4 + (2 + p + 4) / 4 + (3 + p + 4) / 4 = p + 4 := by
  have e : p = p % 4 + 4 * (p / 4) := (Int.emod_add_mul_ediv p 4).symm
  have r0 : 0 ≤ p % 4 := Int.emod_nonneg _ (by norm_num)
  have r4 : p % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have split : ∀ c : ℤ, (c + p + 4) / 4 = (c + p % 4 + 4) / 4 + p / 4 := fun c => by
    conv_lhs => rw [e]
    rw [show c + (p % 4 + 4 * (p / 4)) + 4 = c + p % 4 + 4 + 4 * (p / 4) by ring,
      Int.add_mul_ediv_left _ _ (by norm_num)]
  rw [split 0, split 1, split 2, split 3]
  have key : ∀ r : ℤ, 0 ≤ r → r < 4 → (0 + r + 4) / 4 + (1 + r + 4) / 4 + (2 + r + 4) / 4 + (3 + r + 4) / 4 = r + 4 := by
    intro r a b
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with h | h | h | h <;> subst h <;> decide
  have k := key _ r0 r4
  linear_combination k - e

theorem quarter_sum (p q : ℤ) :
    ∑ i ∈ Finset.range 4, |(⌈cc i + (p:ℝ)/4⌉ : ℝ) - (⌈cc i + (q:ℝ)/4⌉ : ℝ)| = |(p:ℝ) - q| := by
  have key : ∀ p q : ℤ, q ≤ p → ∑ i ∈ Finset.range 4, |⌈cc i + (p:ℝ)/4⌉ - ⌈cc i + (q:ℝ)/4⌉| = p - q := by
    intro p q h
    have mono : ∀ i : ℤ, 0 ≤ (i + p + 4) / 4 - (i + q + 4) / 4 := fun i =>
      sub_nonneg.2 (Int.ediv_le_ediv (by norm_num) (by linarith))
    have c : ∀ i : ℕ, i < 4 → ∀ p : ℤ, ⌈cc i + (p:ℝ)/4⌉ = ((i:ℤ) + p + 4) / 4 := ceil_quarter
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [c 0 (by norm_num) p, c 1 (by norm_num) p, c 2 (by norm_num) p, c 3 (by norm_num) p,
      c 0 (by norm_num) q, c 1 (by norm_num) q, c 2 (by norm_num) q, c 3 (by norm_num) q]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [abs_of_nonneg (mono 0), abs_of_nonneg (mono 1), abs_of_nonneg (mono 2), abs_of_nonneg (mono 3)]
    have a := hermite4 p
    have b := hermite4 q
    linear_combination a - b
  have cast : ∀ p q : ℤ, q ≤ p → ∑ i ∈ Finset.range 4, |(⌈cc i + (p:ℝ)/4⌉ : ℝ) - (⌈cc i + (q:ℝ)/4⌉ : ℝ)| = (p:ℝ) - q := by
    intro p q h
    have := congrArg (fun z : ℤ => (z:ℝ)) (key p q h)
    simpa only [Int.cast_sum, Int.cast_abs, Int.cast_sub] using this
  rcases le_total q p with h | h
  · have : (q:ℝ) ≤ p := by exact_mod_cast h
    rw [cast p q h, abs_of_nonneg (by linarith : (0:ℝ) ≤ p - q)]
  · have : (p:ℝ) ≤ q := by exact_mod_cast h
    rw [abs_sub_comm (p:ℝ), abs_of_nonneg (by linarith : (0:ℝ) ≤ q - p), ← cast q p h]
    exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

theorem two_abs (m s : ℝ) : |m - 2*s| + |m + 2*s| = 2 * max |m| (2 * |s|) := by
  have e : 2 * |s| = |2 * s| := by rw [abs_mul]; norm_num
  rw [e]
  generalize 2 * s = t
  have key : ∀ m t : ℝ, 0 ≤ m → 0 ≤ t → |m - t| + |m + t| = 2 * max m t := by
    intro m t a b
    rw [abs_of_nonneg (show 0 ≤ m + t by linarith)]
    rcases le_total t m with c | c
    · rw [abs_of_nonneg (by linarith : 0 ≤ m - t), max_eq_left c]; ring
    · rw [abs_of_nonpos (by linarith : m - t ≤ 0), max_eq_right c]; ring
  rcases abs_cases m with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases abs_cases t with ⟨b, b'⟩ | ⟨b, b'⟩ <;> rw [a, b]
  · exact key m t a' b'
  · rw [← key m (-t) a' (by linarith), sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  · rw [← key (-m) t (by linarith) b', show -m - t = -(m + t) by ring, show -m + t = -(m - t) by ring,
      abs_neg, abs_neg, add_comm]
  · rw [← key (-m) (-t) (by linarith) (by linarith), show -m - -t = -(m - t) by ring,
      show -m + -t = -(m + t) by ring, abs_neg, abs_neg]

/-- the cost of the joint between the pieces `j` and `j+1` -/
noncomputable def cost (j : ℤ) : ℝ := max (|(Mj P (j+1) : ℝ) - Mj P j| / 4) (|(sj P (j+1) : ℝ)| / 2)

theorem bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) {e1 e2 v : E3} (Fr : Frame e1 e2 v) (L : Link)
    (hK : HasType L (fun _ : Fin 1 => ((2 * NN P : ℕ) : ℝ)) fun _ => (front P 0).curve e1 e2 v) :
    (L.arcIndex : ℝ) ≤ ∑ j ∈ Finset.range (NN P), cost P j := by
  have one : ∀ i : ℕ, (L.arcIndex : ℝ) ≤ (1/2) * ∑ j ∈ Finset.range (NN P),
      (|((front P i).kR (j+1) : ℝ) - (front P i).kR j| + |((front P i).kL (j+1) : ℝ) - (front P i).kL j|) :=
    fun i => (front P i).front_bound IE DP Fr L hK (sep P i)
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.range 4) => one i
  rw [Finset.sum_const, Finset.card_range, ← Finset.mul_sum, Finset.sum_comm] at s
  have each : ∀ j : ℕ, ∑ i ∈ Finset.range 4,
      (|((front P i).kR (j+1) : ℝ) - (front P i).kR j| + |((front P i).kL (j+1) : ℝ) - (front P i).kL j|)
      = 8 * cost P j := by
    intro j
    set A : ℤ := Hj P (j+1) with hA
    set t : ℤ := sj P (j+1) with ht
    have a1 : a P (j+1) 1 = ((A + t : ℤ) : ℝ) / 2 := by unfold a; rw [← hA, ← ht]; push_cast; ring
    have a0 : a P j 1 = (A : ℝ) / 2 := by rw [hA, Hj_next]; unfold a; push_cast; ring
    have R : ∀ i, ((front P i).kR j : ℝ) = (⌈cc i + ((Mj P j - 2 * A : ℤ) : ℝ) / 4⌉ : ℝ) := fun i => by
      show ((⌈cc i + (Mj P j : ℝ) / 4 - a P j 1⌉ : ℤ) : ℝ) = _
      rw [a0]; congr 2; push_cast; ring
    have R' : ∀ i, ((front P i).kR (j+1) : ℝ) = (⌈cc i + ((Mj P (j+1) - 2 * (A + t) : ℤ) : ℝ) / 4⌉ : ℝ) := fun i => by
      show ((⌈cc i + (Mj P (j+1) : ℝ) / 4 - a P (j+1) 1⌉ : ℤ) : ℝ) = _
      rw [a1]; congr 2; push_cast; ring
    have Lf : ∀ i, ((front P i).kL j : ℝ) = -(⌈cc i + ((Mj P j + 2 * A : ℤ) : ℝ) / 4⌉ : ℝ) := fun i => by
      show ((-⌈cc i + (Mj P j : ℝ) / 4 + a P j 1⌉ : ℤ) : ℝ) = _
      rw [a0, Int.cast_neg]; congr 3; push_cast; ring
    have Lf' : ∀ i, ((front P i).kL (j+1) : ℝ) = -(⌈cc i + ((Mj P (j+1) + 2 * (A + t) : ℤ) : ℝ) / 4⌉ : ℝ) := fun i => by
      show ((-⌈cc i + (Mj P (j+1) : ℝ) / 4 + a P (j+1) 1⌉ : ℤ) : ℝ) = _
      rw [a1, Int.cast_neg]; congr 3; push_cast; ring
    simp only [R, R', Lf, Lf', neg_sub_neg]
    rw [Finset.sum_add_distrib, quarter_sum,
      Finset.sum_congr rfl fun i _ => abs_sub_comm (⌈cc i + ((Mj P j + 2 * A : ℤ) : ℝ) / 4⌉ : ℝ) _, quarter_sum]
    have e1 : (((Mj P (j+1) - 2 * (A + t) : ℤ)) : ℝ) - ((Mj P j - 2 * A : ℤ) : ℝ)
        = ((Mj P (j+1) : ℝ) - Mj P j) - 2 * t := by push_cast; ring
    have e2 : (((Mj P (j+1) + 2 * (A + t) : ℤ)) : ℝ) - ((Mj P j + 2 * A : ℤ) : ℝ)
        = ((Mj P (j+1) : ℝ) - Mj P j) + 2 * t := by push_cast; ring
    rw [e1, e2, two_abs]
    unfold cost
    rw [← ht]
    have m : ∀ x y : ℝ, 2 * max x (2 * y) = 8 * max (x/4) (y/2) := fun x y => by
      rw [show (8:ℝ) = 2 * 4 by norm_num, mul_assoc, mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 4 by norm_num)]
      congr 2 <;> ring
    exact m _ _
  rw [Finset.sum_congr rfl fun j _ => each j, ← Finset.mul_sum, nsmul_eq_mul] at s
  push_cast at s
  linarith

end Sharp
end Lattice
