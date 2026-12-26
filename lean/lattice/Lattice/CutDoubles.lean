/- **The double points of the curve with all corners cut**: `Cut.Doubles`, hence `OpenCurve`.

For each of the four constants: the signs of the offsets are those of `CutChoose.lean`; their sizes are then moved a
little so that no three chords pass through one point; the turns at the ends are taken small against all distances. The
double points are then the crossing points of the chords. Two chords over one square belong to pieces whose levels
differ by at least 1. If they differ by 2 or more, the order is right. If by less, the two cells lie in one chain or
have no common side, and the direction of the two chords decides. -/
import Lattice.CutChoose

open Ropelength Real Set Topology

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cell_surj cc)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### No three chords through one point -/

section chords
variable (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100)

theorem pc_per (per : Function.Periodic o (N P)) {j k : ℤ} (h : (N P : ℤ) ∣ k - j) : pc P o k = pc P o j := by
  obtain ⟨q, hq⟩ := h
  have p : Function.Periodic (fun i => pc P o i) (N P : ℤ) := fun x => by
    funext β
    change pc P o (x + (N P:ℤ)) β = pc P o x β
    unfold pc; rw [shift_sub, Fp_per P o per, Dv_per P o per]
  have := p.int_mul q j
  simp only [Int.cast_id] at this
  rwa [show j + q * (N P:ℤ) = k by rw [mul_comm]; omega] at this

include small in
/-- two pieces whose chords have a common inner point have four different joints -/
theorem joints_apart (sep : Sepd P o) (per : Function.Periodic o (N P)) {j k : ℤ} (ne : ¬(N P : ℤ) ∣ k - j)
    (two : ¬(N P : ℤ) ∣ 2) {a b : ℝ} (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1)
    (e : pc P o j a = pc P o k b) : ¬(N P : ℤ) ∣ (k-1) - j ∧ ¬(N P : ℤ) ∣ k - (j-1) := by
  constructor
  · intro h
    have h' : (N P : ℤ) ∣ k - (j+1) := by rwa [show k - (j+1) = (k-1) - j by ring]
    rw [pc_per P o per h'] at e
    exact pc_next P o small sep two a1 b0 e
  · intro h
    have h' : (N P : ℤ) ∣ j - (k+1) := by
      rw [show j - (k+1) = -(k - (j-1)) by ring]; exact dvd_neg.2 h
    rw [pc_per P o per h'] at e
    exact pc_next P o small sep two b1 a0 e.symm

end chords

/-- no point lies on the inner parts of three chords -/
def TripleFree (o : ℤ → ℝ) : Prop := ∀ j k l : ℤ, ¬(N P : ℤ) ∣ k - j → ¬(N P : ℤ) ∣ l - j →
  ¬(N P : ℤ) ∣ l - k → ∀ a b c : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < c → c < 1 →
    pc P o j a = pc P o k b → pc P o j a = pc P o l c → False

theorem two_of_three {j k l : ℤ} (a : ¬(N P : ℤ) ∣ k - j) (b : ¬(N P : ℤ) ∣ l - j) (c : ¬(N P : ℤ) ∣ l - k) :
    ¬(N P : ℤ) ∣ 2 := by
  intro h
  have N0 : (0:ℤ) < N P := by exact_mod_cast N_pos P
  have le := Int.le_of_dvd (by norm_num) h
  have : (N P : ℤ) = 1 ∨ (N P : ℤ) = 2 := by omega
  rcases this with z | z <;> rw [z] at a b c <;> omega

/-- the residue of a joint -/
noncomputable def res (j : ℤ) : ℕ := (j % (N P:ℤ)).toNat

theorem res_dvd (j : ℤ) : (N P : ℤ) ∣ (res P j : ℤ) - j := by
  have N0 : (0:ℤ) < N P := by exact_mod_cast N_pos P
  have r0 := Int.emod_nonneg j N0.ne'
  refine ⟨-(j / (N P:ℤ)), ?_⟩
  have := Int.emod_add_mul_ediv j (N P)
  unfold res
  rw [Int.toNat_of_nonneg r0, mul_neg]
  omega

theorem res_lt (j : ℤ) : res P j < N P := idx_lt P j

theorem res_eq {j k : ℤ} (h : res P j = res P k) : (N P : ℤ) ∣ k - j := by
  have a := res_dvd P j
  have b := res_dvd P k
  rw [h] at a
  have := dvd_sub a b
  rwa [show (res P k : ℤ) - j - ((res P k : ℤ) - k) = k - j by ring] at this

/-- both joints of the piece `j` have residues below `m` -/
def Low (m : ℕ) (j : ℤ) : Prop := res P (j-1) < m ∧ res P j < m

/-- **One more free part.** The joint `m` is an end of the chord `l`; the other four joints of the chords `j, k`
and the other end of `l` are fixed. Then at most one value of the free part of the joint `m` puts the chord `l`
through the common point of `j` and `k`. -/
theorem bad_one (σm : ℤ) (t : ℕ → ℝ) (f : Free P t) (m : ℕ) {v v' : ℝ} (hv : 0 < v ∧ v < U P / 4)
    (hv' : 0 < v' ∧ v' < U P / 4) {j k l : ℤ} (lj : Low P m j) (lk : Low P m k)
    (ll : (res P (l-1) = m ∧ res P l < m) ∨ (res P l = m ∧ res P (l-1) < m))
    (kj : ¬(N P : ℤ) ∣ k - j) (lj' : ¬(N P : ℤ) ∣ l - j) (lk' : ¬(N P : ℤ) ∣ l - k)
    {a b c a' b' c' : ℝ} (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1) (c0 : 0 < c) (c1 : c < 1)
    (a0' : 0 < a') (a1' : a' < 1) (b0' : 0 < b') (b1' : b' < 1) (c0' : 0 < c') (c1' : c' < 1)
    (e1 : pc P (off P σm (Function.update t m v)) j a = pc P (off P σm (Function.update t m v)) k b)
    (e2 : pc P (off P σm (Function.update t m v)) j a = pc P (off P σm (Function.update t m v)) l c)
    (e1' : pc P (off P σm (Function.update t m v')) j a' = pc P (off P σm (Function.update t m v')) k b')
    (e2' : pc P (off P σm (Function.update t m v')) j a' = pc P (off P σm (Function.update t m v')) l c') :
    v = v' := by
  have free : ∀ w : ℝ, (0 < w ∧ w < U P / 4) → Free P (Function.update t m w) := fun w hw r => by
    rcases eq_or_ne r m with h | h
    · rw [h, Function.update_self]; exact hw
    · rw [Function.update_of_ne h]; exact f r
  set o := off P σm (Function.update t m v) with ho
  set o' := off P σm (Function.update t m v') with ho'
  have small : ∀ j, |o j| ≤ 1/100 := off_small P σm (free v hv)
  have small' : ∀ j, |o' j| ≤ 1/100 := off_small P σm (free v' hv')
  have sep : Sepd P o := off_sep P σm (free v hv)
  have per : Function.Periodic o (N P) := off_per P σm _
  -- the offsets that do not use the free part `m`
  have same : ∀ q : ℤ, res P q < m → o' q = o q := by
    intro q h
    have : (q % (N P:ℤ)).toNat ≠ m := by
      change res P q ≠ m; omega
    rw [ho, ho']; unfold off
    rw [Function.update_of_ne this, Function.update_of_ne this]
  have Fsame : ∀ q : ℤ, res P q < m → Fp P o' q = Fp P o q := fun q h => by unfold Fp; rw [same q h]
  have pcs : ∀ q : ℤ, Low P m q → pc P o' q = pc P o q := fun q h => by
    funext β; unfold pc Dv; rw [Fsame _ h.1, Fsame _ h.2]
  rw [pcs j lj, pcs k lk] at e1'
  rw [pcs j lj] at e2'
  have two := two_of_three P kj lj' lk'
  obtain ⟨x1, x2⟩ := joints_apart P o small sep per kj two a0 a1 b0 b1 e1
  have nz := pc_cr P o small sep a0 a1 b0 b1 (by rwa [sub_sub_sub_cancel_right]) x1 x2 kj e1
  -- the common point of `j` and `k` does not depend on the free part
  have aa : a = a' := by
    have E : Dv P o j * ((a - a' : ℝ) : ℂ) = Dv P o k * ((b - b' : ℝ) : ℂ) := by
      unfold pc at e1 e1'
      push_cast
      linear_combination e1 - e1'
    have r := congrArg Complex.re E
    have i := congrArg Complex.im E
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      add_zero, zero_add] at r i
    have : (a - a') * cr (Dv P o j) (Dv P o k) = 0 := by
      unfold cr; linear_combination (Dv P o k).im * r - (Dv P o k).re * i
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h nz
  subst aa
  set X := pc P o j a with hX
  have inX : Inside P (p P l) X := by rw [e2]; exact inside_pc P o small l c0 c1
  -- the two ends of the chord `l`
  by_contra ne
  have oq : ∀ q : ℤ, res P q = m → o' q - o q = (sgnj P σm q : ℝ) * (v' - v) := by
    intro q h
    have : (q % (N P:ℤ)).toNat = m := h
    rw [ho, ho']; unfold off
    rw [this, Function.update_self, Function.update_self]; ring
  have key : ∀ (q q' : ℤ) (s : Step), s.val < 4 → res P q = m → res P q' < m →
      (∀ w : ℤ → ℝ, Fp P w q = S P (p P l) + u s / 2 + (w q : ℂ) * tau s) →
      ∀ γ γ' : ℝ, 0 < γ → 0 < γ' →
      X = Fp P o q' + (Fp P o q - Fp P o q') * (γ:ℂ) →
      X = Fp P o q' + (Fp P o' q - Fp P o q') * (γ':ℂ) → False := by
    intro q q' s sh hq hq' Fq γ γ' γ0 γ'0 h1 h2
    have dF : Fp P o' q - Fp P o q = (((sgnj P σm q : ℝ) * (v' - v) : ℝ) : ℂ) * tau s := by
      rw [Fq o', Fq o, ← oq q hq]; push_cast; ring
    set δv : ℝ := (sgnj P σm q : ℝ) * (v' - v) with hδ
    have δ0 : δv ≠ 0 := by
      refine mul_ne_zero ?_ (sub_ne_zero.2 (Ne.symm ne))
      rcases sgnj_cases P σm q with h | h <;> rw [h] <;> norm_num
    -- `X - A` is along the side
    have along : (X - Fp P o q') * (((γ - γ' : ℝ)) : ℂ) = (((γ * γ' * δv : ℝ)) : ℂ) * tau s := by
      push_cast
      linear_combination (γ:ℂ) * h2 - (γ':ℂ) * h1 + (γ:ℂ) * (γ':ℂ) * dF
    have gg : γ - γ' ≠ 0 := by
      intro h
      rw [h] at along
      simp only [Complex.ofReal_zero, mul_zero] at along
      have tne : tau s ≠ 0 := fun k => by
        have := norm_tau s
        rw [k, norm_zero] at this; norm_num at this
      rcases mul_eq_zero.1 along.symm with z | z
      · rw [Complex.ofReal_eq_zero] at z
        exact mul_ne_zero (mul_ne_zero γ0.ne' γ'0.ne') δ0 z
      · exact tne z
    set r : ℝ := γ * γ' * δv / (γ - γ') with hr
    have XA : X - Fp P o q' = (r:ℂ) * tau s := by
      have ggc : (γ:ℂ) - (γ':ℂ) ≠ 0 := by exact_mod_cast gg
      rw [hr]; push_cast
      rw [div_mul_eq_mul_div, eq_div_iff ggc]
      push_cast at along
      linear_combination along
    have XF : X - Fp P o q = ((r * (1 - 1/γ) : ℝ) : ℂ) * tau s := by
      have γc : (γ:ℂ) ≠ 0 := by exact_mod_cast γ0.ne'
      have BA : Fp P o q - Fp P o q' = (X - Fp P o q') * (1/(γ:ℂ)) := by
        rw [h1]; field_simp; ring
      have : X - Fp P o q = (X - Fp P o q') - (Fp P o q - Fp P o q') := by ring
      rw [this, BA, XA]; push_cast; ring
    have face : dt (X - S P (p P l)) (u s) = 1/2 := by
      have e : X - S P (p P l) = (X - Fp P o q) + (u s / 2 + (o q : ℂ) * tau s) := by
        rw [Fq o]; ring
      rw [e, XF, dot_add_left, dot_real_mul', dot_tau_self sh, mul_zero, zero_add]
      exact (side_dot sh sh (small q)).1 rfl
    have := inX s sh
    linarith
  rcases ll with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the free joint is the start of the chord
    have r1 : (1:ℝ) - c ≠ 0 := by linarith
    refine key (l-1) l (cin P (p P l)) (cin_hor P _) h1 h2 (fun w => Fp_start P w l) (1-c) (1-c')
      (by linarith) (by linarith) ?_ ?_
    · rw [e2]; unfold pc Dv; push_cast; ring
    · rw [e2']; unfold pc Dv
      rw [Fsame l h2]; push_cast; ring
  · refine key l (l-1) (cout P (p P l)) (cout_hor P _) h1 h2 (fun w => Fp_end P w l) c c' c0 c0' ?_ ?_
    · rw [e2]; rfl
    · rw [e2']; unfold pc Dv
      rw [Fsame (l-1) h2]

/-- the free parts can be chosen so that no three chords pass through one point -/
theorem exists_free (σm : ℤ) : ∃ t : ℕ → ℝ, Free P t ∧ TripleFree P (off P σm t) := by
  have U0 := U_pos P
  have step : ∀ m : ℕ, ∃ t : ℕ → ℝ, Free P t ∧ ∀ j k l : ℤ, Low P m j → Low P m k → Low P m l →
      ¬(N P : ℤ) ∣ k - j → ¬(N P : ℤ) ∣ l - j → ¬(N P : ℤ) ∣ l - k → ∀ a b c : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
      0 < c → c < 1 → pc P (off P σm t) j a = pc P (off P σm t) k b →
        pc P (off P σm t) j a = pc P (off P σm t) l c → False := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => U P / 8, fun _ => ⟨by linarith, by linarith⟩, fun j k l lj => ?_⟩
      exact absurd lj.1 (Nat.not_lt_zero _)
    | succ m ih =>
      obtain ⟨t, f, T⟩ := ih
      -- the values that are bad for one choice of the three pieces
      let Bad : ℕ × ℕ × ℕ → Set ℝ := fun q => {v | (0 < v ∧ v < U P / 4) ∧ ∃ j k l : ℤ,
        res P j = q.1 ∧ res P k = q.2.1 ∧ res P l = q.2.2 ∧ Low P m j ∧ Low P m k ∧
        ((res P (l-1) = m ∧ res P l < m) ∨ (res P l = m ∧ res P (l-1) < m)) ∧
        ¬(N P : ℤ) ∣ k - j ∧ ¬(N P : ℤ) ∣ l - j ∧ ¬(N P : ℤ) ∣ l - k ∧ ∃ a b c : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
          0 < c ∧ c < 1 ∧
          pc P (off P σm (Function.update t m v)) j a = pc P (off P σm (Function.update t m v)) k b ∧
          pc P (off P σm (Function.update t m v)) j a = pc P (off P σm (Function.update t m v)) l c}
      have sub : ∀ q, (Bad q).Subsingleton := by
        rintro q v ⟨hv, j, k, l, rj, rk, rl, lj, lk, ll, kj, lj', lk', a, b, c, a0, a1, b0, b1, c0, c1, e1, e2⟩
          v' ⟨hv', j', k', l', rj', rk', rl', -, -, -, -, -, -, a', b', c', a0', a1', b0', b1', c0', c1', e1', e2'⟩
        -- the same pieces up to a period
        have per : Function.Periodic (off P σm (Function.update t m v')) (N P) := off_per P σm _
        rw [pc_per P _ per (res_eq P (rj.trans rj'.symm)), pc_per P _ per (res_eq P (rk.trans rk'.symm))] at e1'
        rw [pc_per P _ per (res_eq P (rj.trans rj'.symm)), pc_per P _ per (res_eq P (rl.trans rl'.symm))] at e2'
        exact bad_one P σm t f m hv hv' lj lk ll kj lj' lk' a0 a1 b0 b1 c0 c1 a0' a1' b0' b1' c0' c1'
          e1 e2 e1' e2'
      have fin : (⋃ q ∈ (Finset.range (N P)) ×ˢ (Finset.range (N P)) ×ˢ (Finset.range (N P)), Bad q).Finite :=
        Set.Finite.biUnion (Finset.finite_toSet _) fun q _ => (sub q).finite
      obtain ⟨v, hv, nb⟩ := ((Set.Ioo_infinite (show (0:ℝ) < U P / 4 by linarith)).diff fin).nonempty
      have f' : Free P (Function.update t m v) := fun r => by
        rcases eq_or_ne r m with h | h
        · rw [h, Function.update_self]; exact hv
        · rw [Function.update_of_ne h]; exact f r
      refine ⟨_, f', fun j k l lj lk ll kj lj' lk' a b c a0 a1 b0 b1 c0 c1 e1 e2 => ?_⟩
      set o := off P σm (Function.update t m v) with ho
      have small : ∀ j, |o j| ≤ 1/100 := off_small P σm f'
      have sep : Sepd P o := off_sep P σm f'
      have per : Function.Periodic o (N P) := off_per P σm _
      have two := two_of_three P kj lj' lk'
      -- which pieces use the joint `m`
      have new : ∀ j k l : ℤ, Low P m j → Low P m k → Low P (m+1) l → ¬Low P m l → ¬(N P : ℤ) ∣ k - j →
          ¬(N P : ℤ) ∣ l - j → ¬(N P : ℤ) ∣ l - k → ∀ a b c : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < c → c < 1 →
          pc P o j a = pc P o k b → pc P o j a = pc P o l c → False := by
        intro j k l lj lk ll nl kj lj' lk' a b c a0 a1 b0 b1 c0 c1 e1 e2
        have ends : (res P (l-1) = m ∧ res P l < m) ∨ (res P l = m ∧ res P (l-1) < m) := by
          have ne : res P (l-1) ≠ res P l := fun h => by
            have := res_eq P h
            rw [sub_sub_cancel] at this
            exact not_one P o small this
          unfold Low at ll nl
          omega
        refine nb (Set.mem_biUnion (x := (res P j, res P k, res P l)) ?_ ?_)
        · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (res_lt P _),
            Finset.mem_product.2 ⟨Finset.mem_range.2 (res_lt P _), Finset.mem_range.2 (res_lt P _)⟩⟩
        · exact ⟨hv, j, k, l, rfl, rfl, rfl, lj, lk, ends, kj, lj', lk', a, b, c, a0, a1, b0, b1, c0, c1, e1, e2⟩
      -- the triples without the joint `m` are already good
      have old : ∀ j k l : ℤ, Low P m j → Low P m k → Low P m l → ¬(N P : ℤ) ∣ k - j →
          ¬(N P : ℤ) ∣ l - j → ¬(N P : ℤ) ∣ l - k → ∀ a b c : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < c → c < 1 →
          pc P o j a = pc P o k b → pc P o j a = pc P o l c → False := by
        intro j k l lj lk ll kj lj' lk' a b c a0 a1 b0 b1 c0 c1 e1 e2
        have pcs : ∀ q : ℤ, Low P m q → pc P o q = pc P (off P σm t) q := by
          intro q h
          have F : ∀ r : ℤ, res P r < m → Fp P o r = Fp P (off P σm t) r := by
            intro r hr
            have : (r % (N P:ℤ)).toNat ≠ m := by change res P r ≠ m; omega
            unfold Fp; rw [ho]; unfold off; rw [Function.update_of_ne this]
          funext β; unfold pc Dv; rw [F _ h.1, F _ h.2]
        rw [pcs j lj, pcs k lk] at e1
        rw [pcs j lj, pcs l ll] at e2
        exact T j k l lj lk ll kj lj' lk' a b c a0 a1 b0 b1 c0 c1 e1 e2
      -- two chords with a common inner point do not both use the joint `m`
      have apart : ∀ j k : ℤ, ¬(N P : ℤ) ∣ k - j → ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
          pc P o j a = pc P o k b → Low P (m+1) j → Low P (m+1) k → Low P m j ∨ Low P m k := by
        intro j k kj a b a0 a1 b0 b1 e lj lk
        obtain ⟨x1, x2⟩ := joints_apart P o small sep per kj two a0 a1 b0 b1 e
        have d : ∀ q q' : ℤ, ¬(N P : ℤ) ∣ q' - q → res P q ≠ res P q' := fun q q' h c => h (res_eq P c)
        have h1 := d (j-1) (k-1) (by rwa [sub_sub_sub_cancel_right])
        have h2 := d (j-1) k x2
        have h3 := d j (k-1) x1
        have h4 := d j k kj
        unfold Low at lj lk ⊢
        omega
      have up : ∀ q : ℤ, Low P m q → Low P (m+1) q := fun q h => ⟨by have := h.1; omega, by have := h.2; omega⟩
      have nd : ∀ q q' : ℤ, ¬(N P : ℤ) ∣ q' - q → ¬(N P : ℤ) ∣ q - q' := fun q q' h c =>
        h (by rw [← neg_sub]; exact c.neg_right)
      have ek : pc P o k b = pc P o l c := e1.symm.trans e2
      by_cases xj : Low P m j
      · by_cases xk : Low P m k
        · by_cases xl : Low P m l
          · exact old j k l xj xk xl kj lj' lk' a b c a0 a1 b0 b1 c0 c1 e1 e2
          · exact new j k l xj xk ll xl kj lj' lk' a b c a0 a1 b0 b1 c0 c1 e1 e2
        · have xl : Low P m l := (apart k l lk' b c b0 b1 c0 c1 ek lk ll).resolve_left xk
          exact new j l k xj xl lk xk lj' kj (nd _ _ lk') a c b a0 a1 c0 c1 b0 b1 e2 e1
      · have xk : Low P m k := (apart j k kj a b a0 a1 b0 b1 e1 lj lk).resolve_left xj
        have xl : Low P m l := (apart j l lj' a c a0 a1 c0 c1 e2 lj ll).resolve_left xj
        exact new k l j xk xl lj xj lk' (nd _ _ kj) (nd _ _ lj') b c a b0 b1 c0 c1 a0 a1 ek e1.symm
  obtain ⟨t, f, T⟩ := step (N P)
  refine ⟨t, f, fun j k l kj lj lk a b c a0 a1 b0 b1 c0 c1 e1 e2 => ?_⟩
  have low : ∀ q : ℤ, Low P (N P) q := fun q => ⟨res_lt P _, res_lt P _⟩
  exact T j k l (low _) (low _) (low _) kj lj lk a b c a0 a1 b0 b1 c0 c1 e1 e2

/-! ### The turns at the ends are small -/

theorem exists_clear (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100) (sep : Sepd P o)
    (per : Function.Periodic o (N P)) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/200 ∧ Clear P o δ := by
  have one : ∀ m k : ℕ, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ β : ℝ, 0 ≤ β → β ≤ 1 → ‖Fp P o m - pc P o k β‖ ≤ 8 * δ →
      (N P : ℤ) ∣ (m:ℤ) - ((k:ℤ)-1) ∨ (N P : ℤ) ∣ (m:ℤ) - k := by
    intro m k
    by_cases h : (N P : ℤ) ∣ (m:ℤ) - ((k:ℤ)-1) ∨ (N P : ℤ) ∣ (m:ℤ) - k
    · exact Filter.Eventually.of_forall fun _ _ _ _ _ => h
    have cont : Continuous fun β : ℝ => ‖Fp P o m - pc P o k β‖ := by
      unfold pc; fun_prop
    obtain ⟨b, bm, hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
      (nonempty_Icc.2 zero_le_one) cont.continuousOn
    have pos : 0 < ‖Fp P o m - pc P o k b‖ := by
      refine norm_pos_iff.2 fun z => h ?_
      exact seg_face P o small sep bm.1 bm.2 (sub_eq_zero.1 z).symm
    have : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < ‖Fp P o m - pc P o k b‖ / 8 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [this] with δ hδ β β0 β1 le
    have := isMinOn_iff.1 hb β ⟨β0, β1⟩
    linarith
  have all : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/200 ∧ ∀ m ∈ Finset.range (N P), ∀ k ∈ Finset.range (N P),
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 → ‖Fp P o (m:ℕ) - pc P o (k:ℕ) β‖ ≤ 8 * δ →
        (N P : ℤ) ∣ (m:ℤ) - ((k:ℤ)-1) ∨ (N P : ℤ) ∣ (m:ℤ) - k := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
    have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 1/200 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/200))
    exact h1.and (h2.and ((Finset.eventually_all _).2 fun m _ => (Finset.eventually_all _).2 fun k _ => one m k))
  obtain ⟨δ, d0, d1, h⟩ := all.exists
  refine ⟨δ, d0, d1, fun m k β β0 β1 le => ?_⟩
  have rm := res_dvd P m
  have rk := res_dvd P k
  have Fm : Fp P o (res P m) = Fp P o m := by
    obtain ⟨q, hq⟩ := rm
    have p : Function.Periodic (Fp P o) (N P : ℤ) := Fp_per P o per
    have := p.int_mul q m
    simp only [Int.cast_id] at this
    rwa [show m + q * (N P:ℤ) = res P m by rw [mul_comm]; omega] at this
  rw [← Fm, ← pc_per P o per rk] at le
  have := h (res P m) (Finset.mem_range.2 (res_lt P m)) (res P k) (Finset.mem_range.2 (res_lt P k)) β β0 β1 le
  rcases this with c | c
  · left
    have := dvd_add (dvd_sub c rm) rk
    rwa [show (res P m : ℤ) - ((res P k:ℤ)-1) - ((res P m:ℤ) - m) + ((res P k:ℤ) - k) = m - (k-1) by ring] at this
  · right
    have := dvd_add (dvd_sub c rm) rk
    rwa [show (res P m : ℤ) - (res P k:ℤ) - ((res P m:ℤ) - m) + ((res P k:ℤ) - k) = m - k by ring] at this

/-! ### The nominal heights are those of the chains -/

/-- four times the height of the piece of a cell, in the structure `σ`, for the constant number `m` -/
def Hn (σ m : ℤ) (c : P.Cell') : ℤ := P.M c + m + (σ * P.dirq c - P.M c - m) % 4

theorem Wn_iff (σ m : ℤ) (y : P.State) : Wn P σ m y ↔ Hn P σ m y.2.1 ≤ Hn P σ m y.1 := Iff.rfl

theorem wrong_cell (σ m : ℤ) (x : P.State) :
    WrongInt σ m (2 * P.zin x.1 + (P.mcell x).ds) (2 * P.tin x.2.2 x.2.1 + (P.mcell x).dt)
      (qdir (P.w x.1.1) (P.mcell x).hs) (qdir (P.pt x.2.2 x.2.1) (P.mcell x).ht) ↔ Wn P σ m x := by
  have ms : 2 * P.zin x.1 + P.del x.1 = P.M x.1 := by unfold Polygon.M Polygon.del; ring
  have mt : 2 * P.tin x.2.2 x.2.1 + P.tdel x.2.2 x.2.1 = P.M x.2.1 := by
    unfold Polygon.tin Polygon.tdel Polygon.M Polygon.del
    split <;> ring
  have q : (qdir (P.pt x.2.2 x.2.1) (P.fo x.2.2 x.2.1) : ℤ) % 4 = (P.dirq x.2.1 : ℤ) % 4 := by
    have d : P.dirq x.2.1 = qdir (P.fin x.2.1).opp (P.fout x.2.1) := by
      unfold Polygon.fin; rw [Step.opp_opp]; rfl
    have key : ∀ e h : Step, e.val < 4 → h.val < 4 → (qdir h.opp e : ℤ) % 4 = (qdir e.opp h : ℤ) % 4 := by decide
    rw [d]
    unfold Polygon.pt Polygon.fi Polygon.fo
    cases x.2.2
    · simp only [Bool.false_eq_true, if_false]
      exact key _ _ (P.hor_fin _) (P.hor_fout _)
    · simp only [if_true]
  change WrongInt σ m (2 * P.zin x.1 + P.del x.1) (2 * P.tin x.2.2 x.2.1 + P.tdel x.2.2 x.2.1)
    (P.dirq x.1) (qdir (P.pt x.2.2 x.2.1) (P.fo x.2.2 x.2.1)) ↔ _
  unfold Wn WrongInt
  rw [ms, mt]
  have : (σ * (qdir (P.pt x.2.2 x.2.1) (P.fo x.2.2 x.2.1) : ℤ) - P.M x.2.1 - m) % 4
      = (σ * (P.dirq x.2.1 : ℤ) - P.M x.2.1 - m) % 4 := by
    have h : Int.ModEq 4 (qdir (P.pt x.2.2 x.2.1) (P.fo x.2.2 x.2.1) : ℤ) (P.dirq x.2.1 : ℤ) := q
    exact ((h.mul_left σ).sub_right _).sub_right _
  rw [this]

theorem wrong_chain (σ m : ℤ) (k : ℕ) : ∀ x : P.State,
    WrongAllInt σ m (P.zin x.1) (P.tin x.2.2 x.2.1) (P.w x.1.1) (P.pt x.2.2 x.2.1)
      ((List.range k).map fun i => P.mcell (P.st x i)) ↔ ∀ i < k, Wn P σ m (P.st x i) := by
  induction k with
  | zero => intro x; simp [WrongAllInt]
  | succ k ih =>
    intro x
    have s1 : P.zin x.1 + (P.mcell x).ds = P.zin (P.shift x).1 := by
      change P.zin x.1 + P.del x.1 = P.zin (P.next x.1)
      rw [P.zin_next]; unfold Polygon.del; ring
    have t1 : P.tin x.2.2 x.2.1 + (P.mcell x).dt = P.tin (P.shift x).2.2 (P.shift x).2.1 := by
      change P.tin x.2.2 x.2.1 + P.tdel x.2.2 x.2.1 = P.tin x.2.2 (P.tstep x.2.2 x.2.1)
      cases x.2.2
      · simp only [Polygon.tin, Polygon.tdel, Bool.false_eq_true, if_false, P.tstep_false, P.zout_prev]
        unfold Polygon.del; ring
      · simp only [Polygon.tin, Polygon.tdel, if_true, P.tstep_true, P.zin_next]
        unfold Polygon.del; ring
    have w1 : (P.mcell x).hs = P.w (P.shift x).1.1 := rfl
    have p1 : (P.mcell x).ht = P.pt (P.shift x).2.2 (P.shift x).2.1 := by
      change P.fo x.2.2 x.2.1 = (P.fi x.2.2 (P.tstep x.2.2 x.2.1)).opp
      rw [P.fi_tstep, Step.opp_opp]
    rw [P.range_map_st]
    unfold WrongAllInt
    have wc := wrong_cell P σ m x
    rw [w1, p1] at wc
    rw [s1, t1, p1, w1, ih (P.shift x), wc]
    constructor
    · rintro ⟨a, b⟩ i hi
      cases i with
      | zero => exact a
      | succ i => rw [P.st_succ]; exact b i (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun i hi => by rw [← P.st_succ]; exact h _ (by omega)⟩

theorem bad_iff (σ : Bool) (m : ℤ) (x : P.State) : m ∈ (P.toChain x).badPhases σ ↔
    m ∈ Finset.Icc (1:ℤ) 4 ∧ ∀ i < P.size x, Wn P (if σ then 1 else -1) m (P.st x i) := by
  classical
  unfold Chain.badPhases
  rw [Finset.mem_filter]
  exact and_congr_right fun _ => wrong_chain P _ m (P.size x) x

/-! ### The chords of one cell of a chain -/

section chain
variable (o : ℤ → ℝ) (small : ∀ j, |o j| ≤ 1/100)

/-- three points on three different sides of the square are seen in the order of the sides -/
theorem tri {a b c : Step} (ha : a.val < 4) (hb : b.val < 4) (hc : c.val < 4) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) {r s t : ℝ} (hr : |r| ≤ 1/100) (hs : |s| ≤ 1/100) (ht : |t| ≤ 1/100) (z : ℂ) :
    0 < (tz a b c : ℝ) * cr ((z + u b / 2 + (s:ℂ) * tau b) - (z + u a / 2 + (r:ℂ) * tau a))
      ((z + u c / 2 + (t:ℂ) * tau c) - (z + u a / 2 + (r:ℂ) * tau a)) := by
  set N2 := (u b - u a) / 2 with hN2
  set N3 := (u c - u a) / 2 with hN3
  set e2 := (s:ℂ) * tau b - (r:ℂ) * tau a with he2
  set e3 := (t:ℂ) * tau c - (r:ℂ) * tau a with he3
  have e : cr ((z + u b / 2 + (s:ℂ) * tau b) - (z + u a / 2 + (r:ℂ) * tau a))
      ((z + u c / 2 + (t:ℂ) * tau c) - (z + u a / 2 + (r:ℂ) * tau a))
      = cr N2 N3 + cr N2 e3 + cr e2 N3 + cr e2 e3 := by
    have h1 : (z + u b / 2 + (s:ℂ) * tau b) - (z + u a / 2 + (r:ℂ) * tau a) = N2 + e2 := by
      rw [hN2, he2]; ring
    have h2 : (z + u c / 2 + (t:ℂ) * tau c) - (z + u a / 2 + (r:ℂ) * tau a) = N3 + e3 := by
      rw [hN3, he3]; ring
    rw [h1, h2]; unfold cr; simp only [Complex.add_re, Complex.add_im]; ring
  have nom : cr N2 N3 = (tz a b c : ℝ) / 4 := by
    rw [hN2, hN3]; unfold cr u tz
    simp [Complex.div_re, Complex.div_im, Complex.normSq]
    ring
  have le : ∀ x y : ℂ, |cr x y| ≤ ‖x‖ * ‖y‖ := by
    intro x y
    have : cr x y = dt (x * Complex.I) y := by unfold cr dt; simp; ring
    rw [this]
    refine (dot_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one]
  have n2 : ‖N2‖ ≤ 1 := (axis_facts a b ha hb ab).2
  have n3 : ‖N3‖ ≤ 1 := (axis_facts a c ha hc ac).2
  have small_e : ∀ (x y : ℝ) (p q : Step), |x| ≤ 1/100 → |y| ≤ 1/100 → ‖(x:ℂ) * tau p - (y:ℂ) * tau q‖ ≤ 1/50 := by
    intro x y p q hx hy
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_tau, norm_tau, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have m2 := small_e s r b a hs hr
  have m3 := small_e t r c a ht hr
  rw [← he2] at m2
  rw [← he3] at m3
  have a1 := (le N2 e3).trans (mul_le_mul n2 m3 (norm_nonneg _) zero_le_one)
  have a2 := (le e2 N3).trans (mul_le_mul m2 n3 (norm_nonneg _) (by norm_num))
  have a3 := (le e2 e3).trans (mul_le_mul m2 m3 (norm_nonneg _) (by norm_num))
  rw [e, nom]
  have x1 := abs_le.1 a1
  have x2 := abs_le.1 a2
  have x3 := abs_le.1 a3
  rcases tz_cases a b c ha hb hc ab ac bc with h | h <;> rw [h] <;> push_cast <;> nlinarith [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2]

theorem cr_tau {s : Step} (h : s.val < 4) (D : ℂ) : cr D (tau s) = (chi s : ℝ) * dt D (u s) := by
  obtain ⟨a, b, c, d⟩ := u_vals
  obtain ⟨e, f, g, k⟩ := tau_vals
  have h0 : chi 0 = 1 ∧ chi 1 = -1 ∧ chi 2 = -1 ∧ chi 3 = 1 := by decide
  obtain ⟨c0, c1, c2, c3⟩ := h0
  rcases hor_cases s h with r | r | r | r <;> subst r <;> unfold cr dt
  · rw [e, a, c0]; simp
  · rw [f, b, c1]; simp
  · rw [g, c, c2]; simp
  · rw [k, d, c3]; simp

include small in
/-- the chord leaves its square through the side of exit, and comes in through the side of entry -/
theorem D_side (j : ℤ) : 1/4 ≤ dt (Dv P o j) (u (cout P (p P j))) ∧ dt (Dv P o j) (u (cin P (p P j))) ≤ -(1/4) := by
  have eh : (cin P (p P j)).val < 4 := cin_hor P _
  have sh : (cout P (p P j)).val < 4 := cout_hor P _
  have es : cin P (p P j) ≠ cout P (p P j) := piece_dirs P j
  have near := Dv_near P o small j
  have split : ∀ v : Step, v.val < 4 → |dt (Dv P o j) (u v)
      - (dt (u (cout P (p P j))) (u v) - dt (u (cin P (p P j))) (u v)) / 2| ≤ 1/50 := by
    intro v vh
    have h : (u (cout P (p P j)) - u (cin P (p P j))) / 2
        = (u (cout P (p P j)) - u (cin P (p P j))) * ((1/2 : ℝ) : ℂ) := by push_cast; ring
    have e : dt (Dv P o j) (u v) - (dt (u (cout P (p P j))) (u v) - dt (u (cin P (p P j))) (u v)) / 2
        = dt (Dv P o j - (u (cout P (p P j)) - u (cin P (p P j))) / 2) (u v) := by
      rw [dot_sub_left (Dv P o j), h, dot_real_mul, dot_sub_left]; ring
    rw [e]
    refine (dot_le _ _).trans ?_
    rw [norm_u vh, mul_one]; exact near
  have neg : ∀ x y : Step, x.val < 4 → y.val < 4 → x ≠ y → dt (u x) (u y) ≤ 0 := by
    intro x y hx hy ne
    rcases dot_u_ne hx hy ne.symm with h | h <;> rw [h] <;> norm_num
  constructor
  · have a := abs_le.1 (split _ sh)
    have b := dot_u_self sh
    have c := neg _ _ eh sh es
    linarith [a.1]
  · have a := abs_le.1 (split _ eh)
    have b := dot_u_self eh
    have c := neg _ _ sh eh es.symm
    linarith [a.2]

/-- the two points of the upper chord, in the direction of the chain -/
noncomputable def Cin (y : P.State) : ℂ := Fp P o (if y.2.2 then pj P y.2.1 - 1 else pj P y.2.1)
noncomputable def Eout (y : P.State) : ℂ := Fp P o (if y.2.2 then pj P y.2.1 else pj P y.2.1 - 1)
/-- on which side of the lower chord the two points are -/
noncomputable def lin (y : P.State) : ℝ := cr (Dv P o (pj P y.1)) (Cin P o y - Fp P o (pj P y.1 - 1))
noncomputable def lout (y : P.State) : ℝ := cr (Dv P o (pj P y.1)) (Eout P o y - Fp P o (pj P y.1 - 1))

theorem site_pair {y : P.State} (h : P.IsAbove y) : S P (p P (pj P y.2.1)) = S P (p P (pj P y.1)) := by
  obtain ⟨nc, nd⟩ := above_nr P h
  unfold S site
  rw [pj_spec P nc, pj_spec P nd, h.1]

include small in
theorem sides_of (m : ℤ) {t : ℕ → ℝ} (f : Free P t) (eo : o = off P m t) {x : P.State} (s : P.Start x) {k : ℕ}
    (hk : k < P.size x) : 0 < (lam P m x k : ℝ) * lin P o (P.st x k)
      ∧ 0 < (lam P m x (k+1) : ℝ) * lout P o (P.st x k) := by
  set y := P.st x k with hy
  have G : P.Good y := P.good_of_lt s hk
  have ab : P.IsAbove y := G.1
  have ch := chainOf_eq P s hk
  rw [← hy] at ch
  obtain ⟨nc, nd⟩ := above_nr P ab
  have hc := pj_spec P nc
  have hd := pj_spec P nd
  have ci : cin P (p P (pj P y.1)) = P.fin y.1 := by unfold cin; rw [hc]
  have co : cout P (p P (pj P y.1)) = P.fout y.1 := by unfold cout; rw [hc]
  have ci' : cin P (p P (pj P y.2.1)) = P.fin y.2.1 := by unfold cin; rw [hd]
  have co' : cout P (p P (pj P y.2.1)) = P.fout y.2.1 := by unfold cout; rw [hd]
  have ε : y.2.2 = x.2.2 := by rw [hy]; exact P.eps_st x k
  have SS := site_pair P ab
  have Ds := D_side P o small (pj P y.1)
  rw [ci, co] at Ds
  -- the points of the upper chord on their sides
  have Cs : Cin P o y = S P (p P (pj P y.1)) + u (P.fi y.2.2 y.2.1) / 2
      + (o (if y.2.2 then pj P y.2.1 - 1 else pj P y.2.1) : ℂ) * tau (P.fi y.2.2 y.2.1) := by
    unfold Cin Polygon.fi
    cases y.2.2
    · simp only [Bool.false_eq_true, if_false]; rw [Fp_end P o, co', SS]
    · simp only [if_true]; rw [Fp_start P o, ci', SS]
  have Es : Eout P o y = S P (p P (pj P y.1)) + u (P.fo y.2.2 y.2.1) / 2
      + (o (if y.2.2 then pj P y.2.1 else pj P y.2.1 - 1) : ℂ) * tau (P.fo y.2.2 y.2.1) := by
    unfold Eout Polygon.fo
    cases y.2.2
    · simp only [Bool.false_eq_true, if_false]; rw [Fp_start P o, ci', SS]
    · simp only [if_true]; rw [Fp_end P o, co', SS]
  have As : Fp P o (pj P y.1 - 1) = S P (p P (pj P y.1)) + u (P.fin y.1) / 2
      + (o (pj P y.1 - 1) : ℂ) * tau (P.fin y.1) := by rw [Fp_start P o, ci]
  have Bs : Fp P o (pj P y.1) = S P (p P (pj P y.1)) + u (P.fout y.1) / 2
      + (o (pj P y.1) : ℂ) * tau (P.fout y.1) := by rw [Fp_end P o, co]
  have fih : (P.fi y.2.2 y.2.1).val < 4 := by
    unfold Polygon.fi; split
    · exact P.hor_fin _
    · exact P.hor_fout _
  have foh : (P.fo y.2.2 y.2.1).val < 4 := by
    unfold Polygon.fo; split
    · exact P.hor_fout _
    · exact P.hor_fin _
  have fifo : P.fi y.2.2 y.2.1 ≠ P.fo y.2.2 y.2.1 := by
    have := (P.faces_ne ab).1
    unfold Polygon.fi Polygon.fo
    cases y.2.2
    · simpa using Ne.symm this
    · simpa using this
  have nec : P.fin y.1 ≠ P.fout y.1 := (P.faces_ne ab).2
  -- the difference of two face points of one face
  have diff : ∀ (J K : ℤ) (sd : Step), mid P (p P J) = S P (p P (pj P y.1)) + u sd / 2 →
      mid P (p P K) = S P (p P (pj P y.1)) + u sd / 2 → tau (cout P (p P J)) = tau sd →
      Fp P o K - Fp P o J = ((o K - o J : ℝ) : ℂ) * tau sd := by
    intro J K sd mJ mK tJ
    have tK : tau (cout P (p P K)) = tau sd := by
      rw [← tau_face P (mJ.trans mK.symm), tJ]
    unfold Fp
    rw [mJ, mK, tJ, tK]; push_cast; ring
  have kk : ∀ z : ℤ, z = 1 ∨ z = -1 → (z:ℝ) * z = 1 := fun z h => by
    rcases h with h | h <;> rw [h] <;> norm_num
  constructor
  · by_cases b : P.Behind y
    · have I : Inc P y false := ⟨ab, by simpa using b⟩
      have F := face_data P I
      have ord := off_order P m f I
      rw [← eo] at ord
      have J : jJ P y false = pj P y.1 - 1 := by unfold jJ; simp
      have K : jK P y false = (if y.2.2 then pj P y.2.1 - 1 else pj P y.2.1) := by
        unfold jK; cases y.2.2 <;> simp
      have r : req P m y false = lam P m x k * -chi (P.fin y.1) := by
        unfold req; rw [ch]; simp
      have mJ := F.midJ
      have mK := F.midK
      have fsv : fs P y false = P.fin y.1 := by unfold fs; simp
      rw [J, fsv] at mJ
      rw [K, fsv] at mK
      have tJ : tau (cout P (p P (pj P y.1 - 1))) = tau (P.fin y.1) := by
        have : mid P (p P (pj P y.1 - 1)) = mid P (p P (pj P y.1 - 1)) := rfl
        have e := Fp_start P (fun _ => (1:ℝ)) (pj P y.1)
        unfold Fp at e
        rw [mJ, ci] at e
        have := add_left_cancel e
        simpa using this
      have d := diff _ _ _ mJ mK tJ
      rw [J, K, r] at ord
      unfold lin Cin
      rw [d, show ∀ (D : ℂ) (a : ℝ) (w : ℂ), cr D ((a:ℂ) * w) = a * cr D w from fun D a w => by
        unfold cr; simp; ring, cr_tau (P.hor_fin _)]
      push_cast at ord ⊢
      have := mul_pos_of_neg_of_neg (show dt (Dv P o (pj P y.1)) (u (P.fin y.1)) < 0 by linarith [Ds.2])
        (show -((o (if y.2.2 then pj P y.2.1 - 1 else pj P y.2.1) - o (pj P y.1 - 1))
          * ((lam P m x k : ℝ) * -(chi (P.fin y.1) : ℝ))) < 0 by
            push_cast at ord ⊢; linarith)
      nlinarith [this]
    · -- the start of the chain: the sides are those of the square
      have k0 : k = 0 := by
        by_contra ne
        have l := P.link_of_lt (x := x) (k := k-1) (by omega)
        have := (P.ahead_iff _).1 l.2.1
        rw [← P.shift_succ, show k - 1 + 1 = k by omega] at this
        exact b this
      have y0 : y = x := by rw [hy, k0]; rfl
      have a : P.Ahead y := G.2.resolve_right b
      have ne1 : P.fin y.1 ≠ P.fi y.2.2 y.2.1 := b
      have ne2 : P.fout y.1 ≠ P.fi y.2.2 y.2.1 := by
        intro e
        unfold Polygon.Ahead at a
        exact fifo (e.symm.trans a)
      have T := tri (a := P.fin y.1) (b := P.fout y.1) (c := P.fi y.2.2 y.2.1) (P.hor_fin _) (P.hor_fout _) fih
        nec ne1 ne2 (small (pj P y.1 - 1)) (small (pj P y.1))
        (small (if y.2.2 then pj P y.2.1 - 1 else pj P y.2.1)) (S P (p P (pj P y.1)))
      rw [← As, ← Bs, ← Cs] at T
      have val : lam P m x k = (tz (P.fin y.1) (P.fout y.1) (P.fi y.2.2 y.2.1)).sign := by
        rw [k0, lam_zero]; unfold s0
        rw [if_pos (by rw [← y0]; exact b), y0]
        rfl
      change 0 < _ * cr (Dv P o (pj P y.1)) (Cin P o y - Fp P o (pj P y.1 - 1))
      rw [val]
      have D : Dv P o (pj P y.1) = Fp P o (pj P y.1) - Fp P o (pj P y.1 - 1) := rfl
      rw [D]
      rcases tz_cases _ _ _ (P.hor_fin _) (P.hor_fout _) fih nec ne1 ne2 with h | h <;> rw [h] at T ⊢ <;>
        simp only [show (2:ℤ).sign = 1 from rfl, show (-2:ℤ).sign = -1 from rfl] <;> push_cast at T ⊢ <;> linarith
  · by_cases a : P.Ahead y
    · have I : Inc P y true := ⟨ab, by simpa using a⟩
      have F := face_data P I
      have ord := off_order P m f I
      rw [← eo] at ord
      have J : jJ P y true = pj P y.1 := by unfold jJ; simp
      have K : jK P y true = (if y.2.2 then pj P y.2.1 else pj P y.2.1 - 1) := by
        unfold jK; cases y.2.2 <;> simp
      have r : req P m y true = lam P m x (k+1) * chi (P.fout y.1) := by
        unfold req; rw [ch]; simp
      have mJ := F.midJ
      have mK := F.midK
      have fsv : fs P y true = P.fout y.1 := by unfold fs; simp
      rw [J, fsv] at mJ
      rw [K, fsv] at mK
      have d := diff _ _ _ mJ mK (by rw [co])
      rw [J, K, r] at ord
      unfold lout Eout
      have e : Fp P o (if y.2.2 then pj P y.2.1 else pj P y.2.1 - 1) - Fp P o (pj P y.1 - 1)
          = (Fp P o (if y.2.2 then pj P y.2.1 else pj P y.2.1 - 1) - Fp P o (pj P y.1)) + Dv P o (pj P y.1) := by
        unfold Dv; ring
      rw [e, d, show ∀ (D : ℂ) (a : ℝ) (w : ℂ), cr D ((a:ℂ) * w + D) = a * cr D w from fun D a w => by
        unfold cr; simp; ring, cr_tau (P.hor_fout _)]
      have := mul_pos (show 0 < dt (Dv P o (pj P y.1)) (u (P.fout y.1)) by linarith [Ds.1]) ord
      push_cast at this ⊢
      nlinarith [this]
    · have kl : k = P.size x - 1 := by
        by_contra ne
        have l := P.link_of_lt (x := x) (k := k) (by omega)
        exact a l.2.1
      have yl : y = lst P x := by rw [hy, kl]; rfl
      have b : P.Behind y := G.2.resolve_left a
      have ne1 : P.fin y.1 ≠ P.fo y.2.2 y.2.1 := by
        intro e
        unfold Polygon.Behind at b
        exact fifo (b.symm.trans e)
      have ne2 : P.fout y.1 ≠ P.fo y.2.2 y.2.1 := a
      have T := tri (a := P.fin y.1) (b := P.fout y.1) (c := P.fo y.2.2 y.2.1) (P.hor_fin _) (P.hor_fout _) foh
        nec ne1 ne2 (small (pj P y.1 - 1)) (small (pj P y.1))
        (small (if y.2.2 then pj P y.2.1 else pj P y.2.1 - 1)) (S P (p P (pj P y.1)))
      rw [← As, ← Bs, ← Es] at T
      have val : lam P m x (k+1) = (tz (P.fin y.1) (P.fout y.1) (P.fo y.2.2 y.2.1)).sign := by
        rw [show k+1 = P.size x by have := P.size_pos x; omega, lam_size]
        unfold s1
        rw [if_pos (by rw [← yl]; exact a)]
        unfold g1
        rw [← yl, ← ε]
      change 0 < _ * cr (Dv P o (pj P y.1)) (Eout P o y - Fp P o (pj P y.1 - 1))
      rw [val]
      have D : Dv P o (pj P y.1) = Fp P o (pj P y.1) - Fp P o (pj P y.1 - 1) := rfl
      rw [D]
      rcases tz_cases _ _ _ (P.hor_fin _) (P.hor_fout _) foh nec ne1 ne2 with h | h <;> rw [h] at T ⊢ <;>
        simp only [show (2:ℤ).sign = 1 from rfl, show (-2:ℤ).sign = -1 from rfl] <;> push_cast at T ⊢ <;> linarith

end chain

end Cut
end Lattice
