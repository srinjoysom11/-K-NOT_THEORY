/- **The double points of the all-sharp curve.** For offsets scaled by `d ∈ (0,1]`, two parameters with the same
shadow are the same point of the chain of pieces, or lie inside two perpendicular straight pieces whose levels
differ by at least 1 (`meet`). -/
import Lattice.Sharp

open Ropelength Real Set

namespace Lattice
namespace Sharp

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### The offsets -/

theorem unit_pos : 0 < unit P := by
  unfold unit; have := NeZero.pos n; positivity

theorem unit_mul : unit P * (400 * n) = 1 := by
  unfold unit
  have : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

theorem ρn_bounds (q : ℤ) : 5 ≤ ρn P q ∧ ρn P q ≤ 10 * n ∧ ρn P q % 10 = 5 := by
  have := ZMod.val_lt (runStart P (cell P q)).1
  unfold ρn; omega
theorem ξn_bounds (q : ℤ) : 10 ≤ ξn P q ∧ ξn P q ≤ 10 * n ∧ ξn P q % 10 = 0 := by
  have := ZMod.val_lt (cell P q).1
  unfold ξn; omega

/-- an offset: nonzero, a multiple of 5 units, at most `10 n` units -/
def Off (_P : Polygon n) (k : ℤ) : Prop := k ≠ 0 ∧ k % 5 = 0 ∧ -(10 * n : ℤ) ≤ k ∧ k ≤ 10 * n

theorem off_ρ (q : ℤ) : Off P (ρn P q) := by
  have := ρn_bounds P q; unfold Off; omega
theorem off_ξ (q : ℤ) (s : ℤ) (h : s = 1 ∨ s = -1) : Off P (s * ξn P q) := by
  have := ξn_bounds P q
  unfold Off; rcases h with h | h <;> rw [h] <;> omega

theorem off_small {k : ℤ} (h : Off P k) {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    |d * unit P * k| ≤ d / 40 := by
  have u := unit_pos P
  have a : |(k:ℝ)| ≤ 10 * n := by
    rw [abs_le]; obtain ⟨-, -, x, y⟩ := h
    constructor <;> exact_mod_cast (by assumption)
  rw [abs_mul, abs_mul, abs_of_nonneg d0, abs_of_pos u]
  refine (mul_le_mul_of_nonneg_left a (mul_nonneg d0 u.le)).trans_eq ?_
  have := unit_mul P
  linear_combination (d/40) * this

theorem unit_small : unit P ≤ 1/1200 := by
  unfold unit
  have : (3:ℝ) ≤ n := by exact_mod_cast P.two_lt
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- an integer plus something small is zero only if both vanish -/
theorem int_add_small (m : ℤ) (x : ℝ) (h : (m:ℝ) + x = 0) (b : |x| < 1) : m = 0 ∧ x = 0 := by
  rw [abs_lt] at b
  have a : (-1:ℝ) < m := by linarith
  have c : (m:ℝ) < 1 := by linarith
  have a' : (-1:ℤ) < m := by exact_mod_cast a
  have c' : m < 1 := by exact_mod_cast c
  have m0 : m = 0 := by omega
  refine ⟨m0, ?_⟩
  rw [m0] at h; simpa using h

/-! ### Runs -/

theorem cell_back (c : P.Cell') (q : ℤ) (h : cell P q = c) : cell P (q - back P c) = runStart P c := by
  unfold runStart
  rw [← h]
  unfold cell
  rw [← Equiv.Perm.inv_def, ← zpow_natCast, inv_zpow', ← Equiv.Perm.mul_apply, ← zpow_add]
  congr 2
  ring

theorem step_run (q : ℤ) (i : ℤ) (h0 : 0 ≤ i) (h1 : i ≤ back P (cell P q)) :
    step P (q - i) = step P q := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have key : ∀ k : ℕ, k ≤ back P (cell P q) → step P (q - k) = step P q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have nc := back_min P (cell P q) k (by omega)
      unfold Change at nc
      push_neg at nc
      have e : ∀ m : ℕ, (P.next.symm ^ m) (cell P q) = cell P (q - m) := fun m => by
        unfold cell
        rw [← Equiv.Perm.inv_def, ← zpow_natCast, inv_zpow', ← Equiv.Perm.mul_apply, ← zpow_add]
        congr 2; ring
      have e' : P.next.symm ((P.next.symm ^ k) (cell P q)) = (P.next.symm ^ (k+1)) (cell P q) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [e', e, e] at nc
      rw [← ih (by omega)]
      exact nc
  exact key k (by exact_mod_cast h1)

/-- two edges on lines with the same offset lie on one straight run -/
theorem run_of {r r' : ℤ} (h : ρn P r = ρn P r') : ∃ D : ℤ, cell P r' = cell P (r + D) ∧
    ∀ i : ℤ, min 0 D ≤ i → i ≤ max 0 D → step P (r + i) = step P r := by
  have v : runStart P (cell P r) = runStart P (cell P r') := by
    refine Subtype.ext (ZMod.val_injective n ?_)
    unfold ρn at h; omega
  set a : ℤ := (back P (cell P r) : ℤ) with ha
  set b : ℤ := (back P (cell P r') : ℤ) with hb
  have a0 : 0 ≤ a := Int.natCast_nonneg _
  have b0 : 0 ≤ b := Int.natCast_nonneg _
  have s : cell P (r - a) = cell P (r' - b) := by
    rw [ha, hb, cell_back P _ r rfl, cell_back P _ r' rfl, v]
  have shift : ∀ i : ℤ, cell P (r - a + i) = cell P (r' - b + i) := fun i => by
    unfold cell at s ⊢
    rw [add_comm (r - a), add_comm (r' - b), zpow_add, zpow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, s]
  have eq : ∀ i : ℤ, 0 ≤ i → i ≤ max a b → step P (r - a + i) = step P r := by
    have base : step P (r - a) = step P r := step_run P r a a0 le_rfl
    intro i i0 i1
    rcases le_or_gt i a with c | c
    · have := step_run P r (a - i) (by omega) (by omega)
      rwa [show r - (a - i) = r - a + i by ring] at this
    · have same : step P (r - a + i) = step P (r' - b + i) := by unfold step; rw [shift]
      have h1 := step_run P r' (b - i) (by omega) (by omega)
      rw [show r' - (b - i) = r' - b + i by ring] at h1
      have h2 := step_run P r' b b0 le_rfl
      have h3 : step P (r' - b) = step P (r - a) := by unfold step; rw [s]
      rw [same, h1, ← h2, h3, base]
  refine ⟨b - a, ?_, fun i i0 i1 => ?_⟩
  · have := shift b
    rw [show r' - b + b = r' by ring, show r - a + b = r + (b - a) by ring] at this
    exact this.symm
  · have := eq (a + i) (by omega) (by omega)
    rwa [show r - a + (a + i) = r + i by ring] at this

theorem S_run {r D : ℤ} (h : ∀ i : ℤ, min 0 D ≤ i → i ≤ max 0 D → step P (r + i) = step P r) :
    S P (r - 1 + D) = S P (r - 1) + D * U P r := by
  have Ue : ∀ i : ℤ, min 0 D ≤ i → i ≤ max 0 D → U P (r + i) = U P r := fun i a b => by
    rw [U_vec, U_vec, h i a b]
  have pos : ∀ k : ℕ, (k:ℤ) ≤ max 0 D → S P (r - 1 + k) = S P (r - 1) + (k:ℤ) * U P r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      push_cast at hk
      have s := S_succ P (r - 1 + k)
      rw [show r - 1 + (k:ℤ) + 1 = r + k by ring, Ue k (by omega) (by omega), ih (by omega)] at s
      rw [show r - 1 + ((k+1 : ℕ) : ℤ) = r + k by push_cast; ring, s]
      push_cast; ring
  have neg : ∀ k : ℕ, min 0 D ≤ -(k:ℤ) → S P (r - 1 - k) = S P (r - 1) - (k:ℤ) * U P r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      push_cast at hk
      have s := S_succ P (r - 1 - (k+1))
      rw [show r - 1 - ((k:ℤ)+1) + 1 = r + (-(k:ℤ) - 1) by ring,
        Ue (-(k:ℤ) - 1) (by omega) (by omega)] at s
      rw [show r + (-(k:ℤ) - 1) = r - 1 - k by ring, ih (by omega)] at s
      rw [show r - 1 - ((k+1 : ℕ) : ℤ) = r - 1 - ((k:ℤ)+1) by push_cast; ring]
      push_cast at s ⊢
      linear_combination -s
  rcases le_total 0 D with c | c
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le c
    exact pos k (le_max_right _ _)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -D by omega)
    have e : D = -(k:ℤ) := by omega
    subst e
    have := neg k (min_le_right _ _)
    rw [← sub_eq_add_neg, this]; push_cast; ring

theorem same_run (q : ℤ) (h : τ P q = 0) : ρn P (q+1) = ρn P q ∧ step P (q+1) = step P q := by
  have s : step P (q+1) = step P q := by
    by_contra c
    unfold τ at h
    rw [if_neg c] at h
    split at h
    · unfold eps at h; revert h; split_ifs <;> omega
    · split at h <;> omega
  refine ⟨?_, s⟩
  have nc : ¬Change P (cell P (q+1)) := by
    unfold Change
    rw [cell_succ, Equiv.symm_apply_apply, ← cell_succ]
    exact not_not.2 s.symm
  have b : back P (cell P (q+1)) = back P (cell P q) + 1 := by
    classical
    have e : ∀ k : ℕ, (P.next.symm ^ (k+1)) (cell P (q+1)) = (P.next.symm ^ k) (cell P q) := fun k => by
      rw [pow_succ, Equiv.Perm.mul_apply, cell_succ, Equiv.symm_apply_apply]
    unfold back
    rw [Nat.find_eq_iff]
    refine ⟨?_, fun m hm => ?_⟩
    · rw [e]; exact Nat.find_spec (exists_change P (cell P q))
    · cases m with
      | zero => simpa using nc
      | succ m =>
        rw [e]; exact Nat.find_min (exists_change P (cell P q)) (by omega)
  unfold ρn runStart
  rw [b, pow_succ, Equiv.Perm.mul_apply, cell_succ, Equiv.symm_apply_apply]

/-- in a reversal the two lines have different offsets -/
theorem rev_ne (q : ℤ) (h : τ P q = 2 ∨ τ P q = -2) : ρn P q ≠ ρn P (q+1) := by
  intro e
  obtain ⟨D, hc, hs⟩ := run_of P e
  have back' : step P (q+1) = (step P q).opp := by
    unfold τ at h
    split at h
    · omega
    · split at h
      · assumption
      · split at h <;> omega
  have s1 : step P (q+1) = step P (q+D) := by unfold step; rw [hc]
  have s2 : step P (q+D) = step P q := hs D (min_le_right _ _) (le_max_right _ _)
  have no : ∀ a : Step, a ≠ a.opp := by decide
  exact no (step P q) ((s2.symm.trans s1.symm).trans back')

/-! ### The straight pieces -/

/-- the piece `j` is the connector of a reversal -/
def Conn (j : ℤ) : Prop := (τ P (j/6) = 2 ∨ τ P (j/6) = -2) ∧ j % 6 = 2

noncomputable instance : DecidablePred (Conn P) := fun j => by unfold Conn; infer_instance

/-- the edge (or for a connector the cell) on whose line the piece `j` runs -/
noncomputable def own (j : ℤ) : ℤ := if j % 6 = 0 ∨ Conn P j then j/6 else j/6 + 1

/-- where the piece starts and ends on its line, measured from the site before (for a connector, from the site) -/
noncomputable def lim (d : ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  let q := j / 6
  let p := ((j % 6 : ℤ) : ℝ)
  let u := d * unit P
  let e : ℝ := eps (H P q)
  if j % 6 = 0 then
    1/2 + x * ((if τ P q = 0 then 1 else if τ P q = 1 ∨ τ P q = -1 then 1 + (e * (d * ρ P (q+1)) - u)
      else 1 + (d * ξ P q - u)) - 1/2)
  else if τ P q = 0 then (p - 1 + x) / 10
  else if τ P q = 1 ∨ τ P q = -1 then
    let γ := (eps (H P (q+1)) : ℝ) * (d * ρ P q) + u
    γ + (p - 2 + x) / 4 * (1/2 - γ)
  else if j % 6 = 2 then
    let σ : ℝ := if ρn P q < ρn P (q+1) then 1 else -1
    (d * ρ P q + σ * u) + x * ((d * ρ P (q+1) - σ * u) - (d * ρ P q + σ * u))
  else
    let γ := u - d * ξ P q
    γ + (p - 4 + x) / 2 * (1/2 - γ)

def Hor (j : ℤ) : Prop := if Conn P j then H P (own P j) % 2 = 1 else H P (own P j) % 2 = 0
noncomputable instance : DecidablePred (Hor P) := fun j => by unfold Hor; infer_instance

/-- the sign with which the parameter runs along the axis, and the offset of the line in units -/
noncomputable def sgl (j : ℤ) : ℤ := if Conn P j then 1 else eps (H P (own P j))
noncomputable def off (j : ℤ) : ℤ := if Conn P j then eps (H P (own P j)) * ξn P (own P j) else ρn P (own P j)
/-- the site from which the piece is measured -/
noncomputable def base (j : ℤ) : ℤ × ℤ := P.site (cell P (if Conn P j then own P j else own P j - 1))
noncomputable def along (j : ℤ) : ℤ := if Hor P j then (base P j).1 else (base P j).2
noncomputable def across (j : ℤ) : ℤ := if Hor P j then (base P j).2 else (base P j).1

/-- the point with the coordinate `a` along an axis and `b` across it -/
def pnt (h : Prop) [Decidable h] (a b : ℝ) : ℂ := if h then ⟨a, b⟩ else ⟨b, a⟩

theorem off_off (j : ℤ) : Off P (off P j) := by
  unfold off
  split
  · refine off_ξ P _ _ ?_
    unfold eps; split <;> simp
  · exact off_ρ P _

theorem sgl_cases (j : ℤ) : sgl P j = 1 ∨ sgl P j = -1 := by
  unfold sgl eps; split_ifs <;> simp

theorem S_eq (q : ℤ) : S P q = ⟨(P.site (cell P q)).1, (P.site (cell P q)).2⟩ := rfl

/-! ### The description of a straight piece -/

theorem Nv_next (q : ℤ) (h : τ P q = 1 ∨ τ P q = -1) :
    Nv P (q+1) = (eps (H P q) : ℂ) * U P q ∧ Nv P q = (eps (H P (q+1)) : ℂ) * U P (q+1) := by
  have p : H P (q+1) % 2 = 0 ↔ ¬H P q % 2 = 0 := by rw [H_succ]; omega
  have sq : ∀ H : ℤ, (eps H : ℂ) * (eps H : ℂ) = 1 := fun H => by unfold eps; split <;> norm_num
  have key : ∀ a b : ℤ, (b % 2 = 0 ↔ ¬a % 2 = 0) → ∀ (A : ℂ), A = (eps a : ℂ) * (if a % 2 = 0 then 1 else Complex.I) →
      (if b % 2 = 0 then Complex.I else (1:ℂ)) = (eps a : ℂ) * A := by
    intro a b h A e
    rw [e, ← mul_assoc, sq, one_mul]
    by_cases c : a % 2 = 0
    · rw [if_pos c, if_neg (fun x => h.1 x c)]
    · rw [if_neg c, if_pos (h.2 c)]
  exact ⟨key _ _ p _ (U_axis P q), key _ _ (by tauto) _ (U_axis P (q+1))⟩

/-- the turn of a reversal points from the incoming line to the outgoing one -/
theorem rev_v (q : ℤ) (h : τ P q = 2 ∨ τ P q = -2) :
    dir (((H P q + τ P q / 2 : ℤ) : ℝ) / 2) = ((if ρn P q < ρn P (q+1) then 1 else -1 : ℝ) : ℂ) * Nv P q ∧
    Nv P (q+1) = Nv P q ∧ U P (q+1) = -U P q ∧ eps (H P (q+1)) = -eps (H P q) := by
  have H2 : H P (q+1) = H P q + τ P q := H_succ P q
  have back' : step P (q+1) = (step P q).opp := by
    unfold τ at h
    split at h
    · omega
    · split at h
      · assumption
      · split at h <;> omega
  have ne : step P (q+1) ≠ step P q := by
    rw [back']; have : ∀ a : Step, a.opp ≠ a := by decide
    exact this _
  have tv : τ P q = 2 * ((if ρn P q < ρn P (q+1) then 1 else -1) *
      (if Hs (step P q) % 2 = 0 then 1 else -1) * eps (Hs (step P q))) := by
    unfold τ; rw [if_neg ne, if_pos back']
  have hm := H_mod P q
  have par : Hs (step P q) % 2 = H P q % 2 := by omega
  have ep : eps (Hs (step P q)) = eps (H P q) := by
    unfold eps
    rw [show Hs (step P q) % 4 = H P q % 4 by have : ∀ a : Step, Hs a % 4 = Hs a := (by decide); rw [this]; omega]
  rw [par, ep] at tv
  set σ : ℤ := if ρn P q < ρn P (q+1) then 1 else -1 with hσ
  have σr : ((if ρn P q < ρn P (q+1) then 1 else -1 : ℝ) : ℂ) = (σ:ℂ) := by rw [hσ]; split <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [σr, dir_quarter, zpow_add₀ Complex.I_ne_zero, ← dir_quarter]
    change U P q * _ = _
    rw [U_axis]
    unfold Nv
    have s1 : σ = 1 ∨ σ = -1 := by rw [hσ]; split <;> simp
    have e1 : eps (H P q) = 1 ∨ eps (H P q) = -1 := by unfold eps; split <;> simp
    have Im : Complex.I ^ (-1:ℤ) = -Complex.I := by rw [zpow_neg_one, Complex.inv_I]
    by_cases c : H P q % 2 = 0
    · rw [if_pos c] at tv ⊢
      have t2 : τ P q / 2 = σ * eps (H P q) := by rw [tv]; ring_nf; omega
      rw [t2, if_pos c]
      rcases s1 with a | a <;> rcases e1 with b | b <;> rw [a, b] <;> simp [Im]
    · rw [if_neg c] at tv ⊢
      have t2 : τ P q / 2 = -(σ * eps (H P q)) := by rw [tv]; ring_nf; omega
      rw [t2, if_neg c]
      rcases s1 with a | a <;> rcases e1 with b | b <;> rw [a, b] <;> simp [Im]
  · unfold Nv
    rw [show H P (q+1) % 2 = H P q % 2 by rw [H2]; omega]
  · rw [U_vec, U_vec, back']
    have : ∀ a : Step, a.opp.vec.1 = -a.vec.1 ∧ a.opp.vec.2.1 = -a.vec.2.1 := by decide
    apply Complex.ext <;> simp [(this (step P q)).1, (this (step P q)).2]
  · unfold eps
    have t : τ P q = 2 ∨ τ P q = -2 := h
    have m : H P (q+1) % 4 = (H P q + 2) % 4 := by rw [H2]; omega
    rw [m]
    have : H P q % 4 = 0 ∨ H P q % 4 = 1 ∨ H P q % 4 = 2 ∨ H P q % 4 = 3 := by omega
    rcases this with a | a | a | a <;> rw [show (H P q + 2) % 4 = (H P q % 4 + 2) % 4 by omega, a] <;> norm_num

/-- the end of the piece `p` of the cell `q` -/
theorem Vj_succ (d : ℝ) (j : ℤ) : Vj P d (j+1) = if j % 6 = 5 then V P d (j/6 + 1) 0 else V P d (j/6) ((j%6).toNat + 1) := by
  unfold Vj
  split
  · rw [show (j+1)/6 = j/6+1 by omega, show ((j+1)%6).toNat = 0 by omega]
  · rw [show (j+1)/6 = j/6 by omega, show ((j+1)%6).toNat = (j%6).toNat + 1 by omega]

theorem sj_eq (j : ℤ) : sj P j = sp P (j/6) (j%6).toNat := rfl

theorem V_next (d : ℝ) (q : ℤ) : V P d (q+1) 0 = S P q + U P (q+1) / 2 + ((d * ρ P (q+1) : ℝ) : ℂ) * Nv P (q+1) := by
  unfold V
  simp only [if_true]
  rw [S_succ]; ring

/-- the two ends of a straight piece -/
theorem ends (d : ℝ) (j : ℤ) (h : sj P j = 0) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    Vj P d (j + if x = 0 then 0 else 1)
      = (if Conn P j then S P (own P j) + (lim P d j x : ℂ) * Nv P (own P j)
            + ((d * ξ P (own P j) : ℝ) : ℂ) * U P (own P j)
          else S P (own P j - 1) + (lim P d j x : ℂ) * U P (own P j)
            + ((d * ρ P (own P j) : ℝ) : ℂ) * Nv P (own P j)) := by
  set q := j / 6 with hq
  have p6 : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
  have t := τ_cases P q
  have Sq : S P (q+1-1) = S P q := by rw [add_sub_cancel_right]
  have Sp : S P q = S P (q-1) + U P q := by have := S_succ P (q-1); rwa [sub_add_cancel] at this
  have start : Vj P d (j + 0) = V P d q (j%6).toNat := by rw [add_zero]; rfl
  have fin := Vj_succ P d j
  rw [← hq] at fin
  have nc : j % 6 ≠ 2 → ¬Conn P j := fun c h => c h.2
  have own0 : j % 6 = 0 → own P j = q := fun c => by unfold own; rw [if_pos (Or.inl c)]
  have own1 : j % 6 ≠ 0 → ¬Conn P j → own P j = q + 1 := fun a b => by unfold own; rw [if_neg (by tauto)]
  -- the pieces after the turn
  rcases eq_or_ne (j % 6) 0 with p0 | p0
  · have c := nc (by omega)
    rw [if_neg c, own0 p0]
    rcases hx with rfl | rfl
    · rw [if_pos rfl, start, p0]
      have l : lim P d j 0 = 1/2 := by unfold lim; simp only [p0, if_true]; ring
      rw [l]
      simp only [V, Int.toNat_zero, if_true]
      rw [Sp]; push_cast; ring
    · rw [if_neg one_ne_zero, fin, if_neg (by omega), p0]
      have l : lim P d j 1 = if τ P q = 0 then 1 else if τ P q = 1 ∨ τ P q = -1
          then 1 + ((eps (H P q) : ℝ) * (d * ρ P (q+1)) - d * unit P) else 1 + (d * ξ P q - d * unit P) := by
        unfold lim; simp only [p0, if_true, ← hq]; ring
      rw [l]
      simp only [V, Int.toNat_zero, zero_add, if_neg one_ne_zero]
      rcases t with t | t | t | t | t
      · simp only [t, if_true, Nat.cast_one, sub_self, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
        rw [Sp]; push_cast; ring
      all_goals simp only [t]
      all_goals norm_num
      · rw [(Nv_next P q (Or.inl t)).1, Sp]; ring
      · rw [(Nv_next P q (Or.inr t)).1, Sp]; ring
      · rw [Sp]; ring
      · rw [Sp]; ring
  have p1 : 1 ≤ j % 6 := by have := Int.emod_nonneg j (show (6:ℤ) ≠ 0 by omega); omega
  have l5 : j % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
  have lx : ∀ x : ℝ, lim P d j x = if τ P q = 0 then (((j % 6 : ℤ) : ℝ) - 1 + x) / 10
      else if τ P q = 1 ∨ τ P q = -1 then
        ((eps (H P (q+1)) : ℝ) * (d * ρ P q) + d * unit P) + (((j % 6 : ℤ) : ℝ) - 2 + x) / 4
          * (1/2 - ((eps (H P (q+1)) : ℝ) * (d * ρ P q) + d * unit P))
      else if j % 6 = 2 then
        (d * ρ P q + (if ρn P q < ρn P (q+1) then 1 else -1) * (d * unit P))
          + x * ((d * ρ P (q+1) - (if ρn P q < ρn P (q+1) then 1 else -1) * (d * unit P))
            - (d * ρ P q + (if ρn P q < ρn P (q+1) then 1 else -1) * (d * unit P)))
      else (d * unit P - d * ξ P q) + (((j % 6 : ℤ) : ℝ) - 4 + x) / 2 * (1/2 - (d * unit P - d * ξ P q)) := fun x => by
    unfold lim; simp only [if_neg p0, ← hq]
  have sj0 : sp P q (j%6).toNat = 0 := h
  have pk : (((j%6).toNat : ℕ) : ℝ) = ((j % 6 : ℤ) : ℝ) := by
    have : (((j%6).toNat : ℕ) : ℤ) = j % 6 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have notarc : τ P q = 1 ∨ τ P q = -1 → j % 6 ≠ 1 := fun c e => by
    unfold sp at sj0
    rw [e] at sj0
    simp only [Int.toNat_one, if_pos c, if_true] at sj0
    omega
  have notarc' : τ P q = 2 ∨ τ P q = -2 → j % 6 ≠ 1 ∧ j % 6 ≠ 3 := fun c => by
    have n1 : ¬(τ P q = 1 ∨ τ P q = -1) := by omega
    unfold sp at sj0
    rw [if_neg n1, if_pos c] at sj0
    constructor <;> intro e <;> rw [e] at sj0 <;> simp at sj0 <;> omega
  have corner : τ P q = 1 ∨ τ P q = -1 → Vj P d (j + if x = 0 then 0 else 1)
      = (if Conn P j then S P (own P j) + (lim P d j x : ℂ) * Nv P (own P j)
            + ((d * ξ P (own P j) : ℝ) : ℂ) * U P (own P j)
          else S P (own P j - 1) + (lim P d j x : ℂ) * U P (own P j)
            + ((d * ρ P (own P j) : ℝ) : ℂ) * Nv P (own P j)) := by
    intro t
    have t0 : τ P q ≠ 0 := by omega
    have n1 := notarc t
    have c : ¬Conn P j := fun c => by rcases c.1 with c | c <;> rw [← hq] at c <;> omega
    rw [if_neg c, own1 p0 c, Sq]
    have m' := V_next P d q
    have inner : ∀ k : ℕ, 2 ≤ k → V P d q k = S P q
        + ((((eps (H P (q+1)) : ℝ) * (d * ρ P q) + d * unit P) + ((k:ℝ) - 2) / 4
          * (1/2 - ((eps (H P (q+1)) : ℝ) * (d * ρ P q) + d * unit P)) : ℝ) : ℂ) * U P (q+1)
        + ((d * ρ P (q+1) : ℝ) : ℂ) * Nv P (q+1) := fun k k2 => by
      simp only [V, if_neg (show k ≠ 0 by omega), if_neg t0, if_pos t, if_neg (show k ≠ 1 by omega)]
      rw [(Nv_next P q t).2]; push_cast; ring
    rw [lx, if_neg t0, if_pos t]
    rcases hx with rfl | rfl
    · rw [if_pos rfl, start, inner _ (by omega), pk, add_zero]
    · rw [if_neg one_ne_zero, fin]
      split
      · rename_i c5
        rw [m', show ((j % 6 : ℤ) : ℝ) = 5 by exact_mod_cast c5]
        push_cast; ring
      · rw [inner _ (by omega)]
        push_cast [pk]; ring
  have reversal : τ P q = 2 ∨ τ P q = -2 → Vj P d (j + if x = 0 then 0 else 1)
      = (if Conn P j then S P (own P j) + (lim P d j x : ℂ) * Nv P (own P j)
            + ((d * ξ P (own P j) : ℝ) : ℂ) * U P (own P j)
          else S P (own P j - 1) + (lim P d j x : ℂ) * U P (own P j)
            + ((d * ρ P (own P j) : ℝ) : ℂ) * Nv P (own P j)) := by
    intro t
    have t0 : τ P q ≠ 0 := by omega
    have t1 : ¬(τ P q = 1 ∨ τ P q = -1) := by omega
    obtain ⟨n1, n3⟩ := notarc' t
    obtain ⟨vv, Nq, Uq, -⟩ := rev_v P q t
    by_cases p2 : j % 6 = 2
    · have c : Conn P j := ⟨t, p2⟩
      have o : own P j = q := by unfold own; rw [if_pos (Or.inr c)]
      rw [if_pos c, o, lx, if_neg t0, if_neg t1, if_pos p2]
      rcases hx with rfl | rfl
      · rw [if_pos rfl, start, show (j%6).toNat = 2 by omega]
        simp only [V, if_neg (show (2:ℕ) ≠ 0 by omega), if_neg t0, if_neg t1, if_neg (show (2:ℕ) ≠ 1 by omega),
          if_true]
        rw [vv]; push_cast; ring
      · rw [if_neg one_ne_zero, fin, if_neg (by omega), show (j%6).toNat + 1 = 3 by omega]
        simp only [V, if_neg (show (3:ℕ) ≠ 0 by omega), if_neg t0, if_neg t1, if_neg (show (3:ℕ) ≠ 1 by omega),
          if_neg (show (3:ℕ) ≠ 2 by omega), if_true]
        rw [vv]; push_cast; ring
    · have c : ¬Conn P j := fun c => p2 c.2
      rw [if_neg c, own1 p0 c, Sq]
      have m' := V_next P d q
      have inner : ∀ k : ℕ, 4 ≤ k → V P d q k = S P q
          + (((d * unit P - d * ξ P q) + ((k:ℝ) - 4) / 2 * (1/2 - (d * unit P - d * ξ P q)) : ℝ) : ℂ) * U P (q+1)
          + ((d * ρ P (q+1) : ℝ) : ℂ) * Nv P (q+1) := fun k k4 => by
        simp only [V, if_neg (show k ≠ 0 by omega), if_neg t0, if_neg t1, if_neg (show k ≠ 1 by omega),
          if_neg (show k ≠ 2 by omega), if_neg (show k ≠ 3 by omega)]
        rw [Nq, Uq]; push_cast; ring
      rw [lx, if_neg t0, if_neg t1, if_neg p2]
      rcases hx with rfl | rfl
      · rw [if_pos rfl, start, inner _ (by omega), pk, add_zero]
      · rw [if_neg one_ne_zero, fin]
        split
        · rename_i c5
          rw [m', show ((j % 6 : ℤ) : ℝ) = 5 by exact_mod_cast c5]
          push_cast; ring
        · rw [inner _ (by omega)]
          push_cast [pk]; ring
  rcases t with t | t | t | t | t
  rotate_left
  · exact corner (Or.inl t)
  · exact corner (Or.inr t)
  · exact reversal (Or.inl t)
  · exact reversal (Or.inr t)
  · -- a straight cell
    have c : ¬Conn P j := fun c => by rcases c.1 with c | c <;> rw [← hq, t] at c <;> omega
    rw [if_neg c, own1 p0 c, Sq]
    obtain ⟨r1, r2⟩ := same_run P q t
    have Nq : Nv P (q+1) = Nv P q := by unfold Nv; rw [H_succ, t, add_zero]
    have ρq : ρ P (q+1) = ρ P q := by unfold ρ; rw [r1]
    have m' : V P d (q+1) 0 = S P q + U P (q+1) / 2 + ((d * ρ P (q+1) : ℝ) : ℂ) * Nv P (q+1) := V_next P d q
    have inner : ∀ k : ℕ, k ≠ 0 → V P d q k = S P q + ((((k:ℝ) - 1) / 10 : ℝ) : ℂ) * U P (q+1)
        + ((d * ρ P (q+1) : ℝ) : ℂ) * Nv P (q+1) := fun k k0 => by
      simp only [V, if_neg k0, t, if_true]
      rw [Nq, ρq]; push_cast; ring
    rw [lx, if_pos t]
    rcases hx with rfl | rfl
    · rw [if_pos rfl, start, inner _ (by omega), pk, add_zero]
    · rw [if_neg one_ne_zero, fin]
      split
      · rename_i c5
        rw [m', show ((j % 6 : ℤ) : ℝ) = 5 by exact_mod_cast c5]
        push_cast; ring
      · rw [inner _ (by omega)]
        push_cast [pk]; ring

end Sharp
end Lattice
