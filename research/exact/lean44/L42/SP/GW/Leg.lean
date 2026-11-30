/-
  L42.SP.GW.Leg — the lower bound `legD` on one leg of the GW3 walk, from a site u to a site v.

  Setting: a sequence of cells c s, c (s + 1), ..., c t of the box, consecutive cells at distance one,
  every cell free (`freeC`: not occupied, allowed, not the end b).  Write u = c s, v = c t and
  D = mdist u v.
  1. `seg_dist`: D <= t - s (each step changes the distance by at most one).
  2. `seg_parity`: t - s and D have the same parity.  The coordinate sum `pc` changes by exactly one at
     each step, and D + pc u + pc v is even (`mdist_parity`).
  3. If t - s = D (and u <> v), the first step goes from u to a free neighbour c (s + 1) = mv u k with
     mdist (mv u k) v = D - 1, so bit k of `tw u v` (a step toward v) and of `fmask u` (a free
     neighbour) is set; the same holds at v for the last step, read backwards.  So if one of the two
     tests of `legD` fails, t - s <> D, and by parity t - s >= D + 2.  This is `legD_le`.
-/
import L42.SP.GW.Cell

namespace L42.SP
open Lean42.Spec L42

/-! ## Bits -/

theorem bit_eq (i : Nat) : bit i = 1 <<< i := by
  unfold bit; split <;> first | rfl | decide

theorem testBit_ite (c : Prop) [Decidable c] (n j : Nat) :
    (if c then n else 0).testBit j = (decide c && n.testBit j) := by
  by_cases h : c
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

theorem and_ne_of_bits {x y k : Nat} (hx : x.testBit k = true) (hy : y.testBit k = true) :
    (x &&& y != 0) = true := by
  have : (x &&& y).testBit k = true := by rw [Nat.testBit_and, hx, hy]; rfl
  simp only [bne_iff_ne, ne_eq]
  intro h; rw [h, Nat.zero_testBit] at this; exact absurd this (by simp)

/-! ## Distances -/

/-- the sum of the packed coordinates -/
def pc (p : Nat) : Nat := p % 64 + p / 64 % 64 + p / 4096

theorem mdist_parity (p q : Nat) : (mdist p q + pc p + pc q) % 2 = 0 := by
  rw [mdist_eq]; unfold pc absd; split <;> split <;> split <;> omega

theorem pdec (p : Nat) : p = p % 64 + 64 * (p / 64 % 64) + 4096 * (p / 4096) := by omega

theorem adj_mv {p q : Nat} (hp : Box p) (hq : Box q) (h : mdist p q = 1) : ∃ k, k < 6 ∧ q = mv p k := by
  unfold Box at hp hq
  rw [mdist_eq] at h
  have dp := pdec p
  have dq := pdec q
  have e0 : mv p 0 = p + 1 := rfl
  have e1 : mv p 1 = p - 1 := rfl
  have e2 : mv p 2 = p + 64 := rfl
  have e3 : mv p 3 = p - 64 := rfl
  have e4 : mv p 4 = p + 4096 := rfl
  have e5 : mv p 5 = p - 4096 := rfl
  generalize p % 64 = x1 at *
  generalize p / 64 % 64 = y1 at *
  generalize p / 4096 = z1 at *
  generalize q % 64 = x2 at *
  generalize q / 64 % 64 = y2 at *
  generalize q / 4096 = z2 at *
  unfold absd at h
  by_cases a : x2 = x1 + 1 ∧ y2 = y1 ∧ z2 = z1
  · exact ⟨0, by decide, by rw [e0]; omega⟩
  by_cases b : x1 = x2 + 1 ∧ y2 = y1 ∧ z2 = z1
  · exact ⟨1, by decide, by rw [e1]; omega⟩
  by_cases c : y2 = y1 + 1 ∧ x2 = x1 ∧ z2 = z1
  · exact ⟨2, by decide, by rw [e2]; omega⟩
  by_cases d : y1 = y2 + 1 ∧ x2 = x1 ∧ z2 = z1
  · exact ⟨3, by decide, by rw [e3]; omega⟩
  by_cases f : z2 = z1 + 1 ∧ x2 = x1 ∧ y2 = y1
  · exact ⟨4, by decide, by rw [e4]; omega⟩
  by_cases g : z1 = z2 + 1 ∧ x2 = x1 ∧ y2 = y1
  · exact ⟨5, by decide, by rw [e5]; omega⟩
  exfalso
  split at h <;> split at h <;> split at h <;> omega

theorem mdist_zero {p q : Nat} (hp : Box p) (hq : Box q) (h : mdist p q = 0) : p = q := by
  unfold Box at hp hq
  rw [mdist_eq] at h
  have dp := pdec p
  have dq := pdec q
  generalize p % 64 = x1 at *
  generalize p / 64 % 64 = y1 at *
  generalize p / 4096 = z1 at *
  generalize q % 64 = x2 at *
  generalize q / 64 % 64 = y2 at *
  generalize q / 4096 = z2 at *
  unfold absd at h
  split at h <;> split at h <;> split at h <;> omega

/-- a step toward v: bit k of `tw u v` -/
theorem tw_bit {u v k : Nat} (hu : Box u) (hk : k < 6) (h : mdist (mv u k) v + 1 = mdist u v) :
    (tw u v).testBit k = true := by
  unfold Box at hu
  rcases six_cases hk with rfl|rfl|rfl|rfl|rfl|rfl
  · have e : mv u 0 = u + 1 := rfl
    rw [e, mdist_eq, mdist_eq, show (u + 1) % 64 = u % 64 + 1 by omega,
      show (u + 1) / 64 % 64 = u / 64 % 64 by omega, show (u + 1) / 4096 = u / 4096 by omega] at h
    unfold absd at h
    unfold tw; simp only [Nat.testBit_or, testBit_ite]
    have : u % 64 < v % 64 := by split at h <;> split at h <;> split at h <;> split at h <;> omega
    simp +decide [this]
  · have e : mv u 1 = u - 1 := rfl
    rw [e, mdist_eq, mdist_eq, show (u - 1) % 64 = u % 64 - 1 by omega,
      show (u - 1) / 64 % 64 = u / 64 % 64 by omega, show (u - 1) / 4096 = u / 4096 by omega] at h
    unfold absd at h
    unfold tw; simp only [Nat.testBit_or, testBit_ite]
    have : v % 64 < u % 64 := by split at h <;> split at h <;> split at h <;> split at h <;> omega
    simp +decide [this]
  · have e : mv u 2 = u + 64 := rfl
    rw [e, mdist_eq, mdist_eq, show (u + 64) % 64 = u % 64 by omega,
      show (u + 64) / 64 % 64 = u / 64 % 64 + 1 by omega, show (u + 64) / 4096 = u / 4096 by omega] at h
    unfold absd at h
    unfold tw; simp only [Nat.testBit_or, testBit_ite]
    have : u / 64 % 64 < v / 64 % 64 := by
      split at h <;> split at h <;> split at h <;> split at h <;> omega
    simp +decide [this]
  · have e : mv u 3 = u - 64 := rfl
    rw [e, mdist_eq, mdist_eq, show (u - 64) % 64 = u % 64 by omega,
      show (u - 64) / 64 % 64 = u / 64 % 64 - 1 by omega, show (u - 64) / 4096 = u / 4096 by omega] at h
    unfold absd at h
    unfold tw; simp only [Nat.testBit_or, testBit_ite]
    have : v / 64 % 64 < u / 64 % 64 := by
      split at h <;> split at h <;> split at h <;> split at h <;> omega
    simp +decide [this]
  · have e : mv u 4 = u + 4096 := rfl
    rw [e, mdist_eq, mdist_eq, show (u + 4096) % 64 = u % 64 by omega,
      show (u + 4096) / 64 % 64 = u / 64 % 64 by omega, show (u + 4096) / 4096 = u / 4096 + 1 by omega] at h
    unfold absd at h
    unfold tw; simp only [Nat.testBit_or, testBit_ite]
    have : u / 4096 < v / 4096 := by split at h <;> split at h <;> split at h <;> split at h <;> omega
    simp +decide [this]
  · have e : mv u 5 = u - 4096 := rfl
    rw [e, mdist_eq, mdist_eq, show (u - 4096) % 64 = u % 64 by omega,
      show (u - 4096) / 64 % 64 = u / 64 % 64 by omega, show (u - 4096) / 4096 = u / 4096 - 1 by omega] at h
    unfold absd at h
    unfold tw; simp only [Nat.testBit_or, testBit_ite]
    have : v / 4096 < u / 4096 := by split at h <;> split at h <;> split at h <;> split at h <;> omega
    simp +decide [this]

/-- a free neighbour: bit k of `fmask` -/
theorem fmask_bit {occ : Array Bool} {b c k : Nat} (hk : k < 6) (h : freeC occ b (mv c k) = true) :
    (fmask occ b c).testBit k = true := by
  unfold fmask
  simp only [Nat.testBit_or, testBit_ite]
  rcases six_cases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide [h]

/-! ## A leg of the walk -/

section
variable {occ : Array Bool} {b : Nat} {c : Nat → Nat} {s t : Nat}
  (hbox : ∀ i, s ≤ i → i ≤ t → Box (c i))
  (hadj : ∀ i, s ≤ i → i < t → mdist (c i) (c (i + 1)) = 1)

include hadj in
theorem seg_dist : ∀ n i, s ≤ i → i + n ≤ t → mdist (c i) (c (i + n)) ≤ n
  | 0, i, _, _ => by rw [Nat.add_zero, mdist_self]; exact Nat.le_refl _
  | n + 1, i, h1, h2 => by
    have := seg_dist n i h1 (by omega)
    have := hadj (i + n) (by omega) (by omega)
    have := mdist_tri (c i) (c (i + n)) (c (i + n + 1))
    rw [show i + (n + 1) = i + n + 1 by omega]
    omega

include hadj in
theorem seg_parity : ∀ n, s + n ≤ t → (n + pc (c s) + pc (c (s + n))) % 2 = 0
  | 0, _ => by rw [Nat.add_zero]; omega
  | n + 1, h => by
    have := seg_parity n (by omega)
    have h1 := hadj (s + n) (by omega) (by omega)
    have h2 := mdist_parity (c (s + n)) (c (s + n + 1))
    rw [h1] at h2
    rw [show s + (n + 1) = s + n + 1 by omega]
    omega

include hbox hadj in
theorem legD_le (hst : s ≤ t) (hfr : ∀ i, s ≤ i → i ≤ t → freeC occ b (c i) = true) :
    legD (c s) (fmask occ b (c s)) (c t) (fmask occ b (c t)) ≤ t - s := by
  have hd := seg_dist hadj (t - s) s (Nat.le_refl _) (by omega)
  rw [show s + (t - s) = t by omega] at hd
  unfold legD
  by_cases he : (c s == c t) = true
  · rw [if_pos he]; exact Nat.zero_le _
  rw [if_neg he]
  have hne : c s ≠ c t := by simpa using he
  have hpar := seg_parity hadj (t - s) (by omega)
  rw [show s + (t - s) = t by omega] at hpar
  have hpq := mdist_parity (c s) (c t)
  have hD : 1 ≤ mdist (c s) (c t) := by
    refine Classical.byContradiction fun h0 => hne ?_
    exact mdist_zero (hbox s (Nat.le_refl _) hst) (hbox t hst (Nat.le_refl _)) (by omega)
  by_cases hok : (fmask occ b (c s) &&& tw (c s) (c t) != 0 && fmask occ b (c t) &&& tw (c t) (c s) != 0) = true
  · rw [if_pos hok]; omega
  rw [if_neg hok]
  -- if the leg had exactly D letters, both tests would pass
  refine Classical.byContradiction fun hlt => hok ?_
  have heq : t - s = mdist (c s) (c t) := by omega
  -- the first step
  have h1 := hadj s (Nat.le_refl _) (by omega)
  obtain ⟨k, hk, hck⟩ := adj_mv (hbox s (Nat.le_refl _) hst) (hbox (s + 1) (by omega) (by omega)) h1
  have hd1 := seg_dist hadj (t - (s + 1)) (s + 1) (by omega) (by omega)
  rw [show s + 1 + (t - (s + 1)) = t by omega] at hd1
  have ht1 := mdist_tri (c s) (c (s + 1)) (c t)
  have hX1 : (tw (c s) (c t)).testBit k = true := by
    refine tw_bit (hbox s (Nat.le_refl _) hst) hk ?_
    rw [← hck]; omega
  have hX2 : (fmask occ b (c s)).testBit k = true := by
    refine fmask_bit hk ?_; rw [← hck]; exact hfr (s + 1) (by omega) (by omega)
  -- the last step, read backwards from v
  have h2 := hadj (t - 1) (by omega) (by omega)
  rw [show t - 1 + 1 = t by omega, mdist_comm] at h2
  obtain ⟨k', hk', hck'⟩ := adj_mv (hbox t hst (Nat.le_refl _)) (hbox (t - 1) (by omega) (by omega)) h2
  have hd2 := seg_dist hadj (t - 1 - s) s (Nat.le_refl _) (by omega)
  rw [show s + (t - 1 - s) = t - 1 by omega, mdist_comm] at hd2
  have ht2 := mdist_tri (c t) (c (t - 1)) (c s)
  have hE1 : (tw (c t) (c s)).testBit k' = true := by
    refine tw_bit (hbox t hst (Nat.le_refl _)) hk' ?_
    rw [← hck']
    have := mdist_comm (c t) (c s)
    omega
  have hE2 : (fmask occ b (c t)).testBit k' = true := by
    refine fmask_bit hk' ?_; rw [← hck']; exact hfr (t - 1) (by omega) (by omega)
  rw [and_ne_of_bits hX2 hX1, and_ne_of_bits hE2 hE1]; rfl

end

end L42.SP
