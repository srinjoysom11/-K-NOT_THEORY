/- The pieces of the all-sharp curve: which are arcs, periodicity, the coordinates of a straight piece. -/
import Lattice.SharpMeet

open Ropelength Real Set

namespace Lattice
namespace Sharp

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-- the piece `j` is a quarter of a circle -/
def Arc (j : ℤ) : Prop := ((τ P (j/6) = 1 ∨ τ P (j/6) = -1) ∧ j % 6 = 1) ∨
  ((τ P (j/6) = 2 ∨ τ P (j/6) = -2) ∧ (j % 6 = 1 ∨ j % 6 = 3))

theorem sj_zero (j : ℤ) : sj P j = 0 ↔ ¬Arc P j := by
  have p : ((j%6).toNat = 1 ↔ j%6 = 1) ∧ ((j%6).toNat = 3 ↔ j%6 = 3) := by omega
  unfold sj sp Arc
  simp only [p.1, p.2]
  have := τ_cases P (j/6)
  split_ifs <;> omega

theorem conn_straight (j : ℤ) (h : Conn P j) : ¬Arc P j := by
  unfold Conn at h; unfold Arc; omega

/-! ### Periodicity -/

/-- the number of pieces -/
noncomputable def Nn : ℤ := 6 * K P

theorem per6 (j m : ℤ) : (j + m * Nn P) / 6 = j/6 + m * K P ∧ (j + m * Nn P) % 6 = j % 6 := by
  have e : j + m * Nn P = j + (m * K P) * 6 := by unfold Nn; ring
  rw [e]; omega

theorem cell_per' (q m : ℤ) : cell P (q + m * K P) = cell P q :=
  (show Function.Periodic (cell P) (K P) from cell_per P).int_mul m q
theorem τ_per' (q m : ℤ) : τ P (q + m * K P) = τ P q := (τ_per P).int_mul m q
theorem step_per' (q m : ℤ) : step P (q + m * K P) = step P q := by unfold step; rw [cell_per']
theorem ρn_per' (q m : ℤ) : ρn P (q + m * K P) = ρn P q := by unfold ρn; rw [cell_per']
theorem ξn_per' (q m : ℤ) : ξn P (q + m * K P) = ξn P q := by unfold ξn; rw [cell_per']
theorem Hmod4 (q m : ℤ) : H P (q + m * K P) % 4 = H P q % 4 := by rw [H_mod, H_mod, step_per']
theorem S_per' (q m : ℤ) : S P (q + m * K P) = S P q := by unfold S; rw [cell_per']
theorem U_per' (q m : ℤ) : U P (q + m * K P) = U P q := by rw [U_vec, U_vec, step_per']
theorem Nv_per' (q m : ℤ) : Nv P (q + m * K P) = Nv P q := by
  have := Hmod4 P q m
  unfold Nv; rw [show H P (q + m * K P) % 2 = H P q % 2 by omega]
theorem eps_per (q m : ℤ) : eps (H P (q + m * K P)) = eps (H P q) := by unfold eps; rw [Hmod4]

theorem Arc_per (j m : ℤ) : Arc P (j + m * Nn P) ↔ Arc P j := by
  unfold Arc; rw [(per6 P j m).1, (per6 P j m).2, τ_per']
theorem Conn_per (j m : ℤ) : Conn P (j + m * Nn P) ↔ Conn P j := by
  unfold Conn; rw [(per6 P j m).1, (per6 P j m).2, τ_per']
theorem own_per (j m : ℤ) : own P (j + m * Nn P) = own P j + m * K P := by
  unfold own
  simp only [(per6 P j m).1, (per6 P j m).2, Conn_per]
  split <;> ring
theorem lim_per (d : ℝ) (j m : ℤ) (x : ℝ) : lim P d (j + m * Nn P) x = lim P d j x := by
  unfold lim ρ ξ
  simp only [(per6 P j m).1, (per6 P j m).2, τ_per', eps_per,
    show j/6 + m * K P + 1 = j/6 + 1 + m * K P by ring, ρn_per', ξn_per']
theorem Hor_per (j m : ℤ) : Hor P (j + m * Nn P) ↔ Hor P j := by
  unfold Hor
  simp only [Conn_per, own_per]
  have a := Hmod4 P (own P j) m
  rw [show H P (own P j + m * K P) % 2 = H P (own P j) % 2 by omega]
theorem sgl_per (j m : ℤ) : sgl P (j + m * Nn P) = sgl P j := by
  unfold sgl; simp only [Conn_per, own_per, eps_per]
theorem off_per (j m : ℤ) : off P (j + m * Nn P) = off P j := by
  unfold off; simp only [Conn_per, own_per, eps_per, ξn_per', ρn_per']
theorem base_per (j m : ℤ) : base P (j + m * Nn P) = base P j := by
  unfold base; simp only [Conn_per, own_per]
  split
  · rw [cell_per']
  · rw [show own P j + m * K P - 1 = own P j - 1 + m * K P by ring, cell_per']
theorem along_per (j m : ℤ) : along P (j + m * Nn P) = along P j := by
  unfold along; simp only [Hor_per, base_per]
theorem across_per (j m : ℤ) : across P (j + m * Nn P) = across P j := by
  unfold across; simp only [Hor_per, base_per]
theorem Mj_per (j m : ℤ) : Mj P (j + m * Nn P) = Mj P j := by
  unfold Mj Mp zin zout
  simp only [(per6 P j m).1, (per6 P j m).2, τ_per', cell_per']

/-! ### Coordinates -/

theorem pnt_re_im {h : Prop} [Decidable h] {a b : ℝ} :
    (pnt h a b).re = (if h then a else b) ∧ (pnt h a b).im = (if h then b else a) := by
  unfold pnt; split <;> exact ⟨rfl, rfl⟩

theorem pnt_inj {h : Prop} [Decidable h] {a b a' b' : ℝ} : pnt h a b = pnt h a' b' ↔ a = a' ∧ b = b' := by
  unfold pnt; split
  · exact Complex.ext_iff
  · rw [Complex.ext_iff]; exact and_comm

theorem pnt_cross {h h' : Prop} [Decidable h] [Decidable h'] (d : ¬(h ↔ h')) {a b a' b' : ℝ} :
    pnt h a b = pnt h' a' b' ↔ a = b' ∧ b = a' := by
  unfold pnt
  by_cases c : h
  · have c' : ¬h' := fun x => d ⟨fun _ => x, fun _ => c⟩
    rw [if_pos c, if_neg c', Complex.ext_iff]
  · have c' : h' := by_contra fun x => d ⟨fun y => absurd y c, fun y => absurd y x⟩
    rw [if_neg c, if_pos c', Complex.ext_iff]; exact and_comm

theorem pnt_congr {h h' : Prop} [Decidable h] [Decidable h'] (e : h ↔ h') (a b : ℝ) : pnt h a b = pnt h' a b := by
  unfold pnt
  by_cases c : h
  · rw [if_pos c, if_pos (e.1 c)]
  · rw [if_neg c, if_neg (fun x => c (e.2 x))]

theorem form_edge (d : ℝ) (j : ℤ) (c : ¬Conn P j) (l : ℝ) :
    S P (own P j - 1) + (l : ℂ) * U P (own P j) + ((d * ρ P (own P j) : ℝ) : ℂ) * Nv P (own P j)
      = pnt (Hor P j) ((along P j : ℝ) + sgl P j * l) ((across P j : ℝ) + d * unit P * off P j) := by
  have hh : Hor P j ↔ H P (own P j) % 2 = 0 := by unfold Hor; rw [if_neg c]
  have bb : base P j = P.site (cell P (own P j - 1)) := by unfold base; rw [if_neg c]
  have s1 : sgl P j = eps (H P (own P j)) := by unfold sgl; rw [if_neg c]
  have s2 : off P j = ρn P (own P j) := by unfold off; rw [if_neg c]
  unfold along across Nv ρ
  rw [U_axis, S_eq, ← bb, s1, s2]
  by_cases e : H P (own P j) % 2 = 0
  · have h := hh.2 e
    simp only [e, if_true, h]
    apply Complex.ext <;> simp [pnt] <;> ring
  · have h : ¬Hor P j := fun x => e (hh.1 x)
    simp only [e, if_false, h]
    apply Complex.ext <;> simp [pnt] <;> ring

theorem form_conn (d : ℝ) (j : ℤ) (c : Conn P j) (l : ℝ) :
    S P (own P j) + (l : ℂ) * Nv P (own P j) + ((d * ξ P (own P j) : ℝ) : ℂ) * U P (own P j)
      = pnt (Hor P j) ((along P j : ℝ) + sgl P j * l) ((across P j : ℝ) + d * unit P * off P j) := by
  have hh : Hor P j ↔ H P (own P j) % 2 = 1 := by unfold Hor; rw [if_pos c]
  have bb : base P j = P.site (cell P (own P j)) := by unfold base; rw [if_pos c]
  have s1 : sgl P j = 1 := by unfold sgl; rw [if_pos c]
  have s2 : off P j = eps (H P (own P j)) * ξn P (own P j) := by unfold off; rw [if_pos c]
  unfold along across Nv ξ
  rw [U_axis, S_eq, ← bb, s1, s2]
  by_cases e : H P (own P j) % 2 = 0
  · have h : ¬Hor P j := fun x => by have := hh.1 x; omega
    simp only [e, if_true, h, if_false]
    apply Complex.ext <;> simp [pnt] <;> ring
  · have h := hh.2 (by omega)
    simp only [e, if_false, h, if_true]
    apply Complex.ext <;> simp [pnt] <;> ring

theorem lim_affine (d : ℝ) (j : ℤ) (x : ℝ) : lim P d j x = lim P d j 0 + x * (lim P d j 1 - lim P d j 0) := by
  unfold lim
  by_cases a : j % 6 = 0 <;> by_cases b : τ P (j/6) = 0 <;> by_cases c : τ P (j/6) = 1 ∨ τ P (j/6) = -1 <;>
    by_cases e : j % 6 = 2 <;> simp only [a, b, c, e, if_true, if_false, show ((2:ℤ) = 0) = False by simp] <;> ring

/-- a straight piece, in coordinates -/
theorem form (d : ℝ) (j : ℤ) (h : ¬Arc P j) (x : ℝ) :
    g P d j x = pnt (Hor P j) ((along P j : ℝ) + sgl P j * lim P d j x) ((across P j : ℝ) + d * unit P * off P j) := by
  have s := (sj_zero P j).2 h
  have e : ∀ x : ℝ, x = 0 ∨ x = 1 → Vj P d (j + if x = 0 then 0 else 1)
      = pnt (Hor P j) ((along P j : ℝ) + sgl P j * lim P d j x) ((across P j : ℝ) + d * unit P * off P j) := by
    intro x hx
    rw [ends P d j s x hx]
    split
    · rename_i c; exact form_conn P d j c _
    · rename_i c; exact form_edge P d j c _
  have e0 := e 0 (Or.inl rfl)
  have e1 := e 1 (Or.inr rfl)
  rw [if_pos rfl, add_zero] at e0
  rw [if_neg one_ne_zero] at e1
  unfold g
  rw [if_pos s, e0, e1, lim_affine P d j x]
  unfold pnt
  split <;> apply Complex.ext <;> simp <;> ring

/-! ### The sizes of the offsets -/

theorem sizes (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (q : ℤ) :
    0 < d * unit P ∧ d * unit P ≤ 1/1200 ∧ 5 * (d * unit P) ≤ d * ρ P q ∧ d * ρ P q ≤ 1/40
      ∧ 10 * (d * unit P) ≤ d * ξ P q ∧ d * ξ P q ≤ 1/40 := by
  have u := unit_pos P
  have du : 0 < d * unit P := mul_pos d0 u
  have us : d * unit P ≤ 1/1200 := le_trans (mul_le_of_le_one_left u.le d1) (unit_small P)
  have big : ∀ k : ℕ, 10 ≤ k ∨ 5 ≤ k → k ≤ 10 * n → d * (k * unit P) ≤ 1/40 := fun k _ hk => by
    have : (k:ℝ) ≤ 10 * n := by exact_mod_cast hk
    have a := mul_le_mul_of_nonneg_left this du.le
    have b := unit_mul P
    have e : d * unit P * (10 * n) = d / 40 := by linear_combination (d/40) * b
    calc d * (k * unit P) = d * unit P * k := by ring
      _ ≤ d * unit P * (10 * n) := a
      _ = d / 40 := e
      _ ≤ 1/40 := by linarith
  have r := ρn_bounds P q
  have x := ξn_bounds P q
  refine ⟨du, us, ?_, big _ (Or.inr r.1) r.2.1, ?_, big _ (Or.inl x.1) x.2.1⟩
  · have : (5:ℝ) ≤ ρn P q := by exact_mod_cast r.1
    have := mul_le_mul_of_nonneg_left this du.le
    unfold ρ; nlinarith
  · have : (10:ℝ) ≤ ξn P q := by exact_mod_cast x.1
    have := mul_le_mul_of_nonneg_left this du.le
    unfold ξ; nlinarith

theorem eps_cases (H : ℤ) : (eps H : ℝ) = 1 ∨ (eps H : ℝ) = -1 := by unfold eps; split <;> simp

/-! ### The values of `lim` at the two ends -/

theorem lim0 (d : ℝ) (j : ℤ) (p : j % 6 = 0) : lim P d j 0 = 1/2 ∧
    lim P d j 1 = if τ P (j/6) = 0 then 1 else if τ P (j/6) = 1 ∨ τ P (j/6) = -1
      then 1 + ((eps (H P (j/6)) : ℝ) * (d * ρ P (j/6+1)) - d * unit P) else 1 + (d * ξ P (j/6) - d * unit P) := by
  constructor <;> unfold lim <;> simp only [p, if_true] <;> ring

theorem limS (d : ℝ) (j : ℤ) (p : j % 6 ≠ 0) (t : τ P (j/6) = 0) (x : ℝ) :
    lim P d j x = (((j % 6 : ℤ) : ℝ) - 1 + x) / 10 := by
  unfold lim; simp only [if_neg p, if_pos t]

theorem limC (d : ℝ) (j : ℤ) (p : j % 6 ≠ 0) (t : τ P (j/6) = 1 ∨ τ P (j/6) = -1) (x : ℝ) :
    lim P d j x = ((eps (H P (j/6+1)) : ℝ) * (d * ρ P (j/6)) + d * unit P) + (((j % 6 : ℤ) : ℝ) - 2 + x) / 4
      * (1/2 - ((eps (H P (j/6+1)) : ℝ) * (d * ρ P (j/6)) + d * unit P)) := by
  unfold lim; simp only [if_neg p, if_neg (show τ P (j/6) ≠ 0 by omega), if_pos t]

theorem limK (d : ℝ) (j : ℤ) (c : Conn P j) (x : ℝ) :
    lim P d j x = (d * ρ P (j/6) + (if ρn P (j/6) < ρn P (j/6+1) then 1 else -1) * (d * unit P))
      + x * ((d * ρ P (j/6+1) - (if ρn P (j/6) < ρn P (j/6+1) then 1 else -1) * (d * unit P))
        - (d * ρ P (j/6) + (if ρn P (j/6) < ρn P (j/6+1) then 1 else -1) * (d * unit P))) := by
  obtain ⟨t, p⟩ := c
  unfold lim; simp only [if_neg (show j % 6 ≠ 0 by omega), if_neg (show τ P (j/6) ≠ 0 by omega),
    if_neg (show ¬(τ P (j/6) = 1 ∨ τ P (j/6) = -1) by omega), if_pos p]

theorem limR (d : ℝ) (j : ℤ) (p : j % 6 ≠ 0) (t : τ P (j/6) = 2 ∨ τ P (j/6) = -2) (p2 : j % 6 ≠ 2) (x : ℝ) :
    lim P d j x = (d * unit P - d * ξ P (j/6)) + (((j % 6 : ℤ) : ℝ) - 4 + x) / 2
      * (1/2 - (d * unit P - d * ξ P (j/6))) := by
  unfold lim; simp only [if_neg p, if_neg (show τ P (j/6) ≠ 0 by omega),
    if_neg (show ¬(τ P (j/6) = 1 ∨ τ P (j/6) = -1) by omega), if_neg p2]

/-- the kinds of straight pieces -/
theorem kinds (j : ℤ) (h : ¬Arc P j) : Conn P j ∨ (¬Conn P j ∧ (j % 6 = 0 ∨ (j % 6 ≠ 0 ∧ τ P (j/6) = 0)
    ∨ (2 ≤ j % 6 ∧ (τ P (j/6) = 1 ∨ τ P (j/6) = -1)) ∨ (4 ≤ j % 6 ∧ (τ P (j/6) = 2 ∨ τ P (j/6) = -2)))) := by
  by_cases c : Conn P j
  · exact Or.inl c
  refine Or.inr ⟨c, ?_⟩
  unfold Arc at h; unfold Conn at c
  have := τ_cases P (j/6)
  omega

/-- every straight piece has positive length on its line -/
theorem lim_lt (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (h : ¬Arc P j) (c : ¬Conn P j) :
    lim P d j 0 < lim P d j 1 := by
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  rcases kinds P j h with k | ⟨-, k⟩
  · exact absurd k c
  rcases k with p | ⟨p, t⟩ | ⟨p, t⟩ | ⟨p, t⟩
  · obtain ⟨a, b⟩ := lim0 P d j p
    rw [a, b]
    split_ifs
    · norm_num
    · rcases eps_cases (H P (j/6)) with e | e <;> rw [e] <;> linarith
    · linarith
  · rw [limS P d j p t, limS P d j p t]; linarith
  · have p0 : j % 6 ≠ 0 := by omega
    rw [limC P d j p0 t, limC P d j p0 t]
    have : (eps (H P (j/6+1)) : ℝ) * (d * ρ P (j/6)) + d * unit P < 1/2 := by
      rcases eps_cases (H P (j/6+1)) with e | e <;> rw [e] <;> linarith
    nlinarith
  · have p0 : j % 6 ≠ 0 := by omega
    have p2 : j % 6 ≠ 2 := by omega
    rw [limR P d j p0 t p2, limR P d j p0 t p2]
    nlinarith

theorem lim_inj (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (h : ¬Arc P j) {x y : ℝ}
    (e : lim P d j x = lim P d j y) : x = y := by
  have ne : lim P d j 1 - lim P d j 0 ≠ 0 := by
    by_cases c : Conn P j
    · obtain ⟨u0, -, -, -, -, -⟩ := sizes P d d0 d1 (j/6)
      rw [limK P d j c, limK P d j c]
      have ne := rev_ne P (j/6) c.1
      have r := ρn_bounds P (j/6)
      have r' := ρn_bounds P (j/6+1)
      unfold ρ
      split
      · rename_i l
        have : (ρn P (j/6) : ℝ) + 10 ≤ ρn P (j/6+1) := by exact_mod_cast (show ρn P (j/6) + 10 ≤ ρn P (j/6+1) by omega)
        have := mul_le_mul_of_nonneg_left this u0.le
        intro z; nlinarith
      · rename_i l
        have : (ρn P (j/6+1) : ℝ) + 10 ≤ ρn P (j/6) := by exact_mod_cast (show ρn P (j/6+1) + 10 ≤ ρn P (j/6) by omega)
        have := mul_le_mul_of_nonneg_left this u0.le
        intro z; nlinarith
    · exact (sub_pos.2 (lim_lt P d d0 d1 j h c)).ne'
  rw [lim_affine P d j x, lim_affine P d j y] at e
  exact mul_right_cancel₀ ne (add_left_cancel e)

end Sharp
end Lattice
