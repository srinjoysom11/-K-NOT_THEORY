/- Two straight pieces of the all-sharp curve with the same shadow. -/
import Lattice.SharpPieces

open Ropelength Real Set

namespace Lattice
namespace Sharp

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-- the two points are the same point of the chain of pieces, or a crossing of two perpendicular straight pieces
whose levels differ by at least 1 -/
def Res (j : ℤ) (x : ℝ) (j' : ℤ) (y : ℝ) : Prop :=
  (∃ m : ℤ, j' = j + m * Nn P ∧ y = x) ∨ (∃ m : ℤ, j' = j + 1 + m * Nn P ∧ x = 1 ∧ y = 0) ∨
  (∃ m : ℤ, j = j' + 1 + m * Nn P ∧ x = 0 ∧ y = 1) ∨
  (¬Arc P j ∧ ¬Arc P j' ∧ ¬(Hor P j ↔ Hor P j') ∧ 2 ≤ |Mj P j - Mj P j'| ∧ x ∈ Ioo (0:ℝ) 1 ∧ y ∈ Ioo (0:ℝ) 1)

theorem Res_symm {j j' : ℤ} {x y : ℝ} (h : Res P j x j' y) : Res P j' y j x := by
  rcases h with ⟨m, a, b⟩ | ⟨m, a, b, c⟩ | ⟨m, a, b, c⟩ | ⟨a, b, c, d, e, f⟩
  · refine Or.inl ⟨-m, ?_, b.symm⟩
    rw [a, neg_mul]; ring
  · exact Or.inr (Or.inr (Or.inl ⟨m, a, c, b⟩))
  · exact Or.inr (Or.inl ⟨m, a, c, b⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨b, a, fun h => c h.symm, by rwa [abs_sub_comm], f, e⟩))

/-! ### Which numbers are not on a line -/

/-- `t` is not an integer plus an offset -/
def Clear (d t : ℝ) : Prop := ∀ s k : ℤ, Off P k → t ≠ s + d * unit P * k

theorem off_neg {k : ℤ} (h : Off P k) : Off P (-k) := by unfold Off at h ⊢; omega

theorem off_mul (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) {k : ℤ} (h : Off P k) : |d * unit P * k| ≤ 1/40 :=
  (off_small P h d0.le d1).trans (by linarith)

theorem off_inj (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) {B B' k k' : ℤ} (h : Off P k) (h' : Off P k')
    (e : (B:ℝ) + d * unit P * k = B' + d * unit P * k') : B = B' ∧ k = k' := by
  have a := off_mul P d d0 d1 h
  have b := off_mul P d d0 d1 h'
  have s : |d * unit P * ((k:ℝ) - k')| < 1 := by
    rw [mul_sub]; refine (abs_sub _ _).trans_lt (by linarith)
  obtain ⟨x, y⟩ := int_add_small (B - B') (d * unit P * ((k:ℝ) - k')) (by push_cast; linear_combination e) s
  have du : d * unit P ≠ 0 := (mul_pos d0 (unit_pos P)).ne'
  have : (k:ℝ) = k' := by
    have := (mul_eq_zero.1 y).resolve_left du
    linarith
  exact ⟨by omega, by exact_mod_cast this⟩

theorem clear_mid (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (t : ℝ) (n0 : ℤ) (a : 1/20 ≤ |t - n0|)
    (b : |t - n0| ≤ 19/20) : Clear P d t := by
  intro s k hk e
  have small := off_mul P d d0 d1 hk
  have e' : t - n0 = ((s - n0 : ℤ) : ℝ) + d * unit P * k := by rw [e]; push_cast; ring
  rw [e'] at a b
  rcases eq_or_ne (s - n0) 0 with z | z
  · rw [z, Int.cast_zero, zero_add] at a; linarith
  · have : (1:ℝ) ≤ |((s - n0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs z
    have := abs_sub_abs_le_abs_sub (((s - n0 : ℤ)) : ℝ) (-(d * unit P * k))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith

theorem clear_unit (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (t : ℝ) (n0 m : ℤ) (e0 : t = n0 + d * unit P * m)
    (md : m = 0 ∨ m % 5 ≠ 0) (mb : -(10 * n + 1 : ℤ) ≤ m ∧ m ≤ 10 * n + 1) : Clear P d t := by
  intro s k hk e
  have u := unit_pos P
  have du : 0 < d * unit P := mul_pos d0 u
  have hk' := hk
  obtain ⟨k0, k5, k1, k2⟩ := hk'
  have small : |d * unit P * ((m:ℝ) - k)| < 1 := by
    have a := off_mul P d d0 d1 hk
    have b : |(m:ℝ)| ≤ 10 * n + 1 := by
      rw [abs_le]; exact ⟨by exact_mod_cast mb.1, by exact_mod_cast mb.2⟩
    have c : d * unit P * |(m:ℝ)| ≤ 1/2 := by
      have := mul_le_mul_of_nonneg_left b du.le
      have um := unit_mul P
      have us := unit_small P
      have e : d * unit P * (10 * n + 1) = d / 40 + d * unit P := by linear_combination (d/40) * um
      have : d * unit P ≤ 1/1200 := le_trans (mul_le_of_le_one_left u.le d1) us
      linarith
    rw [mul_sub]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul (d * unit P) m, abs_of_pos du]; linarith
  obtain ⟨x, y⟩ := int_add_small (n0 - s) (d * unit P * ((m:ℝ) - k)) (by push_cast; linear_combination e - e0) small
  have : (m:ℝ) = k := by
    have := (mul_eq_zero.1 y).resolve_left du.ne'
    linarith
  have mk : m = k := by exact_mod_cast this
  rcases md with z | z
  · exact k0 (mk ▸ z)
  · exact z (mk ▸ k5)

theorem clear_between (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (t : ℝ) (a : 1/20 ≤ t) (b : t ≤ 19/20) : Clear P d t := by
  refine clear_mid P d d0 d1 t 0 ?_ ?_ <;> rw [Int.cast_zero, sub_zero, abs_of_nonneg (by linarith)] <;> assumption

theorem eρ (d : ℝ) (q : ℤ) : d * ρ P q = d * unit P * ((ρn P q : ℤ) : ℝ) := by unfold ρ; push_cast; ring
theorem eξ (d : ℝ) (q : ℤ) : d * ξ P q = d * unit P * ((ξn P q : ℤ) : ℝ) := by unfold ξ; push_cast; ring
theorem eps_int (H : ℤ) : eps H = 1 ∨ eps H = -1 := by unfold eps; split <;> simp

/-- a point a fraction `w` of the way from `γ` to `1/2` -/
theorem mix (γ w : ℝ) (g0 : -(1/40) ≤ γ) (g1 : γ ≤ 1/20) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    γ ≤ γ + w * (1/2 - γ) ∧ γ + w * (1/2 - γ) ≤ 1/2 := by
  have a : 0 ≤ 1/2 - γ := by linarith
  have b := mul_nonneg w0 a
  have c := mul_le_mul_of_nonneg_right w1 a
  constructor <;> linarith

theorem mix_mid (γ w : ℝ) (g0 : -(1/40) ≤ γ) (g1 : γ ≤ 1/20) (w0 : 1/4 ≤ w) (w1 : w ≤ 1) :
    1/20 ≤ γ + w * (1/2 - γ) ∧ γ + w * (1/2 - γ) ≤ 19/20 := by
  have a : 0 ≤ 1/2 - γ := by linarith
  have c := mul_le_mul_of_nonneg_right w1 a
  have e := mul_le_mul_of_nonneg_right w0 a
  constructor <;> linarith

theorem end_clear_conn (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (c : Conn P j) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    Clear P d (lim P d j x) := by
  have r := ρn_bounds P (j/6)
  have r' := ρn_bounds P (j/6+1)
  have xb := ξn_bounds P (j/6)
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  rw [limK P d j c]
  have s : ∀ (σ : ℤ), σ = 1 ∨ σ = -1 → ∀ q, q = j/6 ∨ q = j/6+1 → Clear P d (d * ρ P q + σ * (d * unit P)) := by
    intro σ hσ q hq
    have rq := ρn_bounds P q
    refine clear_unit P d d0 d1 _ 0 (ρn P q + σ) (by rw [eρ P]; push_cast; ring) (by omega) (by omega)
  have sg : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (if ρn P (j/6) < ρn P (j/6+1) then (1:ℝ) else -1) = σ := by
    split
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  obtain ⟨σ, hσ, es⟩ := sg
  rw [es]
  rcases hx with rfl | rfl
  · rw [zero_mul, add_zero]; exact s σ hσ _ (Or.inl rfl)
  · have := s (-σ) (by omega) (j/6+1) (Or.inr rfl)
    push_cast at this
    convert this using 1; ring

theorem end_clear_in (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (p : j % 6 = 0) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    Clear P d (lim P d j x) := by
  have r := ρn_bounds P (j/6)
  have r' := ρn_bounds P (j/6+1)
  have xb := ξn_bounds P (j/6)
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  have half : Clear P d (1/2) := clear_mid P d d0 d1 _ 0 (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  obtain ⟨a, b⟩ := lim0 P d j p
  rcases hx with rfl | rfl
  · rw [a]; exact half
  rw [b]
  split_ifs with t0 t1
  · exact clear_unit P d d0 d1 _ 1 0 (by simp) (Or.inl rfl) (by omega)
  · rcases eps_int (H P (j/6)) with e | e <;> rw [e, eρ P]
    · exact clear_unit P d d0 d1 _ 1 (ρn P (j/6+1) - 1) (by push_cast; ring) (by omega) (by omega)
    · exact clear_unit P d d0 d1 _ 1 (-(ρn P (j/6+1) : ℤ) - 1) (by push_cast; ring) (by omega) (by omega)
  · rw [eξ P]
    exact clear_unit P d d0 d1 _ 1 (ξn P (j/6) - 1) (by push_cast; ring) (by omega) (by omega)

theorem end_clear_straight (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (p : j % 6 ≠ 0) (t : τ P (j/6) = 0) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    Clear P d (lim P d j x) := by
  have r := ρn_bounds P (j/6)
  have r' := ρn_bounds P (j/6+1)
  have xb := ξn_bounds P (j/6)
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  have between : ∀ t : ℝ, 1/20 ≤ t → t ≤ 19/20 → Clear P d t := fun t a b => clear_between P d d0 d1 t a b
  rw [limS P d j p t]
  have l : j % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
  have g0 : 0 ≤ j % 6 := Int.emod_nonneg _ (by omega)
  have c1 : (1:ℝ) ≤ ((j % 6 : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ j % 6 by omega)
  have c5 : ((j % 6 : ℤ) : ℝ) ≤ 5 := by exact_mod_cast (show j % 6 ≤ 5 by omega)
  by_cases z : j % 6 = 1 ∧ x = 0
  · rw [z.1, z.2]
    exact clear_unit P d d0 d1 _ 0 0 (by simp) (Or.inl rfl) (by omega)
  have : (1:ℝ) ≤ ((j % 6 : ℤ) : ℝ) - 1 + x := by
    rcases hx with rfl | rfl
    · have : 2 ≤ j % 6 := by
        by_contra c
        exact z ⟨by omega, rfl⟩
      have : (2:ℝ) ≤ ((j % 6 : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    · linarith
  have : x ≤ 1 := by rcases hx with rfl | rfl <;> norm_num
  exact between _ (by linarith) (by linarith)

theorem end_clear_corner (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (p : 2 ≤ j % 6) (t : τ P (j/6) = 1 ∨ τ P (j/6) = -1) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    Clear P d (lim P d j x) := by
  have r := ρn_bounds P (j/6)
  have r' := ρn_bounds P (j/6+1)
  have xb := ξn_bounds P (j/6)
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  have between : ∀ t : ℝ, 1/20 ≤ t → t ≤ 19/20 → Clear P d t := fun t a b => clear_between P d d0 d1 t a b
  have p0 : j % 6 ≠ 0 := by omega
  have l : j % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
  rw [limC P d j p0 t]
  set γ : ℝ := (eps (H P (j/6+1)) : ℝ) * (d * ρ P (j/6)) + d * unit P with hγ
  have γb : -(1/40) ≤ γ ∧ γ ≤ 1/20 := by
    rw [hγ]; rcases eps_int (H P (j/6+1)) with e | e <;> rw [e] <;> push_cast <;> constructor <;> linarith
  have c2 : (2:ℝ) ≤ ((j % 6 : ℤ) : ℝ) := by exact_mod_cast p
  have c5 : ((j % 6 : ℤ) : ℝ) ≤ 5 := by exact_mod_cast (show j % 6 ≤ 5 by omega)
  by_cases z : j % 6 = 2 ∧ x = 0
  · rw [z.1, z.2, show γ + (((2:ℤ):ℝ) - 2 + 0) / 4 * (1/2 - γ) = γ by push_cast; ring, hγ]
    rcases eps_int (H P (j/6+1)) with e | e <;> rw [e, eρ P]
    · exact clear_unit P d d0 d1 _ 0 (ρn P (j/6) + 1) (by push_cast; ring) (by omega) (by omega)
    · exact clear_unit P d d0 d1 _ 0 (-(ρn P (j/6) : ℤ) + 1) (by push_cast; ring) (by omega) (by omega)
  have w : (1:ℝ) ≤ ((j % 6 : ℤ) : ℝ) - 2 + x ∧ ((j % 6 : ℤ) : ℝ) - 2 + x ≤ 4 := by
    rcases hx with rfl | rfl
    · have : 3 ≤ j % 6 := by
        by_contra c
        exact z ⟨by omega, rfl⟩
      have : (3:ℝ) ≤ ((j % 6 : ℤ) : ℝ) := by exact_mod_cast this
      constructor <;> linarith
    · constructor <;> linarith
  obtain ⟨w1, w4⟩ := w
  have m := mix_mid γ ((((j % 6 : ℤ) : ℝ) - 2 + x) / 4) γb.1 γb.2 (by linarith) (by linarith)
  exact between _ m.1 m.2

theorem end_clear_rev (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (p : 4 ≤ j % 6) (t : τ P (j/6) = 2 ∨ τ P (j/6) = -2) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    Clear P d (lim P d j x) := by
  have r := ρn_bounds P (j/6)
  have r' := ρn_bounds P (j/6+1)
  have xb := ξn_bounds P (j/6)
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  have between : ∀ t : ℝ, 1/20 ≤ t → t ≤ 19/20 → Clear P d t := fun t a b => clear_between P d d0 d1 t a b
  have p0 : j % 6 ≠ 0 := by omega
  have p2 : j % 6 ≠ 2 := by omega
  have l : j % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
  rw [limR P d j p0 t p2]
  set γ : ℝ := d * unit P - d * ξ P (j/6) with hγ
  have γb : -(1/40) ≤ γ ∧ γ ≤ 1/20 := by rw [hγ]; constructor <;> linarith
  have c4 : (4:ℝ) ≤ ((j % 6 : ℤ) : ℝ) := by exact_mod_cast p
  have c5 : ((j % 6 : ℤ) : ℝ) ≤ 5 := by exact_mod_cast (show j % 6 ≤ 5 by omega)
  by_cases z : j % 6 = 4 ∧ x = 0
  · rw [z.1, z.2, show γ + (((4:ℤ):ℝ) - 4 + 0) / 2 * (1/2 - γ) = γ by push_cast; ring, hγ, eξ P]
    exact clear_unit P d d0 d1 _ 0 (1 - (ξn P (j/6) : ℤ)) (by push_cast; ring) (by omega) (by omega)
  have w : (1:ℝ) ≤ ((j % 6 : ℤ) : ℝ) - 4 + x ∧ ((j % 6 : ℤ) : ℝ) - 4 + x ≤ 2 := by
    rcases hx with rfl | rfl
    · have : 5 ≤ j % 6 := by
        by_contra c
        exact z ⟨by omega, rfl⟩
      have : (5:ℝ) ≤ ((j % 6 : ℤ) : ℝ) := by exact_mod_cast this
      constructor <;> linarith
    · constructor <;> linarith
  obtain ⟨w1, w2⟩ := w
  have m := mix_mid γ ((((j % 6 : ℤ) : ℝ) - 4 + x) / 2) γb.1 γb.2 (by linarith) (by linarith)
  exact between _ m.1 m.2

/-- the ends of the straight pieces are not on any line -/
theorem end_clear (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (h : ¬Arc P j) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    Clear P d (lim P d j x) := by
  rcases kinds P j h with c | ⟨-, p | ⟨p, t⟩ | ⟨p, t⟩ | ⟨p, t⟩⟩
  · exact end_clear_conn P d d0 d1 j c x hx
  · exact end_clear_in P d d0 d1 j p x hx
  · exact end_clear_straight P d d0 d1 j p t x hx
  · exact end_clear_corner P d d0 d1 j p t x hx
  · exact end_clear_rev P d d0 d1 j p t x hx

/-- moving a clear number along the axis keeps it clear -/
theorem clear_along (d : ℝ) (t : ℝ) (h : Clear P d t) (a : ℤ) (j : ℤ) : Clear P d ((a:ℝ) + sgl P j * t) := by
  intro s k hk e
  rcases sgl_cases P j with c | c <;> rw [c] at e <;> push_cast at e
  · exact h (s - a) k hk (by push_cast; linear_combination e)
  · exact h (a - s) (-k) (off_neg P hk) (by push_cast; linear_combination -e)

theorem lim_mono (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (h : ¬Arc P j) (c : ¬Conn P j) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : lim P d j 0 ≤ lim P d j x ∧ lim P d j x ≤ lim P d j 1 := by
  have := lim_lt P d d0 d1 j h c
  rw [lim_affine P d j x]
  constructor <;> nlinarith [hx.1, hx.2]

/-! ### Where a piece is -/

theorem across_eq (j : ℤ) : across P j
    = if Hor P j then (P.site (cell P (j/6))).2 else (P.site (cell P (j/6))).1 := by
  have key : base P j = P.site (cell P (j/6)) ∨ (¬Conn P j ∧ j % 6 = 0) := by
    unfold base own
    by_cases c : Conn P j
    · left; rw [if_pos c, if_pos (Or.inr c)]
    · rw [if_neg c]
      by_cases p : j % 6 = 0
      · exact Or.inr ⟨c, p⟩
      · left; rw [if_neg (show ¬(j % 6 = 0 ∨ Conn P j) by tauto), add_sub_cancel_right]
  unfold across
  rcases key with k | ⟨c, p⟩
  · rw [k]
  have o : own P j = j/6 := by unfold own; rw [if_pos (Or.inl p)]
  have hh : Hor P j ↔ H P (j/6) % 2 = 0 := by unfold Hor; rw [if_neg c, o]
  have bb : base P j = P.site (cell P (j/6 - 1)) := by unfold base; rw [if_neg c, o]
  have s := S_succ P (j/6 - 1)
  rw [sub_add_cancel, U_axis, S_eq, S_eq, ← bb] at s
  by_cases e : H P (j/6) % 2 = 0
  · have h := hh.2 e
    rw [if_pos h, if_pos h]
    have := congrArg Complex.im s
    simp [e] at this
    exact_mod_cast this.symm
  · have h : ¬Hor P j := fun x => e (hh.1 x)
    rw [if_neg h, if_neg h]
    have := congrArg Complex.re s
    simp [e] at this
    exact_mod_cast this.symm

theorem along_eq (j : ℤ) : along P j
    = (if Hor P j then (P.site (cell P (j/6))).1 else (P.site (cell P (j/6))).2)
      - if j % 6 = 0 then sgl P j else 0 := by
  unfold along
  by_cases p : j % 6 = 0
  · have c : ¬Conn P j := fun c => by have := c.2; omega
    have o : own P j = j/6 := by unfold own; rw [if_pos (Or.inl p)]
    have hh : Hor P j ↔ H P (j/6) % 2 = 0 := by unfold Hor; rw [if_neg c, o]
    have bb : base P j = P.site (cell P (j/6 - 1)) := by unfold base; rw [if_neg c, o]
    have s1 : sgl P j = eps (H P (j/6)) := by unfold sgl; rw [if_neg c, o]
    have s := S_succ P (j/6 - 1)
    rw [sub_add_cancel, U_axis, S_eq, S_eq, ← bb] at s
    rw [if_pos p, s1]
    by_cases e : H P (j/6) % 2 = 0
    · have h := hh.2 e
      rw [if_pos h, if_pos h]
      have := congrArg Complex.re s
      simp [e] at this
      have : (P.site (cell P (j/6))).1 = (base P j).1 + eps (H P (j/6)) := by exact_mod_cast this
      omega
    · have h : ¬Hor P j := fun x => e (hh.1 x)
      rw [if_neg h, if_neg h]
      have := congrArg Complex.im s
      simp [e] at this
      have : (P.site (cell P (j/6))).2 = (base P j).2 + eps (H P (j/6)) := by exact_mod_cast this
      omega
  · have : base P j = P.site (cell P (j/6)) := by
      unfold base own
      by_cases c : Conn P j
      · rw [if_pos c, if_pos (Or.inr c)]
      · rw [if_neg c, if_neg (show ¬(j % 6 = 0 ∨ Conn P j) by tauto), add_sub_cancel_right]
    rw [if_neg p, sub_zero, this]

theorem near_conn (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (c : Conn P j) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    |lim P d j x - (if j % 6 = 0 then 1 else 0)| ≤ 1/2 := by
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  have p : j % 6 ≠ 0 := by have := c.2; omega
  rw [if_neg p, sub_zero, limK P d j c, abs_le]
  rcases hx with rfl | rfl <;> split <;> constructor <;> linarith

theorem near_in (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (p : j % 6 = 0) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    |lim P d j x - (if j % 6 = 0 then 1 else 0)| ≤ 1/2 := by
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  obtain ⟨a, b⟩ := lim0 P d j p
  rw [if_pos p, abs_le]
  rcases hx with rfl | rfl
  · rw [a]; norm_num
  rw [b]
  split_ifs
  · norm_num
  · rcases eps_cases (H P (j/6)) with e | e <;> rw [e] <;> constructor <;> linarith
  · constructor <;> linarith

theorem near_straight (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (p : j % 6 ≠ 0) (t : τ P (j/6) = 0) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    |lim P d j x - (if j % 6 = 0 then 1 else 0)| ≤ 1/2 := by
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  have l : j % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
  have g0 : 0 ≤ j % 6 := Int.emod_nonneg _ (by omega)
  have c1 : (1:ℝ) ≤ ((j % 6 : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ j % 6 by omega)
  have c5 : ((j % 6 : ℤ) : ℝ) ≤ 5 := by exact_mod_cast (show j % 6 ≤ 5 by omega)
  rw [if_neg p, sub_zero, limS P d j p t, abs_le]
  rcases hx with rfl | rfl <;> constructor <;> linarith

theorem near_corner (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (p : 2 ≤ j % 6) (t : τ P (j/6) = 1 ∨ τ P (j/6) = -1) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    |lim P d j x - (if j % 6 = 0 then 1 else 0)| ≤ 1/2 := by
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  have p0 : j % 6 ≠ 0 := by omega
  have l : j % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
  have c2 : (2:ℝ) ≤ ((j % 6 : ℤ) : ℝ) := by exact_mod_cast p
  have c5 : ((j % 6 : ℤ) : ℝ) ≤ 5 := by exact_mod_cast (show j % 6 ≤ 5 by omega)
  rw [if_neg p0, sub_zero, limC P d j p0 t, abs_le]
  set γ : ℝ := (eps (H P (j/6+1)) : ℝ) * (d * ρ P (j/6)) + d * unit P with hγ
  have γb : -(1/40) ≤ γ ∧ γ ≤ 1/20 := by
    rw [hγ]; rcases eps_cases (H P (j/6+1)) with e | e <;> rw [e] <;> constructor <;> linarith
  obtain ⟨g1, g2⟩ := γb
  have w : 0 ≤ (((j % 6 : ℤ) : ℝ) - 2 + x) / 4 ∧ (((j % 6 : ℤ) : ℝ) - 2 + x) / 4 ≤ 1 := by
    rcases hx with rfl | rfl <;> constructor <;> linarith
  obtain ⟨m1, m2⟩ := mix γ _ g1 g2 w.1 w.2
  constructor <;> linarith

theorem near_rev (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (p : 4 ≤ j % 6) (t : τ P (j/6) = 2 ∨ τ P (j/6) = -2) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    |lim P d j x - (if j % 6 = 0 then 1 else 0)| ≤ 1/2 := by
  obtain ⟨u0, u1, r0, r1, x0, x1⟩ := sizes P d d0 d1 (j/6)
  obtain ⟨-, -, r0', r1', -, -⟩ := sizes P d d0 d1 (j/6+1)
  have p0 : j % 6 ≠ 0 := by omega
  have p2 : j % 6 ≠ 2 := by omega
  have l : j % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
  have c4 : (4:ℝ) ≤ ((j % 6 : ℤ) : ℝ) := by exact_mod_cast p
  have c5 : ((j % 6 : ℤ) : ℝ) ≤ 5 := by exact_mod_cast (show j % 6 ≤ 5 by omega)
  rw [if_neg p0, sub_zero, limR P d j p0 t p2, abs_le]
  set γ : ℝ := d * unit P - d * ξ P (j/6) with hγ
  have γb : -(1/40) ≤ γ ∧ γ ≤ 1/20 := by rw [hγ]; constructor <;> linarith
  obtain ⟨g1, g2⟩ := γb
  have w : 0 ≤ (((j % 6 : ℤ) : ℝ) - 4 + x) / 2 ∧ (((j % 6 : ℤ) : ℝ) - 4 + x) / 2 ≤ 1 := by
    rcases hx with rfl | rfl <;> constructor <;> linarith
  obtain ⟨m1, m2⟩ := mix γ _ g1 g2 w.1 w.2
  constructor <;> linarith

theorem near (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (h : ¬Arc P j) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |lim P d j x - (if j % 6 = 0 then 1 else 0)| ≤ 1/2 := by
  have key : ∀ x : ℝ, x = 0 ∨ x = 1 → |lim P d j x - (if j % 6 = 0 then 1 else 0)| ≤ 1/2 := by
    intro x hx
    rcases kinds P j h with c | ⟨-, p | ⟨p, t⟩ | ⟨p, t⟩ | ⟨p, t⟩⟩
    · exact near_conn P d d0 d1 j c x hx
    · exact near_in P d d0 d1 j p x hx
    · exact near_straight P d d0 d1 j p t x hx
    · exact near_corner P d d0 d1 j p t x hx
    · exact near_rev P d d0 d1 j p t x hx
  have a := abs_le.1 (key 0 (Or.inl rfl))
  have b := abs_le.1 (key 1 (Or.inr rfl))
  rw [lim_affine P d j x, abs_le]
  obtain ⟨x0, x1⟩ := hx
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]

/-- a straight piece stays near the site of its cell, very near in the direction across it -/
theorem near_site (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j : ℤ) (h : ¬Arc P j) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |(g P d j x).re - (P.site (cell P (j/6))).1| ≤ (if Hor P j then 1/2 else 1/40) ∧
    |(g P d j x).im - (P.site (cell P (j/6))).2| ≤ (if Hor P j then 1/40 else 1/2) := by
  have a : ∀ s : ℤ, s = (if Hor P j then (P.site (cell P (j/6))).1 else (P.site (cell P (j/6))).2) →
      |(along P j : ℝ) + sgl P j * lim P d j x - s| ≤ 1/2 := by
    intro s hs
    have e : (along P j : ℝ) + sgl P j * lim P d j x - s
        = sgl P j * (lim P d j x - (if j % 6 = 0 then 1 else 0)) := by
      rw [along_eq, ← hs]; split <;> push_cast <;> ring
    have s1 : |(sgl P j : ℝ)| = 1 := by rcases sgl_cases P j with c | c <;> rw [c] <;> simp
    rw [e, abs_mul, s1, one_mul]
    exact near P d d0 d1 j h x hx
  have b : ∀ s : ℤ, s = (if Hor P j then (P.site (cell P (j/6))).2 else (P.site (cell P (j/6))).1) →
      |(across P j : ℝ) + d * unit P * off P j - s| ≤ 1/40 := by
    intro s hs
    rw [across_eq, ← hs, add_sub_cancel_left]
    exact off_mul P d d0 d1 (off_off P j)
  rw [form P d j h, pnt_re_im.1, pnt_re_im.2]
  by_cases c : Hor P j
  · simp only [c, if_true]
    exact ⟨a _ (by rw [if_pos c]), b _ (by rw [if_pos c])⟩
  · simp only [c, if_false]
    exact ⟨b _ (by rw [if_neg c]), a _ (by rw [if_neg c])⟩

theorem own_nc (j : ℤ) (h : ¬Conn P j) : own P j = if j % 6 = 0 then j/6 else j/6+1 := by
  unfold own; simp only [h, or_false]

/-! ### Perpendicular pieces of one cell do not meet -/

theorem corner_cross (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (c : ℤ) (t1 : τ P c = 1 ∨ τ P c = -1)
    (a b : ℤ) (x : ℝ) (ha : ¬Arc P a) (hb : ¬Arc P b) (ea : a/6 = c) (eb : b/6 = c) (pa : a % 6 = 0) (pb : b % 6 ≠ 0)
    (hx : x ∈ Icc (0:ℝ) 1)
    (e1 : (along P a : ℝ) + sgl P a * lim P d a x = (across P b : ℝ) + d * unit P * off P b) : False := by
  have nc : ∀ j, j/6 = c → ¬Conn P j := fun j hj k => by have := k.1; rw [hj] at this; omega
  have t0 : τ P c ≠ 0 := by omega
  have flip : ¬(H P (c+1) % 2 = 0 ↔ H P c % 2 = 0) := by rw [H_succ]; omega
  have p6 : ∀ j : ℤ, 0 ≤ j % 6 ∧ j % 6 < 6 := fun j => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hor : ∀ j : ℤ, ¬Conn P j → (Hor P j ↔ H P (own P j) % 2 = 0) := fun j h => by unfold Hor; rw [if_neg h]
  have own0 := own_nc P
  have ca := nc a ea
  have cb := nc b eb
  have ob : own P b = c+1 := by rw [own0 b cb, if_neg pb, eb]
  have oa : own P a = c := by rw [own0 a ca, if_pos pa, ea]
  have sa : sgl P a = eps (H P c) := by unfold sgl; rw [if_neg ca, oa]
  have kb : off P b = ρn P (c+1) := by unfold off; rw [if_neg cb, ob]
  have Ab : across P b = if Hor P a then (P.site (cell P c)).1 else (P.site (cell P c)).2 := by
    rw [across_eq, eb]
    have : Hor P b ↔ ¬Hor P a := by
      rw [hor a ca, hor b cb, oa, ob]; tauto
    by_cases k : Hor P a
    · rw [if_pos k, if_neg (fun z => this.1 z k)]
    · rw [if_neg k, if_pos (this.2 k)]
  have Aa : along P a = (if Hor P a then (P.site (cell P c)).1 else (P.site (cell P c)).2) - eps (H P c) := by
    rw [along_eq, ea, if_pos pa, sa]
  have top := (lim_mono P d d0 d1 a ha ca hx).2
  have l1 : lim P d a 1 = 1 + ((eps (H P c) : ℝ) * (d * ρ P (c+1)) - d * unit P) := by
    rw [(lim0 P d a pa).2, ea, if_neg t0, if_pos t1]
  have ρe : d * unit P * ((ρn P (c+1) : ℤ) : ℝ) = d * ρ P (c+1) := by unfold ρ; push_cast; ring
  rw [Aa, Ab, sa, kb, ρe] at e1
  obtain ⟨u0, -, -, -, -, -⟩ := sizes P d d0 d1 c
  have es : eps (H P c) = 1 ∨ eps (H P c) = -1 := by unfold eps; split <;> simp
  rcases es with s | s <;> rw [s] at e1 l1 <;> push_cast at e1 l1 <;> linarith

theorem rev_cross (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (c : ℤ) (t2 : τ P c = 2 ∨ τ P c = -2)
    (a b : ℤ) (y : ℝ) (hb : ¬Arc P b) (ea : a/6 = c) (eb : b/6 = c) (ka : Conn P a) (nb : ¬Conn P b)
    (hy : y ∈ Icc (0:ℝ) 1)
    (e2 : (across P a : ℝ) + d * unit P * off P a = (along P b : ℝ) + sgl P b * lim P d b y) : False := by
  have t0 : τ P c ≠ 0 := by omega
  have t1 : ¬(τ P c = 1 ∨ τ P c = -1) := by omega
  obtain ⟨-, -, -, epsn⟩ := rev_v P c t2
  have p6 : ∀ j : ℤ, 0 ≤ j % 6 ∧ j % 6 < 6 := fun j => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have own0 := own_nc P
  have par : H P (c+1) % 2 = H P c % 2 := by rw [H_succ]; omega
  have edges : ∀ j, j/6 = c → ¬Conn P j → (Hor P j ↔ H P c % 2 = 0) := fun j hj nc => by
    unfold Hor; rw [if_neg nc, own0 j nc, hj]
    split
    · rfl
    · rw [par]
  have conns : ∀ j, j/6 = c → Conn P j → (Hor P j ↔ H P c % 2 = 1) := fun j hj k => by
    unfold Hor own
    rw [if_pos k, if_pos (Or.inr k), hj]
  have oa : own P a = c := by unfold own; rw [if_pos (Or.inr ka), ea]
  have offa : off P a = eps (H P c) * ξn P c := by unfold off; rw [if_pos ka, oa]
  have flip : Hor P b ↔ ¬Hor P a := by
    rw [edges b eb nb, conns a ea ka]; omega
  have Aa : across P a = if Hor P b then (P.site (cell P c)).1 else (P.site (cell P c)).2 := by
    rw [across_eq, ea]
    by_cases k : Hor P a
    · rw [if_pos k, if_neg (fun z => flip.1 z k)]
    · rw [if_neg k, if_pos (flip.2 k)]
  have ξe : d * unit P * (off P a : ℝ) = (eps (H P c) : ℝ) * (d * ξ P c) := by
    rw [offa]; unfold ξ; push_cast; ring
  obtain ⟨u0, -, -, -, x0, -⟩ := sizes P d d0 d1 c
  have es : eps (H P c) = 1 ∨ eps (H P c) = -1 := by unfold eps; split <;> simp
  have Ab := along_eq P b
  rw [eb] at Ab
  by_cases zb : b % 6 = 0
  · have ob : own P b = c := by rw [own0 b nb, if_pos zb, eb]
    have sb : sgl P b = eps (H P c) := by unfold sgl; rw [if_neg nb, ob]
    have top := (lim_mono P d d0 d1 b hb nb hy).2
    have l1 : lim P d b 1 = 1 + (d * ξ P c - d * unit P) := by
      rw [(lim0 P d b zb).2, eb, if_neg t0, if_neg t1]
    rw [ξe, Aa, Ab, if_pos zb, sb] at e2
    rcases es with s | s <;> rw [s] at e2 <;> push_cast at e2 <;> linarith
  · have ob : own P b = c+1 := by rw [own0 b nb, if_neg zb, eb]
    have sb : sgl P b = -eps (H P c) := by unfold sgl; rw [if_neg nb, ob, epsn]
    have p2 : b % 6 ≠ 2 := fun k => nb ⟨by rw [eb]; exact t2, k⟩
    have p4 : 4 ≤ b % 6 := by
      have := p6 b
      unfold Arc at hb; rw [eb] at hb
      omega
    have bot := (lim_mono P d d0 d1 b hb nb hy).1
    have l0 : d * unit P - d * ξ P c ≤ lim P d b 0 := by
      rw [limR P d b zb (by rw [eb]; exact t2) p2, eb]
      have : (4:ℝ) ≤ ((b % 6 : ℤ) : ℝ) := by exact_mod_cast p4
      obtain ⟨-, u1, -, -, -, x1⟩ := sizes P d d0 d1 c
      nlinarith
    rw [ξe, Aa, Ab, if_neg zb, sub_zero, sb] at e2
    rcases es with s | s <;> rw [s] at e2 <;> push_cast at e2 <;> linarith

theorem same_cell (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (a b : ℤ) (ha : ¬Arc P a) (hb : ¬Arc P b) (e : a/6 = b/6)
    (perp : ¬(Hor P a ↔ Hor P b)) (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (eq : g P d a x = g P d b y) : False := by
  rw [form P d a ha, form P d b hb, pnt_cross perp] at eq
  obtain ⟨e1, e2⟩ := eq
  set c := a/6 with hc
  have hc' : b/6 = c := e.symm
  have p6 : ∀ j : ℤ, 0 ≤ j % 6 ∧ j % 6 < 6 := fun j => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  -- the axis of an edge piece
  have hor : ∀ j : ℤ, ¬Conn P j → (Hor P j ↔ H P (own P j) % 2 = 0) := fun j h => by unfold Hor; rw [if_neg h]
  have own0 : ∀ j : ℤ, ¬Conn P j → own P j = if j % 6 = 0 then j/6 else j/6+1 := fun j h => by
    unfold own; simp only [h, or_false]
  have t := τ_cases P c
  by_cases t0 : τ P c = 0
  · have key : ∀ j, j/6 = c → (Hor P j ↔ H P c % 2 = 0) := by
      intro j hj
      have nc : ¬Conn P j := fun k => by have := k.1; rw [hj] at this; omega
      rw [hor j nc, own0 j nc, hj]
      split
      · rfl
      · rw [H_succ, t0, add_zero]
    exact perp ((key a hc.symm).trans (key b hc').symm)
  by_cases t1 : τ P c = 1 ∨ τ P c = -1
  · have nc : ∀ j, j/6 = c → ¬Conn P j := fun j hj k => by have := k.1; rw [hj] at this; omega
    have flip : ¬(H P (c+1) % 2 = 0 ↔ H P c % 2 = 0) := by rw [H_succ]; omega
    have pa := p6 a
    have pb := p6 b
    by_cases za : a % 6 = 0 <;> by_cases zb : b % 6 = 0
    · apply perp
      rw [hor a (nc a hc.symm), hor b (nc b hc'), own0 a (nc a hc.symm), own0 b (nc b hc'), if_pos za, if_pos zb,
        hc', ← hc]
    · exact corner_cross P d d0 d1 c t1 a b x ha hb hc.symm hc' za zb hx e1
    · exact corner_cross P d d0 d1 c t1 b a y hb ha hc' hc.symm zb za hy e2.symm
    · apply perp
      rw [hor a (nc a hc.symm), hor b (nc b hc'), own0 a (nc a hc.symm), own0 b (nc b hc'), if_neg za, if_neg zb,
        hc', ← hc]
  have t2 : τ P c = 2 ∨ τ P c = -2 := by omega
  obtain ⟨-, -, -, epsn⟩ := rev_v P c t2
  have par : H P (c+1) % 2 = H P c % 2 := by rw [H_succ]; omega
  have edges : ∀ j, j/6 = c → ¬Conn P j → (Hor P j ↔ H P c % 2 = 0) := by
    intro j hj nc
    rw [hor j nc, own0 j nc, hj]
    split
    · rfl
    · rw [par]
  have conns : ∀ j, j/6 = c → Conn P j → (Hor P j ↔ H P c % 2 = 1) := by
    intro j hj k
    unfold Hor own
    rw [if_pos k, if_pos (Or.inr k), hj]
  by_cases ka : Conn P a <;> by_cases kb : Conn P b
  · exact perp ((conns a hc.symm ka).trans (conns b hc' kb).symm)
  · exact rev_cross P d d0 d1 c t2 a b y hb hc.symm hc' ka kb hy e2
  · exact rev_cross P d d0 d1 c t2 b a x ha hc' hc.symm kb ka hx e1.symm
  · exact perp ((edges a hc.symm ka).trans (edges b hc' kb).symm)

/-! ### Runs of straight pieces -/

theorem run_chain (d : ℝ) (a b : ℤ) (ha : ¬Arc P a) (ca : ¬Conn P a) (hb : ¬Arc P b) (cb : ¬Conn P b)
    (run : ∀ i : ℤ, 0 ≤ i → i ≤ own P b - own P a → step P (own P a + i) = step P (own P a)) :
    ∀ m, a ≤ m → m ≤ b → ¬Arc P m ∧ ¬Conn P m ∧
      (a < m → (own P (m-1) : ℝ) + lim P d (m-1) 1 = own P m + lim P d m 0) := by
  intro m am
  induction m, am using Int.le_induction with
  | base => exact fun _ => ⟨ha, ca, fun h => absurd h (lt_irrefl _)⟩
  | succ m am ih =>
    intro mb
    obtain ⟨sm, nm, -⟩ := ih (by omega)
    have l6 : ∀ j : ℤ, 0 ≤ j % 6 ∧ j % 6 < 6 := fun j => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have l5 : m % 6 = 5 → lim P d m 1 = 1/2 := fun p => by
      have p0 : m % 6 ≠ 0 := by omega
      have c : ((m % 6 : ℤ) : ℝ) = 5 := by exact_mod_cast p
      have t := τ_cases P (m/6)
      by_cases t0 : τ P (m/6) = 0
      · rw [limS P d m p0 t0, c]; norm_num
      by_cases t1 : τ P (m/6) = 1 ∨ τ P (m/6) = -1
      · rw [limC P d m p0 t1, c]; ring
      · rw [limR P d m p0 (by omega) (by omega), c]; ring
    have om := own_nc P m nm
    have pm := l6 m
    have pm1 := l6 (m+1)
    by_cases p0 : (m+1) % 6 = 0
    · have s : ¬Arc P (m+1) := by unfold Arc; omega
      have c : ¬Conn P (m+1) := fun k => by have := k.2; omega
      refine ⟨s, c, fun _ => ?_⟩
      have m5 : m % 6 = 5 := by omega
      rw [add_sub_cancel_right, om, if_neg (by omega), own_nc P _ c, if_pos p0, l5 m5,
        (lim0 P d (m+1) p0).1, show (m+1)/6 = m/6+1 by omega]
    have e6 : (m+1)/6 = m/6 ∧ (m+1)%6 = m%6+1 := by omega
    -- the cell is straight, or the run starts in it
    have key : τ P (m/6) = 0 ∨ (a/6 = m/6 ∧ a % 6 ≠ 0) := by
      by_cases t0 : τ P (m/6) = 0
      · exact Or.inl t0
      refine Or.inr ?_
      have ob : m/6 + 1 ≤ own P b := by
        rw [own_nc P b cb]
        have := l6 b
        split <;> omega
      have oa : m/6 + 1 ≤ own P a := by
        by_contra c
        have s1 := run (m/6 - own P a) (by omega) (by omega)
        have s2 := run (m/6 + 1 - own P a) (by omega) (by omega)
        rw [add_sub_cancel] at s1 s2
        apply t0
        unfold τ; rw [if_pos (s2.trans s1.symm)]
      have := l6 a
      rw [own_nc P a ca] at oa
      split at oa <;> omega
    have t := τ_cases P (m/6)
    have facts : ¬Arc P (m+1) ∧ ¬Conn P (m+1) := by
      rcases key with t0 | ⟨ae, ap⟩
      · unfold Arc Conn; rw [e6.1]; omega
      · have := l6 a
        unfold Arc at ha ⊢; unfold Conn at ca ⊢
        rw [ae] at ha ca; rw [e6.1]
        omega
    refine ⟨facts.1, facts.2, fun _ => ?_⟩
    have o1 : own P (m+1) = m/6+1 := by rw [own_nc P _ facts.2, if_neg p0, e6.1]
    rw [add_sub_cancel_right, o1]
    have p0' : (m+1) % 6 ≠ 0 := p0
    have cast1 : ((((m+1) % 6 : ℤ)) : ℝ) = ((m % 6 : ℤ) : ℝ) + 1 := by rw [e6.2]; push_cast; ring
    by_cases t0 : τ P (m/6) = 0
    · rw [limS P d (m+1) p0' (by rw [e6.1]; exact t0), cast1]
      by_cases z : m % 6 = 0
      · rw [om, if_pos z, (lim0 P d m z).2, if_pos t0, z]; push_cast; ring
      · rw [om, if_neg z, limS P d m z t0]; push_cast; ring
    have ⟨ae, ap⟩ := key.resolve_left t0
    have z : m % 6 ≠ 0 := by have := l6 a; omega
    rw [om, if_neg z]
    by_cases t1 : τ P (m/6) = 1 ∨ τ P (m/6) = -1
    · rw [limC P d m z t1, limC P d (m+1) p0' (by rw [e6.1]; exact t1), cast1, e6.1]; ring
    · have t2 : τ P (m/6) = 2 ∨ τ P (m/6) = -2 := by omega
      have m2 : m % 6 ≠ 2 := fun k => nm ⟨t2, k⟩
      have m12 : (m+1) % 6 ≠ 2 := fun k => facts.2 ⟨by rw [e6.1]; exact t2, k⟩
      rw [limR P d m z t2 m2, limR P d (m+1) p0' (by rw [e6.1]; exact t2) m12, cast1, e6.1]; ring

/-- along a run the pieces follow one another -/
theorem meet_run (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (a b : ℤ) (ab : a < b)
    (ha : ¬Arc P a) (ca : ¬Conn P a) (hb : ¬Arc P b) (cb : ¬Conn P b)
    (run : ∀ i : ℤ, 0 ≤ i → i ≤ own P b - own P a → step P (own P a + i) = step P (own P a))
    (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (e : (own P a : ℝ) + lim P d a x = own P b + lim P d b y) : b = a + 1 ∧ x = 1 ∧ y = 0 := by
  have ch := run_chain P d a b ha ca hb cb run
  have mono : ∀ m, a+1 ≤ m → m ≤ b → (own P a : ℝ) + lim P d a 1 ≤ own P m + lim P d m 0 ∧
      (a+1 < m → (own P a : ℝ) + lim P d a 1 < own P m + lim P d m 0) := by
    intro m am
    induction m, am using Int.le_induction with
    | base =>
      intro mb
      have j := (ch (a+1) (by omega) mb).2.2 (by omega)
      rw [add_sub_cancel_right] at j
      exact ⟨j.le, fun h => absurd h (lt_irrefl _)⟩
    | succ m am ih =>
      intro mb
      have i := (ih (by omega)).1
      obtain ⟨sm, nm, -⟩ := ch m (by omega) (by omega)
      have j := (ch (m+1) (by omega) mb).2.2 (by omega)
      rw [add_sub_cancel_right] at j
      have l := lim_lt P d d0 d1 m sm nm
      have : (own P a : ℝ) + lim P d a 1 < own P (m+1) + lim P d (m+1) 0 := by
        rw [← j]; linarith
      exact ⟨this.le, fun _ => this⟩
  have m := mono b (by omega) le_rfl
  have u := (lim_mono P d d0 d1 a ha ca hx).2
  have l := (lim_mono P d d0 d1 b hb cb hy).1
  have ba : b = a+1 := by
    by_contra c
    have := m.2 (by omega)
    linarith
  have ex : lim P d a x = lim P d a 1 := le_antisymm u (by linarith [m.1])
  have ey : lim P d b y = lim P d b 0 := le_antisymm (by linarith [m.1]) l
  exact ⟨ba, lim_inj P d d0 d1 a ha ex, lim_inj P d d0 d1 b hb ey⟩

/-- two straight edge pieces on one line lie on one run -/
theorem line_run (d : ℝ) (a b : ℤ) (ca : ¬Conn P a) (cb : ¬Conn P b)
    (hor : Hor P a ↔ Hor P b) (eoff : off P a = off P b) :
    ∃ m D : ℤ, own P (b - m * Nn P) = own P a + D ∧ (∀ i : ℤ, min 0 D ≤ i → i ≤ max 0 D →
        step P (own P a + i) = step P (own P a)) ∧ sgl P (b - m * Nn P) = sgl P a ∧
      along P (b - m * Nn P) = along P a + sgl P a * D := by
  have eρ : ρn P (own P a) = ρn P (own P b) := by
    unfold off at eoff; rw [if_neg ca, if_neg cb] at eoff; exact_mod_cast eoff
  obtain ⟨D, hc, hs⟩ := run_of P eρ
  obtain ⟨m, hm⟩ := (cell_eq P).1 hc.symm
  refine ⟨m, D, ?_⟩
  have sub : b - m * Nn P = b + (-m) * Nn P := by ring
  have ob : own P (b - m * Nn P) = own P a + D := by
    rw [sub, own_per]
    have : own P b - (own P a + D) = K P * m := hm
    linear_combination this
  have cb' : ¬Conn P (b - m * Nn P) := by rw [sub, Conn_per]; exact cb
  have sD : step P (own P a + D) = step P (own P a) := hs D (min_le_right _ _) (le_max_right _ _)
  have HD : H P (own P a + D) % 4 = H P (own P a) % 4 := by rw [H_mod, H_mod, sD]
  have sg : sgl P (b - m * Nn P) = sgl P a := by
    unfold sgl; rw [if_neg cb', if_neg ca, ob]; unfold eps; rw [HD]
  refine ⟨ob, hs, sg, ?_⟩
  have hb : Hor P (b - m * Nn P) ↔ Hor P a := by rw [sub, Hor_per]; exact hor.symm
  have hh : Hor P a ↔ H P (own P a) % 2 = 0 := by unfold Hor; rw [if_neg ca]
  have ba : base P a = P.site (cell P (own P a - 1)) := by unfold base; rw [if_neg ca]
  have bb : base P (b - m * Nn P) = P.site (cell P (own P a - 1 + D)) := by
    unfold base; rw [if_neg cb', ob]; congr 2; ring
  have sa : sgl P a = eps (H P (own P a)) := by unfold sgl; rw [if_neg ca]
  have s := S_run P hs
  rw [U_axis, S_eq, S_eq, ← bb, ← ba, ← sa] at s
  unfold along
  by_cases e : H P (own P a) % 2 = 0
  · have h := hh.2 e
    rw [if_pos h, if_pos (hb.2 h)]
    have := congrArg Complex.re s
    simp [e] at this
    exact_mod_cast (show ((base P (b - m * Nn P)).1 : ℝ) = (base P a).1 + sgl P a * D by linear_combination this)
  · have h : ¬Hor P a := fun x => e (hh.1 x)
    rw [if_neg h, if_neg (fun x => h (hb.1 x))]
    have := congrArg Complex.im s
    simp [e] at this
    exact_mod_cast (show ((base P (b - m * Nn P)).2 : ℝ) = (base P a).2 + sgl P a * D by linear_combination this)

/-! ### Two straight pieces -/

theorem off_mod (j : ℤ) : (Conn P j → off P j % 10 = 0) ∧ (¬Conn P j → off P j % 10 = 5) := by
  constructor
  · intro c
    have := ξn_bounds P (own P j)
    have es : eps (H P (own P j)) = 1 ∨ eps (H P (own P j)) = -1 := by unfold eps; split <;> simp
    unfold off; rw [if_pos c]
    rcases es with s | s <;> rw [s] <;> omega
  · intro c
    have := ρn_bounds P (own P j)
    unfold off; rw [if_neg c]; omega

theorem meet_parallel (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j j' : ℤ) (h : ¬Arc P j) (h' : ¬Arc P j') (x y : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hor : Hor P j ↔ Hor P j')
    (eb : (across P j : ℝ) + d * unit P * off P j = across P j' + d * unit P * off P j')
    (ea : (along P j : ℝ) + sgl P j * lim P d j x = along P j' + sgl P j' * lim P d j' y) : Res P j x j' y := by
  obtain ⟨-, eoff⟩ := off_inj P d d0 d1 (off_off P j) (off_off P j') eb
  have sg0 : (sgl P j : ℝ) ≠ 0 := by rcases sgl_cases P j with c | c <;> rw [c] <;> simp
  by_cases c : Conn P j
  · have c' : Conn P j' := by
      by_contra c'
      have a := (off_mod P j).1 c
      have b := (off_mod P j').2 c'
      omega
    have oj : own P j = j/6 := by unfold own; rw [if_pos (Or.inr c)]
    have oj' : own P j' = j'/6 := by unfold own; rw [if_pos (Or.inr c')]
    have ec : cell P (own P j) = cell P (own P j') := by
      refine Subtype.ext (ZMod.val_injective n ?_)
      have e1 : off P j = eps (H P (own P j)) * ξn P (own P j) := by unfold off; rw [if_pos c]
      have e2 : off P j' = eps (H P (own P j')) * ξn P (own P j') := by unfold off; rw [if_pos c']
      have es : ∀ H : ℤ, eps H = 1 ∨ eps H = -1 := fun H => by unfold eps; split <;> simp
      rw [e1, e2] at eoff
      have a := ξn_bounds P (own P j)
      have b := ξn_bounds P (own P j')
      have : ξn P (own P j) = ξn P (own P j') := by
        rcases es (H P (own P j)) with s | s <;> rcases es (H P (own P j')) with s' | s' <;>
          rw [s, s'] at eoff <;> omega
      unfold ξn at this; omega
    obtain ⟨m, hm⟩ := (cell_eq P).1 ec
    have jj : j' = j + m * Nn P := by
      have a := c.2
      have b := c'.2
      have : j'/6 - j/6 = K P * m := by rw [← oj, ← oj']; exact hm
      have : Nn P * m = 6 * (K P * m) := by unfold Nn; ring
      rw [mul_comm m]; omega
    refine Or.inl ⟨m, jj, ?_⟩
    rw [jj, lim_per, along_per, sgl_per] at ea
    exact (lim_inj P d d0 d1 j h (mul_left_cancel₀ sg0 (add_left_cancel ea))).symm
  have c' : ¬Conn P j' := fun c' => by
    have a := (off_mod P j).2 c
    have b := (off_mod P j').1 c'
    omega
  obtain ⟨m, D, ob, hs, sg, al⟩ := line_run P d j j' c c' hor eoff
  have sub : j' - m * Nn P = j' + (-m) * Nn P := by ring
  set b := j' - m * Nn P with hb
  have j'b : j' = b + m * Nn P := by rw [hb]; ring
  have sb : ¬Arc P b := by rw [sub, Arc_per]; exact h'
  have cb : ¬Conn P b := by rw [sub, Conn_per]; exact c'
  have lb : lim P d b y = lim P d j' y := by rw [sub, lim_per]
  have ab : along P b = along P j' := by rw [sub, along_per]
  have sgb : sgl P b = sgl P j' := by rw [sub, sgl_per]
  rw [← ab, ← sgb, ← lb, sg, al] at ea
  have pos : (own P j : ℝ) + lim P d j x = own P b + lim P d b y := by
    have : lim P d j x = D + lim P d b y := by
      have ss : (sgl P j : ℝ) * sgl P j = 1 := by rcases sgl_cases P j with c | c <;> rw [c] <;> simp
      push_cast at ea
      exact mul_left_cancel₀ sg0 (by linear_combination ea)
    rw [ob, this]; push_cast; ring
  rcases lt_trichotomy j b with l | l | l
  · have mono : own P j ≤ own P b := by
      rw [own_nc P j c, own_nc P b cb]
      split <;> split <;> omega
    obtain ⟨e1, e2, e3⟩ := meet_run P d d0 d1 j b l h c sb cb
      (fun i i0 i1 => hs i (by omega) (by omega)) x y hx hy pos
    exact Or.inr (Or.inl ⟨m, by rw [j'b, e1], e2, e3⟩)
  · rw [← l] at pos
    have := lim_inj P d d0 d1 j h (show lim P d j x = lim P d j y by linarith)
    exact Or.inl ⟨m, by rw [j'b, l], this.symm⟩
  · have mono : own P b ≤ own P j := by
      rw [own_nc P j c, own_nc P b cb]
      split <;> split <;> omega
    have run : ∀ i : ℤ, 0 ≤ i → i ≤ own P j - own P b → step P (own P b + i) = step P (own P b) := by
      intro i i0 i1
      have a := hs (D + i) (by omega) (by omega)
      have bb := hs D (min_le_right _ _) (le_max_right _ _)
      rw [ob, add_assoc, a, bb]
    obtain ⟨e1, e2, e3⟩ := meet_run P d d0 d1 b j l sb cb h c run y x hy hx pos.symm
    refine Or.inr (Or.inr (Or.inl ⟨-m, ?_, e3, e2⟩))
    rw [e1, j'b]; ring

theorem meet_straight (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (j j' : ℤ) (h : ¬Arc P j) (h' : ¬Arc P j') (x y : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (eq : g P d j x = g P d j' y) : Res P j x j' y := by
  have eq0 := eq
  rw [form P d j h, form P d j' h'] at eq
  by_cases hor : Hor P j ↔ Hor P j'
  · rw [pnt_congr hor, pnt_inj] at eq
    exact meet_parallel P d d0 d1 j j' h h' x y hx hy hor eq.2 eq.1
  rw [pnt_cross hor] at eq
  obtain ⟨e1, e2⟩ := eq
  have inner : ∀ (j : ℤ) (x : ℝ), ¬Arc P j → x ∈ Icc (0:ℝ) 1 → ∀ (B k : ℤ), Off P k →
      (along P j : ℝ) + sgl P j * lim P d j x = B + d * unit P * k → x ∈ Ioo (0:ℝ) 1 := by
    intro j x h hx B k hk e
    have no : ¬(x = 0 ∨ x = 1) := fun c =>
      clear_along P d _ (end_clear P d d0 d1 j h x c) (along P j) j B k hk e
    exact ⟨lt_of_le_of_ne hx.1 fun c => no (Or.inl c.symm), lt_of_le_of_ne hx.2 fun c => no (Or.inr c)⟩
  have xo := inner j x h hx _ _ (off_off P j') e1
  have yo := inner j' y h' hy _ _ (off_off P j) e2.symm
  have s : P.site (cell P (j/6)) = P.site (cell P (j'/6)) := by
    have a := near_site P d d0 d1 j h x hx
    have b := near_site P d d0 d1 j' h' y hy
    rw [← eq0] at b
    have close : ∀ (z : ℝ) (p q : ℤ), |z - p| + |z - q| < 1 → p = q := by
      intro z p q c
      have : |(p:ℝ) - q| < 1 := by
        refine lt_of_le_of_lt ?_ c
        rw [abs_sub_comm z]
        exact abs_sub_le _ _ _
      have : |p - q| < 1 := by exact_mod_cast this
      have := abs_lt.1 this
      omega
    refine Prod.ext (close (g P d j x).re _ _ ?_) (close (g P d j x).im _ _ ?_)
    · refine lt_of_le_of_lt (add_le_add a.1 b.1) ?_
      by_cases k : Hor P j
      · rw [if_pos k, if_neg (fun z => hor ⟨fun _ => z, fun _ => k⟩)]; norm_num
      · have k' : Hor P j' := by_contra fun z => hor ⟨fun w => absurd w k, fun w => absurd w z⟩
        rw [if_neg k, if_pos k']; norm_num
    · refine lt_of_le_of_lt (add_le_add a.2 b.2) ?_
      by_cases k : Hor P j
      · rw [if_pos k, if_neg (fun z => hor ⟨fun _ => z, fun _ => k⟩)]; norm_num
      · have k' : Hor P j' := by_contra fun z => hor ⟨fun w => absurd w k, fun w => absurd w z⟩
        rw [if_neg k, if_pos k']; norm_num
  by_cases ec : cell P (j/6) = cell P (j'/6)
  · obtain ⟨m, hm⟩ := (cell_eq P).1 ec
    have sub : j' - m * Nn P = j' + (-m) * Nn P := by ring
    have sb : ¬Arc P (j' - m * Nn P) := by rw [sub, Arc_per]; exact h'
    have e6 : j/6 = (j' - m * Nn P)/6 := by
      rw [sub, (per6 P j' (-m)).1]; linear_combination -hm
    have hor' : ¬(Hor P j ↔ Hor P (j' - m * Nn P)) := by rw [sub, Hor_per]; exact hor
    have eg : g P d j x = g P d (j' - m * Nn P) y := by
      rw [eq0, form P d j' h', form P d _ sb, sub, along_per, across_per, sgl_per, off_per, lim_per,
        pnt_congr (Hor_per P j' (-m)).symm]
    exact (same_cell P d d0 d1 j _ h sb e6 hor' x y hx hy eg).elim
  refine Or.inr (Or.inr (Or.inr ⟨h, h', hor, ?_, xo, yo⟩))
  have bounds : ∀ j : ℤ, 2 * P.lo (cell P (j/6)) ≤ Mj P j ∧ Mj P j ≤ 2 * P.hi (cell P (j/6)) := by
    intro j
    unfold Mj Mp zin zout Polygon.lo Polygon.hi
    split
    · omega
    split <;> omega
  have a := bounds j
  have b := bounds j'
  rcases P.disjoint_columns _ _ ec s with c | c
  · rw [le_abs]; right; omega
  · rw [le_abs]; left; omega

end Sharp
end Lattice
