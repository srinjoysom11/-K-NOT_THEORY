/- **Pieces and joints of the curve with all corners cut**, seen along the `z`-axis.

The cells are `cell P q`, `q : ℤ` (from `Sharp.lean`). A *piece* is a cell that is not a reversal; the pieces are
`p j`, `j : ℤ`. The *joint* `j` consists of the horizontal edges `q`, `p j ≤ q < p (j+1)` (the edge `q` leaves the
cell `q`): they all cross the same face of the cube, at different levels, with only reversals between them. -/
import Lattice.Sharp

open Ropelength Real Set

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cell_surj sum_cells)
open Polygon (hv vertical_eq)

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### The cells along the polygon -/

noncomputable def cin (q : ℤ) : Step := P.fin (cell P q)
noncomputable def cout (q : ℤ) : Step := P.fout (cell P q)
noncomputable def len (q : ℤ) : ℕ := P.len (cell P q).1
noncomputable def sg (q : ℤ) : ℤ := P.sg (cell P q).1
/-- the level of the edge by which the cell is entered, and of the one by which it is left -/
noncomputable def zin (q : ℤ) : ℤ := P.zin (cell P q)
noncomputable def zout (q : ℤ) : ℤ := P.zout (cell P q)
/-- twice the level of the piece -/
noncomputable def Mc (q : ℤ) : ℤ := P.M (cell P q)

theorem sg_cases (q : ℤ) : sg P q = 1 ∨ sg P q = -1 := P.sg_cases _
theorem zout_eq (q : ℤ) : zout P q = zin P q + len P q * sg P q := P.zout_eq _
theorem Mc_eq (q : ℤ) : Mc P q = zin P q + zout P q := rfl
theorem zin_succ (q : ℤ) : zin P (q+1) = zout P q := by
  unfold zin zout; rw [cell_succ]; exact P.zin_next _
theorem cin_succ (q : ℤ) : cin P (q+1) = (cout P q).opp := by
  unfold cin cout; rw [cell_succ]; exact P.fin_next _

theorem cin_hor (q : ℤ) : (cin P q).val < 4 := P.hor_fin _
theorem cout_hor (q : ℤ) : (cout P q).val < 4 := P.hor_fout _

/-- a unit horizontal step as a complex number -/
def u (s : Step) : ℂ := ((hv s).1 : ℂ) + ((hv s).2 : ℂ) * Complex.I

/-- the site of a cell, seen from above -/
noncomputable def site (q : ℤ) : ℤ × ℤ := P.site (cell P q)
noncomputable def S (q : ℤ) : ℂ := ((site P q).1 : ℂ) + ((site P q).2 : ℂ) * Complex.I

theorem site_succ (q : ℤ) : site P (q+1) = site P q + hv (cout P q) := by
  unfold site cout; rw [cell_succ]; exact P.site_next _

def IsR (q : ℤ) : Prop := cin P q = cout P q

theorem isR_iff (q : ℤ) : IsR P q ↔ P.IsRev (cell P q) := Iff.rfl

theorem rev_len {q : ℤ} (h : IsR P q) : 2 ≤ len P q := P.reversal_len _ h

/-- two vertical runs separated by one horizontal edge go the same way (no `a, b, -a`) -/
theorem sg_succ (q : ℤ) (h1 : 1 ≤ len P q) (h2 : 1 ≤ len P (q+1)) : sg P (q+1) = sg P q := by
  unfold len at h1 h2
  unfold sg
  set a := cell P q with ha
  have e : cell P (q+1) = P.next a := cell_succ P q
  rw [e] at h2 ⊢
  have c1 : (P.next a).1 = a.1 + 1 + P.len a.1 := rfl
  have v1 := P.not_hor_run a.1 (P.len a.1 - 1) (by omega)
  have r1 := P.run_letter a.1 (P.len a.1 - 1) (by omega)
  have e1 : a.1 + 1 + ((P.len a.1 - 1 : ℕ) : ZMod n) = (P.next a).1 - 1 := by
    rw [c1, Nat.cast_sub h1, Nat.cast_one]; ring
  rw [e1] at v1 r1
  have v2 : ¬P.hor ((P.next a).1 + 1) := by
    have := P.not_hor_run (P.next a).1 0 h2; simpa using this
  have t := P.uturn ((P.next a).1 - 1)
  rw [show (P.next a).1 - 1 + 2 = (P.next a).1 + 1 by ring] at t
  have := vertical_eq _ _ v1 v2 t
  unfold Polygon.sg
  rw [← r1, this]

/-- twice the level changes by the two vertical runs -/
theorem Mc_succ (q : ℤ) : Mc P (q+1) - Mc P q = len P q * sg P q + len P (q+1) * sg P (q+1) := by
  rw [Mc_eq, Mc_eq, zin_succ, zout_eq P (q+1), zin_succ, zout_eq P q]; ring

/-! ### There is a piece -/

theorem len_per (q : ℤ) : len P (q + K P) = len P q := by unfold len; rw [cell_per]
theorem sg_per (q : ℤ) : sg P (q + K P) = sg P q := by unfold sg; rw [cell_per]
theorem zin_per (q : ℤ) : zin P (q + K P) = zin P q := by unfold zin; rw [cell_per]
theorem zout_per (q : ℤ) : zout P q = zout P (q + K P) := by unfold zout; rw [cell_per]
theorem isR_per (q : ℤ) : IsR P (q + K P) ↔ IsR P q := by unfold IsR cin cout; rw [cell_per]

theorem exists_piece : ∃ q : ℤ, 0 ≤ q ∧ q < K P ∧ ¬IsR P q := by
  by_contra h
  push_neg at h
  have K0 := K_pos P
  have all : ∀ q, IsR P q := fun q => by
    have m0 := Int.emod_nonneg q K0.ne'
    have m1 := Int.emod_lt_of_pos q K0
    have := h _ m0 m1
    have e : cell P (q % K P) = cell P q :=
      (cell_eq P).2 ⟨q / K P, by have := Int.mul_ediv_add_emod q (K P); omega⟩
    unfold IsR cin cout at this ⊢; rwa [e] at this
  have len2 : ∀ q, 2 ≤ len P q := fun q => rev_len P (all q)
  have same : ∀ k : ℕ, sg P k = sg P 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have a := len2 k
      have b := len2 ((k:ℤ)+1)
      rw [Nat.cast_add_one, sg_succ P k (by omega) (by omega), ih]
  have grow : ∀ k : ℕ, 2 * (k:ℤ) ≤ sg P 0 * (zin P k - zin P 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : sg P 0 * (zin P ((k+1 : ℕ) : ℤ) - zin P 0)
          = sg P 0 * (zin P (k:ℤ) - zin P 0) + len P k := by
        rw [Nat.cast_add_one, zin_succ, zout_eq, same k]
        rcases sg_cases P 0 with s | s <;> rw [s] <;> ring
      have a := len2 k
      rw [e]; push_cast; omega
  have big := grow (K P).toNat
  rw [Int.toNat_of_nonneg K0.le] at big
  have z : zin P (K P) = zin P 0 := by rw [← zin_per P 0, zero_add]
  rw [z, sub_self, mul_zero] at big
  omega

/-! ### The pieces in order -/

open Classical in
noncomputable def pset : Finset ℕ := (Finset.range (K P).toNat).filter fun k => ¬IsR P k

/-- the number of pieces -/
noncomputable def N : ℕ := (pset P).card

theorem mem_pset {k : ℕ} : k ∈ pset P ↔ (k:ℤ) < K P ∧ ¬IsR P k := by
  classical
  have K0 := K_pos P
  unfold pset
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
  · rintro ⟨a, b⟩; exact ⟨by omega, b⟩

theorem N_pos : 0 < N P := by
  obtain ⟨q, a, b, c⟩ := exists_piece P
  refine Finset.card_pos.2 ⟨q.toNat, (mem_pset P).2 ?_⟩
  rw [Int.toNat_of_nonneg a]; exact ⟨b, c⟩

theorem idx_lt (j : ℤ) : (j % (N P : ℤ)).toNat < N P := by
  have N0 : (0:ℤ) < N P := by exact_mod_cast N_pos P
  have a := Int.emod_nonneg j N0.ne'
  have b := Int.emod_lt_of_pos j N0
  omega

noncomputable def elt (i : Fin (N P)) : ℕ := (pset P).orderEmbOfFin rfl i

/-- the cell of the piece `j` -/
noncomputable def p (j : ℤ) : ℤ := j / (N P : ℤ) * K P + (elt P ⟨(j % (N P : ℤ)).toNat, idx_lt P j⟩ : ℤ)

theorem elt_mem (i : Fin (N P)) : (elt P i : ℤ) < K P ∧ ¬IsR P (elt P i) :=
  (mem_pset P).1 (Finset.orderEmbOfFin_mem (pset P) rfl i)

theorem elt_mono {i i' : Fin (N P)} (h : i < i') : elt P i < elt P i' :=
  ((pset P).orderEmbOfFin rfl).strictMono h

theorem p_per (j : ℤ) : p P (j + N P) = p P j + K P := by
  have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
  unfold p
  have a : (j + (N P:ℤ)) / (N P:ℤ) = j / (N P:ℤ) + 1 := by
    rw [show j + (N P:ℤ) = j + 1 * (N P:ℤ) by ring, Int.add_mul_ediv_right _ _ N0]
  have b : (⟨((j + (N P:ℤ)) % (N P : ℤ)).toNat, idx_lt P _⟩ : Fin (N P))
      = ⟨(j % (N P : ℤ)).toNat, idx_lt P j⟩ := by
    refine Fin.ext ?_
    change ((j + (N P:ℤ)) % (N P : ℤ)).toNat = (j % (N P : ℤ)).toNat
    rw [Int.add_emod_right]
  rw [a, b]; ring

theorem not_isR_mul (q m : ℤ) : IsR P (m * K P + q) ↔ IsR P q := by
  have : cell P (m * K P + q) = cell P q :=
    (cell_eq P).2 ⟨-m, by ring⟩
  unfold IsR cin cout; rw [this]

theorem p_piece (j : ℤ) : ¬IsR P (p P j) := by
  unfold p; rw [not_isR_mul]; exact (elt_mem P _).2

theorem p_succ_lt (j : ℤ) : p P j < p P (j+1) := by
  have N0 : (0:ℤ) < N P := by exact_mod_cast N_pos P
  have a := Int.emod_nonneg j N0.ne'
  have b := Int.emod_lt_of_pos j N0
  have d := Int.mul_ediv_add_emod j (N P)
  by_cases h : j % (N P:ℤ) + 1 < N P
  · have u := (Int.ediv_emod_unique N0 (a := j+1) (r := j % (N P:ℤ) + 1) (q := j / (N P:ℤ))).2
      ⟨by omega, by omega, h⟩
    unfold p
    rw [u.1]
    have : (elt P ⟨(j % (N P : ℤ)).toNat, idx_lt P j⟩)
        < elt P ⟨((j+1) % (N P : ℤ)).toNat, idx_lt P (j+1)⟩ := by
      refine elt_mono P ?_
      change (j % (N P : ℤ)).toNat < ((j+1) % (N P : ℤ)).toNat
      rw [u.2]; omega
    omega
  · have u := (Int.ediv_emod_unique N0 (a := j+1) (r := 0) (q := j / (N P:ℤ) + 1)).2
      ⟨by rw [mul_add, mul_one]; omega, le_rfl, N0⟩
    unfold p
    rw [u.1, add_mul, one_mul]
    have x := (elt_mem P ⟨(j % (N P : ℤ)).toNat, idx_lt P j⟩).1
    have y : (0:ℤ) ≤ (elt P ⟨((j+1) % (N P : ℤ)).toNat, idx_lt P (j+1)⟩ : ℤ) := Nat.cast_nonneg _
    omega

theorem p_mono : StrictMono (p P) := strictMono_int_of_lt_succ (p_succ_lt P)

/-- every cell that is not a reversal is a piece -/
theorem p_surj {q : ℤ} (h : ¬IsR P q) : ∃ j, p P j = q := by
  have K0 := K_pos P
  have N0 : (0:ℤ) < N P := by exact_mod_cast N_pos P
  set r := q % K P with hr
  have r0 := Int.emod_nonneg q K0.ne'
  have r1 := Int.emod_lt_of_pos q K0
  have d := Int.ediv_mul_add_emod q (K P)
  have nr : ¬IsR P r := by
    rw [← d, ← hr, not_isR_mul] at h; exact h
  have mem : r.toNat ∈ pset P := by
    rw [mem_pset, Int.toNat_of_nonneg r0]; exact ⟨r1, nr⟩
  have rng : Set.range ((pset P).orderEmbOfFin (rfl : (pset P).card = N P)) = pset P :=
    Finset.range_orderEmbOfFin _ _
  have : r.toNat ∈ Set.range ((pset P).orderEmbOfFin (rfl : (pset P).card = N P)) := by
    rw [rng]; exact mem
  obtain ⟨i, hi⟩ := this
  have i0 : (0:ℤ) ≤ (i:ℕ) := Nat.cast_nonneg _
  have i1 : ((i:ℕ):ℤ) < N P := by exact_mod_cast i.2
  refine ⟨(i:ℕ) + q / K P * N P, ?_⟩
  have a : (((i:ℕ):ℤ) + q / K P * N P) / (N P:ℤ) = q / K P := by
    rw [Int.add_mul_ediv_right _ _ N0.ne', Int.ediv_eq_zero_of_lt i0 i1, zero_add]
  have b : (((i:ℕ):ℤ) + q / K P * N P) % (N P:ℤ) = (i:ℕ) := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt i0 i1]
  unfold p
  have c : (⟨((((i:ℕ):ℤ) + q / K P * N P) % (N P : ℤ)).toNat, idx_lt P _⟩ : Fin (N P)) = i := by
    refine Fin.ext ?_
    change ((((i:ℕ):ℤ) + q / K P * N P) % (N P : ℤ)).toNat = (i:ℕ)
    rw [b]; rfl
  rw [a, c]
  have e : (elt P i : ℤ) = r := by
    have : elt P i = r.toNat := hi
    rw [this, Int.toNat_of_nonneg r0]
  rw [e, hr, d]

/-- between two pieces there are only reversals -/
theorem between {j q : ℤ} (a : p P j < q) (b : q < p P (j+1)) : IsR P q := by
  by_contra h
  obtain ⟨i, e⟩ := p_surj P h
  rw [← e] at a b
  have x := (p_mono P).lt_iff_lt.1 a
  have y := (p_mono P).lt_iff_lt.1 b
  omega

/-- two pieces at the same cell of the polygon are the same modulo `N` -/
theorem p_cell {j k : ℤ} (h : cell P (p P j) = cell P (p P k)) : (N P : ℤ) ∣ k - j := by
  obtain ⟨m, hm⟩ := (cell_eq P).1 h
  have per : ∀ (m : ℤ) (j : ℤ), p P (j + m * N P) = p P j + m * K P := by
    intro m j
    have q : Function.Periodic (fun j => p P j - j / (N P:ℤ) * K P) (N P : ℤ) := fun x => by
      have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
      simp only [p_per]
      rw [show x + (N P:ℤ) = x + 1 * (N P:ℤ) by ring, Int.add_mul_ediv_right _ _ N0]; ring
    have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
    have := q.int_mul m j
    simp only [Int.cast_id] at this
    rw [Int.add_mul_ediv_right _ _ N0, add_mul] at this
    omega
  have : p P (j + m * N P) = p P k := by
    rw [per, mul_comm m]; omega
  have := (p_mono P).injective this
  exact ⟨m, by rw [mul_comm]; omega⟩

/-! ### Faces -/

/-- the midpoint, seen from above, of the edge by which the cell `q` is left -/
noncomputable def mid (q : ℤ) : ℂ := S P q + u (cout P q) / 2

theorem u_opp (s : Step) : u s.opp = -u s := by
  unfold u
  rw [Polygon.hv_opp]; push_cast [Prod.fst_neg, Prod.snd_neg]; ring

theorem S_succ (q : ℤ) : S P (q+1) = S P q + u (cout P q) := by
  unfold S u
  rw [site_succ, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- the same midpoint, from the next cell -/
theorem mid_in (q : ℤ) : mid P q = S P (q+1) + u (cin P (q+1)) / 2 := by
  unfold mid
  rw [S_succ, cin_succ, u_opp]; ring

theorem mid_rev {q : ℤ} (h : IsR P (q+1)) : mid P (q+1) = mid P q := by
  rw [mid_in P q, show cin P (q+1) = cout P (q+1) from h]; rfl

/-- all edges of a joint cross the same face -/
theorem mid_joint {j q : ℤ} (a : p P j ≤ q) (b : q < p P (j+1)) : mid P q = mid P (p P j) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = p P j + k := ⟨(q - p P j).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have e : p P j + ((k+1 : ℕ) : ℤ) = (p P j + k) + 1 := by push_cast; ring
    rw [e] at b ⊢
    rw [mid_rev P (between P (by omega) b)]
    exact ih (by omega) (by omega)

/-- two unit steps from two sites meet in one point only on one face -/
theorem faces {a b : ℤ × ℤ} {s t : Step} (hs : s.val < 4) (ht : t.val < 4)
    (e : ((a.1:ℂ) + a.2 * Complex.I) + u s / 2 = ((b.1:ℂ) + b.2 * Complex.I) + u t / 2) :
    (b = a ∧ t = s) ∨ (b = a + hv s ∧ t = s.opp) := by
  have re := congrArg Complex.re e
  have im := congrArg Complex.im e
  simp [u, Complex.div_re, Complex.div_im] at re im
  have r : 2 * a.1 + (hv s).1 = 2 * b.1 + (hv t).1 := by
    have : (2:ℝ) * a.1 + (hv s).1 = 2 * b.1 + (hv t).1 := by linarith
    exact_mod_cast this
  have i : 2 * a.2 + (hv s).2 = 2 * b.2 + (hv t).2 := by
    have : (2:ℝ) * a.2 + (hv s).2 = 2 * b.2 + (hv t).2 := by linarith
    exact_mod_cast this
  have key : ∀ s t : Step, s.val < 4 → t.val < 4 →
      (2 : ℤ) ∣ (hv s).1 - (hv t).1 → (2:ℤ) ∣ (hv s).2 - (hv t).2 → t = s ∨ t = s.opp := by decide
  have inj : ∀ s : Step, s.val < 4 → hv s.opp = -hv s := fun s _ => Polygon.hv_opp s
  rcases key s t hs ht ⟨b.1 - a.1, by omega⟩ ⟨b.2 - a.2, by omega⟩ with h | h
  · subst h
    exact Or.inl ⟨Prod.ext (by omega) (by omega), rfl⟩
  · subst h
    rw [Polygon.hv_opp, Prod.fst_neg] at r
    rw [Polygon.hv_opp, Prod.snd_neg] at i
    refine Or.inr ⟨Prod.ext ?_ ?_, rfl⟩
    · rw [Prod.fst_add]; omega
    · rw [Prod.snd_add]; omega

/-- two cells over one site whose ranges of levels meet are one cell -/
theorem same_cell {q q' h : ℤ} (s : site P q = site P q') (a : P.lo (cell P q) ≤ h ∧ h ≤ P.hi (cell P q))
    (b : P.lo (cell P q') ≤ h ∧ h ≤ P.hi (cell P q')) : cell P q = cell P q' := by
  by_contra ne
  rcases P.disjoint_columns _ _ ne s with c | c <;> omega

theorem zin_mem (q : ℤ) : P.lo (cell P q) ≤ zin P q ∧ zin P q ≤ P.hi (cell P q) :=
  ⟨min_le_left _ _, le_max_left _ _⟩
theorem zout_mem (q : ℤ) : P.lo (cell P q) ≤ zout P q ∧ zout P q ≤ P.hi (cell P q) :=
  ⟨min_le_right _ _, le_max_right _ _⟩

/-- an edge through a face that the level `h` of a cell of this face meets is an edge of that cell -/
theorem edge_of_cell {q r h : ℤ} (m : mid P q = mid P r)
    (a : P.lo (cell P (r+1)) ≤ h ∧ h ≤ P.hi (cell P (r+1))) (e : zout P q = h) (rev : IsR P (r+1)) :
    cell P q = cell P r ∨ cell P q = cell P (r+1) := by
  rw [mid_in P r] at m
  have m' : mid P q = S P (r+1) + u (cin P (r+1)) / 2 := m
  unfold mid S at m'
  rcases faces (cout_hor P q) (cin_hor P (r+1)) m' with ⟨s, t⟩ | ⟨s, t⟩
  · -- the edge leaves the cell at the same site
    refine Or.inr (same_cell P s.symm ?_ a)
    rw [← e]; exact zout_mem P q
  · -- the edge enters it
    have s' : site P (q+1) = site P (r+1) := by rw [site_succ]; exact s.symm
    have c : cell P (q+1) = cell P (r+1) := by
      refine same_cell P s' ?_ a
      rw [← e, ← zin_succ]; exact zin_mem P (q+1)
    refine Or.inl ?_
    rw [cell_succ, cell_succ] at c
    exact P.next.injective c

/-- **An edge is known by its midpoint and its level.** -/
theorem edge_unique {q q' : ℤ} (m : mid P q = mid P q') (e : zout P q = zout P q') : cell P q = cell P q' := by
  have m' := m
  unfold mid S at m'
  rcases faces (cout_hor P q) (cout_hor P q') m' with ⟨s, -⟩ | ⟨s, t⟩
  · refine same_cell P (h := zout P q) s.symm (zout_mem P q) ?_
    rw [e]; exact zout_mem P q'
  · have s' : site P q' = site P (q+1) := by rw [site_succ]; exact s
    have c : cell P q' = cell P (q+1) := by
      refine same_cell P (h := zout P q) s' ?_ ?_
      · rw [e]; exact zout_mem P q'
      · rw [← zin_succ]; exact zin_mem P (q+1)
    -- then the next cell is a reversal
    have r : IsR P (q+1) := by
      unfold IsR
      have : cout P q' = cout P (q+1) := by unfold cout; rw [c]
      rw [cin_succ, ← this, t]
    have l := rev_len P r
    have z : zout P (q+1) = zout P q := by
      have : zout P q' = zout P (q+1) := by unfold zout; rw [c]
      rw [← this, ← e]
    rw [zout_eq P (q+1), zin_succ] at z
    rcases sg_cases P (q+1) with g | g <;> rw [g] at z <;> omega

/-! ### The levels of a joint -/

/-- the run of reversals between two pieces goes one way -/
theorem run (j : ℤ) (g : p P j + 2 ≤ p P (j+1)) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    ∀ q, p P j ≤ q → q ≤ p P (j+1) → len P q ≠ 0 → sg P q = σ := by
  set a := p P j with ha
  set b := p P (j+1) with hb
  have rev : ∀ q, a < q → q < b → 2 ≤ len P q := fun q h1 h2 => rev_len P (between P h1 h2)
  have inner : ∀ k : ℕ, a + 1 + k < b → sg P (a+1+k) = sg P (a+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      have e : a + 1 + ((k+1 : ℕ) : ℤ) = (a+1+k) + 1 := by push_cast; ring
      rw [e] at h ⊢
      have x := rev (a+1+k) (by omega) (by omega)
      have y := rev (a+1+k+1) (by omega) h
      rw [sg_succ P _ (by omega) (by omega)]
      exact ih (by omega)
  have mids : ∀ q, a < q → q < b → sg P q = sg P (a+1) := fun q h1 h2 => by
    have e : a + 1 + (((q - a - 1).toNat : ℕ) : ℤ) = q := by omega
    have := inner (q - a - 1).toNat (by omega)
    rwa [e] at this
  refine ⟨sg P (a+1), sg_cases P _, fun q h1 h2 ne => ?_⟩
  rcases eq_or_lt_of_le h1 with c | c
  · subst c
    have x := rev (a+1) (by omega) (by omega)
    exact (sg_succ P a (by omega) (by omega)).symm
  rcases eq_or_lt_of_le h2 with d | d
  · have x := rev (b-1) (by omega) (by omega)
    have e : b - 1 + 1 = b := by ring
    have := sg_succ P (b-1) (by omega) (by rw [e, ← d]; omega)
    rw [e] at this
    rw [d, this]; exact mids _ (by omega) (by omega)
  exact mids q c d

/-- along a joint the levels of the edges go up, or go down -/
theorem levels (j : ℤ) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    ∀ q q', p P j ≤ q → q < q' → q' < p P (j+1) → σ * zout P q + 2 ≤ σ * zout P q' := by
  by_cases g : p P j + 2 ≤ p P (j+1)
  swap
  · exact ⟨1, Or.inl rfl, fun q q' h1 h2 h3 => by omega⟩
  obtain ⟨σ, hσ, h⟩ := run P j g
  refine ⟨σ, hσ, fun q q' h1 h2 h3 => ?_⟩
  have step : ∀ r, p P j ≤ r → r + 1 < p P (j+1) → σ * zout P r + 2 ≤ σ * zout P (r+1) := by
    intro r a b
    have l := rev_len P (between P (show p P j < r+1 by omega) b)
    have s := h (r+1) (by omega) b.le (by omega)
    rw [zout_eq P (r+1), zin_succ, s]
    have : σ * (zout P r + (len P (r+1):ℤ) * σ) = σ * zout P r + len P (r+1) := by
      rcases hσ with c | c <;> rw [c] <;> ring
    rw [this]; omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, q' = q + 1 + k := ⟨(q' - q - 1).toNat, by omega⟩
  clear h2
  induction k with
  | zero => simpa using step q h1 (by simpa using h3)
  | succ k ih =>
    have e : q + 1 + ((k+1 : ℕ) : ℤ) = (q+1+k) + 1 := by push_cast; ring
    rw [e] at h3 ⊢
    have a := ih (by omega)
    have b := step (q+1+k) (by omega) h3
    omega

/-- **The joints on one face do not interlock**: an edge of the face whose level is between two levels of the joint
`j` is an edge of the joint `j`. -/
theorem joint_convex {j q q1 q2 : ℤ} (m : mid P q = mid P (p P j)) (a1 : p P j ≤ q1) (b1 : q1 < p P (j+1))
    (a2 : p P j ≤ q2) (b2 : q2 < p P (j+1)) (l : zout P q1 ≤ zout P q) (h : zout P q ≤ zout P q2) :
    ∃ r, p P j ≤ r ∧ r < p P (j+1) ∧ cell P q = cell P r := by
  set x := zout P q with hx
  -- two consecutive edges of the joint enclose the level
  have key : ∀ k : ℕ, ∀ s t : ℤ, t = s + k → p P j ≤ s → t < p P (j+1) →
      (zout P s ≤ x ∧ x ≤ zout P t) ∨ (zout P t ≤ x ∧ x ≤ zout P s) →
      ∃ r, p P j ≤ r ∧ r < p P (j+1) ∧ cell P q = cell P r := by
    intro k
    induction k with
    | zero =>
      intro s t e hs ht c
      have : t = s := by simpa using e
      subst this
      have eq : zout P t = x := by omega
      exact ⟨t, hs, ht, edge_unique P (m.trans (mid_joint P hs ht).symm) (by rw [← hx, eq])⟩
    | succ k ih =>
      intro s t e hs ht c
      have s1 : s + 1 < p P (j+1) := by omega
      have rev : IsR P (s+1) := between P (by omega) s1
      by_cases here : (zout P s ≤ x ∧ x ≤ zout P (s+1)) ∨ (zout P (s+1) ≤ x ∧ x ≤ zout P s)
      · have mem : P.lo (cell P (s+1)) ≤ x ∧ x ≤ P.hi (cell P (s+1)) := by
          have i := zin_mem P (s+1)
          have o := zout_mem P (s+1)
          rw [zin_succ] at i
          omega
        have mm : mid P q = mid P s := m.trans (mid_joint P hs (by omega)).symm
        rcases edge_of_cell P mm mem hx.symm rev with c' | c'
        · exact ⟨s, hs, by omega, c'⟩
        · exact ⟨s+1, by omega, s1, c'⟩
      · refine ih (s+1) t (by omega) (by omega) ht ?_
        omega
  rcases le_total q1 q2 with o | o
  · exact key (q2 - q1).toNat q1 q2 (by omega) a1 b2 (Or.inl ⟨l, h⟩)
  · exact key (q1 - q2).toNat q2 q1 (by omega) a2 b1 (Or.inr ⟨l, h⟩)

/-- two joints on one face are one above the other -/
theorem joint_order {j k q q' r r' : ℤ} (m : mid P (p P j) = mid P (p P k)) (ne : ¬(N P : ℤ) ∣ k - j)
    (a : p P j ≤ q) (b : q < p P (j+1)) (a' : p P k ≤ q') (b' : q' < p P (k+1))
    (c : p P j ≤ r) (d : r < p P (j+1)) (c' : p P k ≤ r') (d' : r' < p P (k+1))
    (lt : zout P q < zout P q') : zout P r < zout P r' := by
  -- no edge of one joint is between two edges of the other
  have no : ∀ j k x y z : ℤ, mid P (p P j) = mid P (p P k) → ¬(N P : ℤ) ∣ k - j →
      p P j ≤ x → x < p P (j+1) → p P j ≤ y → y < p P (j+1) → p P k ≤ z → z < p P (k+1) →
      zout P x ≤ zout P z → zout P z ≤ zout P y → False := by
    intro j k x y z m ne a1 b1 a2 b2 a3 b3 l h
    have mz : mid P z = mid P (p P j) := (mid_joint P a3 b3).trans m.symm
    obtain ⟨s, s1, s2, e⟩ := joint_convex P mz a1 b1 a2 b2 l h
    have mk : mid P s = mid P (p P j) := mid_joint P s1 s2
    -- the edge `z` is the edge `s`, so the two joints are one
    obtain ⟨t, ht⟩ := (cell_eq P).1 e
    have per : ∀ (w : ℤ) (i : ℤ), p P (i + w * N P) = p P i + w * K P := by
      intro w i
      have q : Function.Periodic (fun i => p P i - i / (N P:ℤ) * K P) (N P : ℤ) := fun x => by
        have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
        simp only [p_per]
        rw [show x + (N P:ℤ) = x + 1 * (N P:ℤ) by ring, Int.add_mul_ediv_right _ _ N0]; ring
      have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
      have := q.int_mul w i
      simp only [Int.cast_id] at this
      rw [Int.add_mul_ediv_right _ _ N0, add_mul] at this
      omega
    have A := per t k
    have B := per t (k+1)
    rw [show k + 1 + t * (N P:ℤ) = (k + t * N P) + 1 by ring] at B
    have s3 : p P (k + t * N P) ≤ s := by rw [A, mul_comm t]; omega
    have s4 : s < p P (k + t * N P + 1) := by rw [B, mul_comm t]; omega
    have eq : k + t * (N P:ℤ) = j := by
      have x1 : p P (k + t * N P) < p P (j+1) := lt_of_le_of_lt s3 s2
      have x2 : p P j < p P (k + t * N P + 1) := lt_of_le_of_lt s1 s4
      have y1 := (p_mono P).lt_iff_lt.1 x1
      have y2 := (p_mono P).lt_iff_lt.1 x2
      omega
    exact ne ⟨-t, by rw [mul_neg, mul_comm]; omega⟩
  have ne' : ¬(N P : ℤ) ∣ j - k := fun h => ne (by rw [← neg_sub]; exact h.neg_right)
  -- first `r < q'`, then `r < r'`
  have one : zout P r < zout P q' := by
    by_contra h
    exact no j k q r q' m ne a b c d a' b' lt.le (not_lt.1 h)
  by_contra h
  exact no k j r' q' r m.symm ne' c' d' a' b' c d (not_lt.1 h) one.le

/-- through a joint with reversals twice the level changes by at least 4, in one direction -/
theorem long_joint (j : ℤ) (g : p P j + 2 ≤ p P (j+1)) : 4 ≤ |Mc P (p P (j+1)) - Mc P (p P j)| := by
  obtain ⟨σ, hσ, h⟩ := run P j g
  set a := p P j with ha
  set b := p P (j+1) with hb
  have step : ∀ q, a ≤ q → q < b → σ * Mc P q + 2 ≤ σ * Mc P (q+1) := by
    intro q h1 h2
    have s := Mc_succ P q
    have t1 : (len P q : ℤ) * sg P q = len P q * σ := by
      by_cases z : len P q = 0
      · rw [z]; simp
      · rw [h q h1 h2.le z]
    have t2 : (len P (q+1) : ℤ) * sg P (q+1) = len P (q+1) * σ := by
      by_cases z : len P (q+1) = 0
      · rw [z]; simp
      · rw [h (q+1) (by omega) (by omega) z]
    rw [t1, t2] at s
    have two : 2 ≤ len P q ∨ 2 ≤ len P (q+1) := by
      by_cases c : a < q
      · exact Or.inl (rev_len P (between P c h2))
      · exact Or.inr (rev_len P (between P (show a < q+1 by omega) (show q+1 < b by omega)))
    have e : σ * Mc P (q+1) = σ * Mc P q + ((len P q : ℤ) + len P (q+1)) := by
      have : Mc P (q+1) = Mc P q + (len P q * σ + len P (q+1) * σ) := by omega
      rw [this]; rcases hσ with c | c <;> rw [c] <;> ring
    omega
  have up : ∀ k : ℕ, a + k ≤ b → σ * Mc P a + 2 * k ≤ σ * Mc P (a+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have e : a + ((k+1 : ℕ) : ℤ) = (a+k) + 1 := by push_cast; ring
      rw [e] at hk ⊢
      have x := ih (by omega)
      have y := step (a+k) (by omega) (by omega)
      push_cast; omega
  have := up (b - a).toNat (by omega)
  rw [show a + ((b-a).toNat : ℤ) = b by omega] at this
  rcases hσ with c | c <;> rw [c] at this
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

end Cut
end Lattice
