/- Sections 2 and 4 of `10_CORRIDORS_AND_117_32.md`, seen along the `z`-axis (for the other axes use
`Polygon.rot`): the cells of a polygon, their columns and levels (Lemma 2), and the neighbours above.

A *cell* is a site together with the two horizontal edges there and the vertical run between them. It is named
by the index `c` of the horizontal edge by which the polygon enters it; `nx c` is the next cell. The vertical
run of `c` has `len c` edges: `H` piece for `len = 0`, `T` piece for `len = 1`, `V` piece or reversal for
`len ≥ 2`. It is a reversal if the polygon leaves by the side by which it came. -/
import Lattice.Polygon
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace Lattice.Polygon

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-- the edge `i` is horizontal -/
def hor (i : ZMod n) : Prop := (P.w i).val < 4

instance : DecidablePred P.hor := fun i => by unfold hor; infer_instance

theorem vertical_eq : ∀ a b : Step, ¬a.val < 4 → ¬b.val < 4 → b ≠ a.opp → b = a := by decide

theorem exists_hor (P : Polygon n) : ∃ i, P.hor i := by
  by_contra h
  push_neg at h
  have same : ∀ i, P.w (i+1) = P.w i := fun i => vertical_eq _ _ (h i) (h (i+1)) (P.back i)
  have all : ∀ k : ℕ, P.w (k : ZMod n) = P.w 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, same, ih]
  have c := P.closes
  have e : ∀ i, P.w i = P.w 0 := fun i => by
    have := all i.val
    rwa [ZMod.natCast_rightInverse i] at this
  simp only [e, Finset.sum_const, Finset.card_univ, ZMod.card] at c
  have nz : ∀ a : Step, a.vec ≠ 0 := by decide
  apply nz (P.w 0)
  have t := P.two_lt
  have nz' : n ≠ 0 := by omega
  have h1 : (n:ℤ) * (P.w 0).vec.1 = 0 := by simpa using congrArg Prod.fst c
  have h2 : (n:ℤ) * (P.w 0).vec.2.1 = 0 := by simpa using congrArg (fun p : Int × Int × Int => p.2.1) c
  have h3 : (n:ℤ) * (P.w 0).vec.2.2 = 0 := by simpa using congrArg (fun p : Int × Int × Int => p.2.2) c
  have nn : (n:ℤ) ≠ 0 := by exact_mod_cast nz'
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left nn)
    (Prod.ext ((mul_eq_zero.1 h2).resolve_left nn) ((mul_eq_zero.1 h3).resolve_left nn))

theorem cast_val_sub (a b : ZMod n) : ((a - b).val : ZMod n) = a - b := ZMod.natCast_rightInverse _

theorem ex_fwd (c : ZMod n) : ∃ k : ℕ, P.hor (c+1+k) := by
  obtain ⟨h, hh⟩ := P.exists_hor
  refine ⟨(h - c - 1).val, ?_⟩
  rw [ZMod.natCast_rightInverse]
  rwa [show c + 1 + (h - c - 1) = h by ring]

theorem ex_bwd (c : ZMod n) : ∃ k : ℕ, P.hor (c-1-k) := by
  obtain ⟨h, hh⟩ := P.exists_hor
  refine ⟨(c - h - 1).val, ?_⟩
  rw [ZMod.natCast_rightInverse]
  rwa [show c - 1 - (c - h - 1) = h by ring]

/-- the number of vertical edges after the edge `c` -/
def len (c : ZMod n) : ℕ := Nat.find (P.ex_fwd c)
def lenB (c : ZMod n) : ℕ := Nat.find (P.ex_bwd c)

/-- the cells -/
abbrev Cell' := {i : ZMod n // P.hor i}

/-- the next and the previous cell -/
def nxt (c : P.Cell') : P.Cell' := ⟨c.1 + 1 + P.len c.1, Nat.find_spec (P.ex_fwd c.1)⟩
def prv (c : P.Cell') : P.Cell' := ⟨c.1 - 1 - P.lenB c.1, Nat.find_spec (P.ex_bwd c.1)⟩

theorem not_hor_run (c : ZMod n) (k : ℕ) (h : k < P.len c) : ¬P.hor (c+1+k) := Nat.find_min (P.ex_fwd c) h
theorem not_hor_runB (c : ZMod n) (k : ℕ) (h : k < P.lenB c) : ¬P.hor (c-1-k) := Nat.find_min (P.ex_bwd c) h

theorem prv_nxt (c : P.Cell') : P.prv (P.nxt c) = c := by
  have e : P.lenB (P.nxt c).1 = P.len c.1 := by
    unfold lenB
    rw [Nat.find_eq_iff]
    constructor
    · show P.hor (c.1 + 1 + P.len c.1 - 1 - P.len c.1)
      rw [show c.1 + 1 + (P.len c.1 : ZMod n) - 1 - P.len c.1 = c.1 by ring]; exact c.2
    · intro k hk h
      refine P.not_hor_run c.1 (P.len c.1 - 1 - k) (by omega) ?_
      have : c.1 + 1 + ((P.len c.1 - 1 - k : ℕ) : ZMod n) = (P.nxt c).1 - 1 - k := by
        show _ = c.1 + 1 + (P.len c.1 : ZMod n) - 1 - k
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rwa [this]
  apply Subtype.ext
  show (P.nxt c).1 - 1 - P.lenB (P.nxt c).1 = c.1
  rw [e]; show c.1 + 1 + (P.len c.1 : ZMod n) - 1 - P.len c.1 = c.1
  ring

theorem nxt_prv (c : P.Cell') : P.nxt (P.prv c) = c := by
  have e : P.len (P.prv c).1 = P.lenB c.1 := by
    unfold len
    rw [Nat.find_eq_iff]
    constructor
    · show P.hor (c.1 - 1 - P.lenB c.1 + 1 + P.lenB c.1)
      rw [show c.1 - 1 - (P.lenB c.1 : ZMod n) + 1 + P.lenB c.1 = c.1 by ring]; exact c.2
    · intro k hk h
      refine P.not_hor_runB c.1 (P.lenB c.1 - 1 - k) (by omega) ?_
      have : c.1 - 1 - ((P.lenB c.1 - 1 - k : ℕ) : ZMod n) = (P.prv c).1 + 1 + k := by
        show _ = c.1 - 1 - (P.lenB c.1 : ZMod n) + 1 + k
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rwa [this]
  apply Subtype.ext
  show (P.prv c).1 + 1 + P.len (P.prv c).1 = c.1
  rw [e]; show c.1 - 1 - (P.lenB c.1 : ZMod n) + 1 + P.lenB c.1 = c.1
  ring

/-- going to the next cell, as a permutation of the cells -/
def next : Equiv.Perm P.Cell' := ⟨P.nxt, P.prv, P.prv_nxt, P.nxt_prv⟩

theorem len_lt (c : P.Cell') : P.len c.1 < n := by
  have t := P.two_lt
  have : P.len c.1 ≤ n - 1 := by
    refine Nat.find_le ?_
    have : c.1 + 1 + ((n-1 : ℕ) : ZMod n) = c.1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]; ring
    rw [this]; exact c.2
  omega

/-- from each cell every cell is reached: there is one cycle -/
theorem reach (a b : P.Cell') : ∃ k : ℕ, (P.next ^ k) a = b := by
  have key : ∀ d : ℕ, ∀ a : P.Cell', (b.1 - a.1).val = d → ∃ k : ℕ, (P.next ^ k) a = b := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a hd
      by_cases e : a = b
      · exact ⟨0, by simpa using e⟩
      have dpos : d ≠ 0 := by
        intro z
        rw [z, ZMod.val_eq_zero, sub_eq_zero] at hd
        exact e (Subtype.ext hd.symm)
      have dn : d < n := by rw [← hd]; exact ZMod.val_lt _
      have bd : b.1 = a.1 + d := by rw [← hd, ZMod.natCast_rightInverse]; ring
      have le : P.len a.1 + 1 ≤ d := by
        have : P.len a.1 ≤ d - 1 := by
          refine Nat.find_le ?_
          have : a.1 + 1 + ((d-1 : ℕ) : ZMod n) = b.1 := by
            rw [bd, Nat.cast_sub (by omega), Nat.cast_one]; ring
          rw [this]; exact b.2
        omega
      have val : (b.1 - (P.next a).1).val = d - (P.len a.1 + 1) := by
        have : b.1 - (P.next a).1 = ((d - (P.len a.1 + 1) : ℕ) : ZMod n) := by
          show b.1 - (a.1 + 1 + (P.len a.1 : ZMod n)) = _
          rw [bd, Nat.cast_sub le, Nat.cast_add, Nat.cast_one]; ring
        rw [this, ZMod.val_natCast_of_lt (by omega)]
      obtain ⟨k, hk⟩ := ih _ (by omega) (P.next a) val
      exact ⟨k+1, by rw [pow_succ, Equiv.Perm.mul_apply]; exact hk⟩
  exact key _ a rfl

/-! ### Positions -/

/-- height and horizontal position of a vertex -/
def z (i : ZMod n) : ℤ := (P.v i).2.2
def xy (i : ZMod n) : ℤ × ℤ := ((P.v i).1, (P.v i).2.1)

/-- the horizontal and vertical part of a step -/
def hv (c : Step) : ℤ × ℤ := (c.vec.1, c.vec.2.1)
def zv (c : Step) : ℤ := c.vec.2.2

theorem xy_succ (i : ZMod n) : P.xy (i+1) = P.xy i + hv (P.w i) := by
  unfold xy hv; rw [v_succ]; rfl
theorem z_succ (i : ZMod n) : P.z (i+1) = P.z i + zv (P.w i) := by
  unfold z zv; rw [v_succ]; rfl

theorem hor_step : ∀ a : Step, a.val < 4 → zv a = 0 := by decide
theorem vert_step : ∀ a : Step, ¬a.val < 4 → hv a = 0 ∧ zv a = if a = 4 then 1 else -1 := by decide

theorem vertex_eq (i j : ZMod n) (h1 : P.xy i = P.xy j) (h2 : P.z i = P.z j) : i = j := by
  apply P.v_injective
  unfold xy at h1
  unfold z at h2
  rw [Prod.mk.injEq] at h1
  exact Prod.ext h1.1 (Prod.ext h1.2 h2)

/-- heights at which the polygon enters and leaves the column of `c` -/
def zin (c : P.Cell') : ℤ := P.z (c.1+1)
def zout (c : P.Cell') : ℤ := P.z (P.next c).1
def lo (c : P.Cell') : ℤ := min (P.zin c) (P.zout c)
def hi (c : P.Cell') : ℤ := max (P.zin c) (P.zout c)
/-- twice the level -/
def M (c : P.Cell') : ℤ := P.zin c + P.zout c
/-- the vertical displacement in the cell -/
def del (c : P.Cell') : ℤ := P.zout c - P.zin c
/-- the site -/
def site (c : P.Cell') : ℤ × ℤ := P.xy (c.1+1)

theorem zin_eq (c : P.Cell') : P.zin c = P.z c.1 := by
  unfold zin; rw [z_succ, hor_step _ c.2, add_zero]

theorem run_letter (c : ZMod n) (k : ℕ) (hk : k < P.len c) : P.w (c+1+k) = P.w (c+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := ih (by omega)
    have h1 := P.not_hor_run c k (by omega)
    have h2 := P.not_hor_run c (k+1) hk
    have b := P.back (c+1+k)
    rw [show c+1+(k:ZMod n)+1 = c+1+((k+1 : ℕ) : ZMod n) by push_cast; ring] at b
    rw [vertical_eq _ _ h1 h2 b, a]

/-- the direction of the run: `1` up, `-1` down -/
def sg (c : ZMod n) : ℤ := if P.w (c+1) = 4 then 1 else -1

theorem sg_cases (c : ZMod n) : P.sg c = 1 ∨ P.sg c = -1 := by unfold sg; split <;> simp

theorem run (c : ZMod n) (k : ℕ) (hk : k ≤ P.len c) :
    P.xy (c+1+k) = P.xy (c+1) ∧ P.z (c+1+k) = P.z (c+1) + k * P.sg c := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have h1 := P.not_hor_run c k (by omega)
    have l := P.run_letter c k (by omega)
    obtain ⟨u, t⟩ := vert_step _ h1
    have e : c+1+((k+1 : ℕ) : ZMod n) = c+1+(k:ZMod n)+1 := by push_cast; ring
    rw [e, xy_succ, z_succ, u, t, l, a, b]
    refine ⟨add_zero _, ?_⟩
    unfold sg; push_cast; ring

theorem zout_eq (c : P.Cell') : P.zout c = P.zin c + P.len c.1 * P.sg c.1 :=
  (P.run c.1 _ le_rfl).2

theorem site_next_in (c : P.Cell') : P.xy (P.next c).1 = P.site c := (P.run c.1 _ le_rfl).1

theorem len_eq (c : P.Cell') : (P.len c.1 : ℤ) = P.hi c - P.lo c := by
  have := P.zout_eq c
  unfold hi lo
  rcases P.sg_cases c.1 with h | h <;> rw [h] at this <;> omega

/-- every level of the column is taken by a vertex of the cell -/
theorem column_vertex (c : P.Cell') (y : ℤ) (h1 : P.lo c ≤ y) (h2 : y ≤ P.hi c) :
    ∃ k : ℕ, k ≤ P.len c.1 ∧ P.xy (c.1+1+k) = P.site c ∧ P.z (c.1+1+k) = y := by
  have out := P.zout_eq c
  have l := P.len_eq c
  simp only [hi, lo] at h1 h2 l
  refine ⟨(y - P.zin c).natAbs, by omega, ?_⟩
  have k : (y - P.zin c).natAbs ≤ P.len c.1 := by omega
  obtain ⟨a, b⟩ := P.run c.1 _ k
  refine ⟨a, ?_⟩
  rw [b]; change P.zin c + _ = y
  rcases P.sg_cases c.1 with h | h <;> rw [h] at out ⊢ <;> omega

/-- **Columns over one site are disjoint.** -/
theorem disjoint_columns (c d : P.Cell') (ne : c ≠ d) (s : P.site c = P.site d) :
    P.hi c < P.lo d ∨ P.hi d < P.lo c := by
  by_contra h
  have lc := P.len_eq c
  have ld := P.len_eq d
  obtain ⟨y, a1, a2, b1, b2⟩ : ∃ y, P.lo c ≤ y ∧ y ≤ P.hi c ∧ P.lo d ≤ y ∧ y ≤ P.hi d :=
    ⟨max (P.lo c) (P.lo d), by omega, by omega, by omega, by omega⟩
  obtain ⟨k, hk, xk, zk⟩ := P.column_vertex c y a1 a2
  obtain ⟨m, hm, xm, zm⟩ := P.column_vertex d y b1 b2
  have e := P.vertex_eq (c.1+1+k) (d.1+1+m) (by rw [xk, xm, s]) (by rw [zk, zm])
  have key : ∀ (c d : P.Cell') (k m : ℕ), c ≠ d → k ≤ m → m ≤ P.len d.1 → c.1+1+(k:ZMod n) = d.1+1+m → False := by
    intro c d k m ne km hm e
    have ce : c.1 = d.1 + ((m - k : ℕ) : ZMod n) := by
      rw [Nat.cast_sub km]; linear_combination e
    rcases Nat.eq_zero_or_pos (m - k) with z | z
    · rw [z, Nat.cast_zero, add_zero] at ce; exact ne (Subtype.ext ce)
    · refine P.not_hor_run d.1 (m - k - 1) (by omega) ?_
      have : d.1 + 1 + ((m - k - 1 : ℕ) : ZMod n) = c.1 := by
        rw [ce, Nat.cast_sub (show 1 ≤ m - k by omega), Nat.cast_one]; ring
      rw [this]; exact c.2
  rcases le_total k m with km | km
  · exact key c d k m ne km hm e
  · exact key d c m k (Ne.symm ne) km hk e.symm

/-- **Lemma 2.** Two cells over one site, `d` above `c`: the difference of their levels is
`g = gap + (len c + len d) / 2` with `gap ≥ 1`. So `g ≥ 1`; `g = 1` only for `H, H`; `g = 3/2` only for
`T, H`; otherwise `g ≥ 2`. (`M` is twice the level.) -/
theorem lemma2 (c d : P.Cell') (s : P.site c = P.site d) (above : P.hi c < P.lo d) :
    P.M d - P.M c = 2 * (P.lo d - P.hi c) + P.len c.1 + P.len d.1 := by
  have lc := P.len_eq c
  have ld := P.len_eq d
  have e : ∀ c : P.Cell', P.M c = P.lo c + P.hi c := fun c => by unfold M lo hi; omega
  rw [e, e]; omega

theorem lemma2_abs (c d : P.Cell') (ne : c ≠ d) (s : P.site c = P.site d) : 2 ≤ |P.M d - P.M c| := by
  rcases P.disjoint_columns c d ne s with h | h
  · have := P.lemma2 c d s h
    rw [abs_of_nonneg (by omega)]; omega
  · have := P.lemma2 d c s.symm h
    rw [abs_of_nonpos (by omega)]; omega

/-! ### Neighbours above -/

/-- `d` is over the same site as `c`, above it, with `g < 2` -/
def Above (c d : P.Cell') : Prop := P.site c = P.site d ∧ 2 ≤ P.M d - P.M c ∧ P.M d - P.M c ≤ 3

instance : DecidableRel P.Above := fun c d => by unfold Above; infer_instance

theorem above_order {c d : P.Cell'} (h : P.Above c d) : P.hi c < P.lo d ∧ P.len c.1 + P.len d.1 ≤ 1 := by
  obtain ⟨s, a, b⟩ := h
  have ne : c ≠ d := fun e => by rw [e] at a; omega
  rcases P.disjoint_columns c d ne s with h | h
  · have := P.lemma2 c d s h; exact ⟨h, by omega⟩
  · have := P.lemma2 d c s.symm h; omega

/-- **At most one piece with `g < 2` above a cell.** -/
theorem above_unique {c d d' : P.Cell'} (h : P.Above c d) (h' : P.Above c d') : d = d' := by
  by_contra ne
  have := P.lemma2_abs d d' ne (h.1.symm.trans h'.1)
  have a := h.2; have b := h'.2
  rw [le_abs] at this; omega

/-- **At most one piece with `g < 2` below a cell.** -/
theorem below_unique {c c' d : P.Cell'} (h : P.Above c d) (h' : P.Above c' d) : c = c' := by
  by_contra ne
  have := P.lemma2_abs c c' ne (h.1.trans h'.1.symm)
  have a := h.2; have b := h'.2
  rw [le_abs] at this; omega

/-! ### Sides -/

/-- the side by which the polygon enters the cell, and the side by which it leaves, as directions from the site -/
def fin (c : P.Cell') : Step := (P.w c.1).opp
def fout (c : P.Cell') : Step := P.w (P.next c).1

/-- a reversal (both sides the same) has at least two vertical edges -/
theorem reversal_len (c : P.Cell') (h : P.fin c = P.fout c) : 2 ≤ P.len c.1 := by
  unfold fin fout at h
  have e : (P.next c).1 = c.1 + 1 + P.len c.1 := rfl
  rw [e] at h
  rcases Nat.lt_or_ge (P.len c.1) 2 with l | l
  · exfalso
    interval_cases hl : P.len c.1
    · exact P.back c.1 (by rw [Nat.cast_zero, add_zero] at h; exact h.symm)
    · exact P.uturn c.1 (by rw [Nat.cast_one, add_assoc, one_add_one_eq_two] at h; exact h.symm)
  · exact l

end Lattice.Polygon
