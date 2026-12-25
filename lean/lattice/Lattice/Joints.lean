/- The joints of the curve `Q`, seen along one axis, and their mean cost (Section 3 of file 10).

The *pieces* of `Q` are the cells that are not reversals (`fin ≠ fout`). A joint leads from a piece to the next
piece; the cells between them are reversals. With `D` the level difference and `t` the turn, both in the units of
file 10, the mean cost over `c` and the two structures is `max(|D|/2, |t|)` (`lemma3`); through reversals it is
`|D|/2`. Result: `sum_jointCost_le`, the cost of all joints of the three views is at most `n/2 + turning4/4`. -/
import Lattice.PolygonBound

namespace Lattice.Polygon

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-- a reversal: the polygon leaves the column by the side it came in -/
def IsRev (c : P.Cell') : Prop := P.fin c = P.fout c

instance : DecidablePred P.IsRev := fun c => by unfold IsRev; infer_instance

/-- the direction of the piece of a cell, in units of 1/4 half-turn -/
def dirq (c : P.Cell') : ℕ := qdir (P.w c.1) (P.fout c)

theorem exists_piece (c : P.Cell') (h : ¬P.IsRev c) : ∃ k, 0 < k ∧ ¬P.IsRev ((P.next ^ k) c) :=
  ⟨orderOf P.next, orderOf_pos _, by rwa [pow_orderOf_eq_one]⟩

/-- the number of cells to the next piece -/
def gap (c : P.Cell') : ℕ := if h : ¬P.IsRev c then Nat.find (P.exists_piece c h) else 1

/-- the next piece -/
def nextPiece (c : P.Cell') : P.Cell' := (P.next ^ P.gap c) c

/-- the mean cost of the joint after the piece of `c` (0 for a reversal, which has no piece) -/
noncomputable def jointCost (c : P.Cell') : ℝ :=
  if P.IsRev c then 0
  else max (|(P.M (P.nextPiece c) : ℝ) - P.M c| / 4)
    (if P.gap c = 1 then (turnAbs (P.dirq c) (P.dirq (P.next c)) : ℝ) / 4 else 0)

theorem gap_spec {c : P.Cell'} (h : ¬P.IsRev c) : 0 < P.gap c ∧ ¬P.IsRev (P.nextPiece c) := by
  have := Nat.find_spec (P.exists_piece c h)
  unfold nextPiece gap
  rw [dif_pos h]
  exact this

theorem rev_between {c : P.Cell'} (h : ¬P.IsRev c) {j : ℕ} (j0 : 0 < j) (j1 : j < P.gap c) :
    P.IsRev ((P.next ^ j) c) := by
  rw [gap, dif_pos h] at j1
  have := Nat.find_min (P.exists_piece c h) j1
  by_contra x
  exact this ⟨j0, x⟩

/-! ### The level difference -/

theorem abs_del (c : P.Cell') : |P.del c| = P.len c.1 := by
  have d : P.del c = P.len c.1 * P.sg c.1 := by unfold del; rw [zout_eq]; ring
  rw [d]; rcases P.sg_cases c.1 with s | s <;> rw [s] <;> simp

theorem M_next (c : P.Cell') : P.M (P.next c) - P.M c = P.del c + P.del (P.next c) := by
  unfold M del; rw [zin_next]; ring

theorem abs_M_iterate (c : P.Cell') (k : ℕ) (k0 : 0 < k) :
    |P.M ((P.next ^ k) c) - P.M c|
      ≤ P.len c.1 + P.len ((P.next ^ k) c).1 + 2 * ∑ j ∈ Finset.Ico 1 k, (P.len ((P.next ^ j) c).1 : ℤ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have e : (P.next ^ (k+1)) c = P.next ((P.next ^ k) c) := by rw [pow_succ', Equiv.Perm.mul_apply]
    have step : |P.M ((P.next ^ (k+1)) c) - P.M ((P.next ^ k) c)|
        ≤ P.len ((P.next ^ k) c).1 + P.len ((P.next ^ (k+1)) c).1 := by
      rw [e, M_next, ← abs_del, ← abs_del]; exact abs_add_le _ _
    rcases Nat.eq_zero_or_pos k with z | z
    · subst z
      simp only [zero_add, pow_one, pow_zero, Equiv.Perm.one_apply, Finset.Ico_self, Finset.sum_empty,
        mul_zero, add_zero] at step ⊢
      exact step
    · have r := ih z
      have t := abs_sub_le (P.M ((P.next ^ (k+1)) c)) (P.M ((P.next ^ k) c)) (P.M c)
      rw [Finset.sum_Ico_succ_top (show 1 ≤ k by omega)]
      omega

/-! ### What the joints receive -/

def pieces : Finset P.Cell' := Finset.univ.filter fun c => ¬P.IsRev c

theorem mem_pieces {c : P.Cell'} : c ∈ P.pieces ↔ ¬P.IsRev c := by simp [pieces]

theorem pow_cancel {a b : P.Cell'} {i j : ℕ} (h : i ≤ j) (e : (P.next ^ i) a = (P.next ^ j) b) :
    a = (P.next ^ (j - i)) b := by
  refine (P.next ^ i).injective ?_
  rw [e, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h]

theorem nextPiece_inj : Set.InjOn P.nextPiece P.pieces := by
  have key : ∀ a b, ¬P.IsRev a → ¬P.IsRev b → P.gap a ≤ P.gap b → P.nextPiece a = P.nextPiece b → a = b := by
    intro a b ha hb le e
    have x := P.pow_cancel le e
    rcases Nat.eq_zero_or_pos (P.gap b - P.gap a) with z | z
    · rwa [z, pow_zero, Equiv.Perm.one_apply] at x
    · have := P.rev_between hb z (by have := (P.gap_spec ha).1; omega)
      rw [← x] at this
      exact absurd this ha
  intro a ha b hb e
  rw [Finset.mem_coe, mem_pieces] at ha hb
  rcases le_total (P.gap a) (P.gap b) with le | le
  · exact key a b ha hb le e
  · exact (key b a hb ha le e.symm).symm

theorem sum_nextPiece (f : P.Cell' → ℤ) : ∑ c ∈ P.pieces, f (P.nextPiece c) = ∑ c ∈ P.pieces, f c := by
  have sub : P.pieces.image P.nextPiece = P.pieces := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun c hc => ?_)
      (Finset.card_image_of_injOn P.nextPiece_inj).ge
    rw [mem_pieces] at hc ⊢
    exact (P.gap_spec hc).2
  conv_rhs => rw [← sub]
  rw [Finset.sum_image P.nextPiece_inj]

theorem sum_between (f : P.Cell' → ℤ) (f0 : ∀ c, 0 ≤ f c) :
    ∑ c ∈ P.pieces, ∑ j ∈ Finset.Ico 1 (P.gap c), f ((P.next ^ j) c)
      ≤ ∑ c ∈ Finset.univ.filter P.IsRev, f c := by
  rw [Finset.sum_sigma' P.pieces (fun c => Finset.Ico 1 (P.gap c)) (fun c j => f ((P.next ^ j) c))]
  have inj : Set.InjOn (fun p : Σ _ : P.Cell', ℕ => (P.next ^ p.2) p.1)
      (P.pieces.sigma fun c => Finset.Ico 1 (P.gap c)) := by
    have key : ∀ (a b : P.Cell') (i j : ℕ), ¬P.IsRev a → ¬P.IsRev b → j < P.gap b → i ≤ j →
        (P.next ^ i) a = (P.next ^ j) b → a = b ∧ i = j := by
      intro a b i j ha hb hj le e
      have x := P.pow_cancel le e
      rcases Nat.eq_zero_or_pos (j - i) with z | z
      · rw [z, pow_zero, Equiv.Perm.one_apply] at x; exact ⟨x, by omega⟩
      · have := P.rev_between hb z (by omega)
        rw [← x] at this
        exact absurd this ha
    rintro ⟨a, i⟩ hp ⟨b, j⟩ hq e
    rw [Finset.mem_coe, Finset.mem_sigma, mem_pieces, Finset.mem_Ico] at hp hq
    rcases le_total i j with le | le
    · obtain ⟨u, v⟩ := key a b i j hp.1 hq.1 hq.2.2 le e
      subst u v; rfl
    · obtain ⟨u, v⟩ := key b a j i hq.1 hp.1 hp.2.2 le e.symm
      subst u v; rfl
  rw [← Finset.sum_image (f := f) inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun p hp => ?_) fun c _ _ => f0 c
  rw [Finset.mem_sigma, mem_pieces, Finset.mem_Ico] at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact P.rev_between hp.1 (by omega) hp.2.2

/-- the excess of the joint after `c`, in units of 1/4 -/
def excess (c : P.Cell') : ℕ :=
  if ¬P.IsRev c ∧ P.gap c = 1 then turnAbs (P.dirq c) (P.dirq (P.next c)) - (P.len c.1 + P.len (P.next c).1) else 0

theorem jointCost_le {c : P.Cell'} (h : ¬P.IsRev c) :
    4 * P.jointCost c ≤ (P.len c.1 : ℝ) + P.len (P.nextPiece c).1
      + 2 * ∑ j ∈ Finset.Ico 1 (P.gap c), (P.len ((P.next ^ j) c).1 : ℝ) + P.excess c := by
  have g := (P.gap_spec h).1
  have d := P.abs_M_iterate c (P.gap c) g
  change |P.M (P.nextPiece c) - P.M c| ≤ (P.len c.1 : ℤ) + P.len (P.nextPiece c).1 + _ at d
  have d' : |(P.M (P.nextPiece c) : ℝ) - P.M c| ≤ (P.len c.1 : ℝ) + P.len (P.nextPiece c).1
      + 2 * ∑ j ∈ Finset.Ico 1 (P.gap c), (P.len ((P.next ^ j) c).1 : ℝ) := by exact_mod_cast d
  have s0 : (0:ℝ) ≤ ∑ j ∈ Finset.Ico 1 (P.gap c), (P.len ((P.next ^ j) c).1 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have e0 : (0:ℝ) ≤ P.excess c := Nat.cast_nonneg _
  unfold jointCost
  rw [if_neg h]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  refine max_le (by linarith) ?_
  split
  · rename_i g1
    have np : P.nextPiece c = P.next c := by unfold nextPiece; rw [g1, pow_one]
    have t : turnAbs (P.dirq c) (P.dirq (P.next c)) ≤ P.excess c + (P.len c.1 + P.len (P.next c).1) := by
      unfold excess; rw [if_pos ⟨h, g1⟩]; omega
    have t' : (turnAbs (P.dirq c) (P.dirq (P.next c)) : ℝ)
        ≤ P.excess c + ((P.len c.1 : ℝ) + P.len (P.next c).1) := by exact_mod_cast t
    rw [np]; linarith
  · have := Nat.cast_nonneg (α := ℝ) (P.len c.1)
    have := Nat.cast_nonneg (α := ℝ) (P.len (P.nextPiece c).1)
    linarith

theorem sum_jointCost_le_len : 4 * ∑ c, P.jointCost c
    ≤ 2 * ∑ c : P.Cell', (P.len c.1 : ℝ) + ∑ c ∈ P.pieces, (P.excess c : ℝ) := by
  have z : ∑ c, P.jointCost c = ∑ c ∈ P.pieces, P.jointCost c := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
    rw [mem_pieces, not_not] at hc
    unfold jointCost; rw [if_pos hc]
  rw [z, Finset.mul_sum]
  refine (Finset.sum_le_sum fun c hc => P.jointCost_le (P.mem_pieces.1 hc)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have a : ∑ c ∈ P.pieces, (P.len (P.nextPiece c).1 : ℤ) = ∑ c ∈ P.pieces, (P.len c.1 : ℤ) :=
    P.sum_nextPiece fun c => (P.len c.1 : ℤ)
  have a' : ∑ c ∈ P.pieces, (P.len (P.nextPiece c).1 : ℝ) = ∑ c ∈ P.pieces, (P.len c.1 : ℝ) := by
    exact_mod_cast a
  have b : ∑ c ∈ P.pieces, ∑ j ∈ Finset.Ico 1 (P.gap c), (P.len ((P.next ^ j) c).1 : ℤ)
      ≤ ∑ c ∈ Finset.univ.filter P.IsRev, (P.len c.1 : ℤ) :=
    P.sum_between (fun c => (P.len c.1 : ℤ)) fun c => Int.natCast_nonneg _
  have b' : ∑ c ∈ P.pieces, ∑ j ∈ Finset.Ico 1 (P.gap c), (P.len ((P.next ^ j) c).1 : ℝ)
      ≤ ∑ c ∈ Finset.univ.filter P.IsRev, (P.len c.1 : ℝ) := by exact_mod_cast b
  have s : ∑ c ∈ Finset.univ.filter P.IsRev, (P.len c.1 : ℝ) + ∑ c ∈ P.pieces, (P.len c.1 : ℝ)
      = ∑ c : P.Cell', (P.len c.1 : ℝ) := Finset.sum_filter_add_sum_filter_not _ _ _
  rw [a']; linarith

/-! ### The excess is counted by the windows -/

/-- the term of `turning4` for the vertical axis -/
def turnAt (i : ZMod n) : ℤ :=
  turnView (hcode 2 (P.w (i+1))) (hcode 2 (P.w (i+2))) (hcode 2 (P.w (i+3))) (hcode 2 (P.w (i+4)))
    (hcode 2 (P.w (i+5))) (P.w (i+2) == P.w (i+4))

theorem code_hor : ∀ a : Step, a.val < 4 → hcode 2 a ≠ 0 := by decide
theorem code_vert : ∀ a : Step, ¬a.val < 4 → hcode 2 a = 0 := by decide
theorem ang_symm : ∀ a b : Step, a.val < 4 → b.val < 4 → b ≠ a.opp → ang (hcode 2 a) (hcode 2 b) = ang (hcode 2 b) (hcode 2 a) := by
  decide
theorem turnAbs_symm : ∀ a b : Step, ∀ c d : Step,
    turnAbs (ang (hcode 2 a) (hcode 2 b)) (ang (hcode 2 c) (hcode 2 d))
      = turnAbs (ang (hcode 2 c) (hcode 2 d)) (ang (hcode 2 a) (hcode 2 b)) := by decide +kernel

/-- the two halves of a window: the joints at the lower and at the upper end of a `T` piece -/
def half (i : ZMod n) : Bool → ℤ
  | false =>
    if hcode 2 (P.w (i+3)) ≠ 0 then P.turnAt i
    else if hcode 2 (P.w (i+2)) ≠ 0 ∧ hcode 2 (P.w (i+4)) ≠ 0 ∧ hcode 2 (P.w (i+1)) ≠ 0 then
      ((turnAbs (ang (hcode 2 (P.w (i+1))) (hcode 2 (P.w (i+2))))
        (ang (hcode 2 (P.w (i+2))) (hcode 2 (P.w (i+4)))) - 1 : ℕ) : ℤ)
    else 0
  | true =>
    if hcode 2 (P.w (i+3)) ≠ 0 then 0
    else if hcode 2 (P.w (i+2)) ≠ 0 ∧ hcode 2 (P.w (i+4)) ≠ 0 ∧ hcode 2 (P.w (i+5)) ≠ 0 then
      ((turnAbs (ang (hcode 2 (P.w (i+5))) (hcode 2 (P.w (i+4))))
        (ang (hcode 2 (P.w (i+2))) (hcode 2 (P.w (i+4)))) - 1 : ℕ) : ℤ)
    else 0

theorem turnAt_nonneg (i : ZMod n) (h : hcode 2 (P.w (i+3)) ≠ 0) : 0 ≤ P.turnAt i := by
  unfold turnAt turnView
  rw [if_pos h]
  split
  · exact Int.natCast_nonneg _
  split
  · rename_i hh
    have v : ∀ a : Step, hcode 2 a = 0 → ¬a.val < 4 := fun a ha x => code_hor a x ha
    have u := P.uturn (i+2)
    rw [show i + 2 + 2 = i + 4 by ring] at u
    have same := vertical_eq _ _ (v _ hh.1) (v _ hh.2.1) u
    simp only [same, beq_self_eq_true, if_true]
    exact Int.natCast_nonneg _
  · exact le_rfl

theorem half_nonneg (i : ZMod n) (b : Bool) : 0 ≤ P.half i b := by
  cases b
  · simp only [half]
    split
    · exact P.turnAt_nonneg i ‹_›
    split <;> exact Int.natCast_nonneg _
  · simp only [half]
    split
    · exact le_rfl
    split <;> exact Int.natCast_nonneg _

theorem half_sum (i : ZMod n) (h : 0 ≤ P.turnAt i) : P.half i false + P.half i true ≤ P.turnAt i := by
  simp only [half]
  by_cases h3 : hcode 2 (P.w (i+3)) ≠ 0
  · rw [if_pos h3, if_pos h3, add_zero]
  · rw [if_neg h3, if_neg h3]
    unfold turnAt at h ⊢
    unfold turnView at h ⊢
    rw [if_neg h3] at h ⊢
    by_cases c : hcode 2 (P.w (i+2)) ≠ 0 ∧ hcode 2 (P.w (i+4)) ≠ 0
    · rw [if_pos c]
      by_cases a : hcode 2 (P.w (i+1)) ≠ 0 <;> by_cases b : hcode 2 (P.w (i+5)) ≠ 0 <;>
        simp [c.1, c.2, a, b]
    · rw [if_neg c, if_neg (fun x => c ⟨x.1, x.2.1⟩), if_neg (fun x => c ⟨x.1, x.2.1⟩), add_zero]

theorem turnAt_nonneg_all (i : ZMod n) : 0 ≤ P.turnAt i := by
  by_cases h : hcode 2 (P.w (i+3)) ≠ 0
  · exact P.turnAt_nonneg i h
  · unfold turnAt turnView
    rw [if_neg h]
    split
    · exact Int.natCast_nonneg _
    · exact le_rfl

/-- the window half that pays for the excess of the joint after `c` -/
def place (c : P.Cell') : ZMod n × Bool :=
  if P.len c.1 = 1 ∧ P.len (P.next c).1 = 0 then (c.1 - 2, true)
  else if P.len c.1 = 0 ∧ P.len (P.next c).1 = 1 then ((P.next c).1 - 2, false)
  else ((P.next c).1 - 3, false)

theorem vert_after (c : P.Cell') (h : 0 < P.len c.1) : ¬(P.w (c.1+1)).val < 4 := by
  have := P.not_hor_run c.1 0 h
  simpa [hor] using this

theorem next_edge0 (c : P.Cell') (h : P.len c.1 = 0) : (P.next c).1 = c.1 + 1 := by
  rw [next_val, h, Nat.cast_zero, add_zero]
theorem next_edge1 (c : P.Cell') (h : P.len c.1 = 1) : (P.next c).1 = c.1 + 2 := by
  rw [next_val, h, Nat.cast_one]; ring

/-- what a joint with positive excess looks like -/
theorem excess_pos {c : P.Cell'} (h : 0 < P.excess c) :
    P.excess c = turnAbs (P.dirq c) (P.dirq (P.next c)) - (P.len c.1 + P.len (P.next c).1) ∧
      P.len c.1 + P.len (P.next c).1 ≤ 2 ∧ P.len c.1 ≤ 1 ∧ P.len (P.next c).1 ≤ 1 ∧ ¬P.IsRev (P.next c) := by
  have bound : ∀ a b d : Step, a.val < 4 → b.val < 4 → d.val < 4 → b ≠ a.opp → d ≠ b.opp →
      turnAbs (ang (hcode 2 a) (hcode 2 b)) (ang (hcode 2 b) (hcode 2 d)) ≤ 2 := by decide +kernel
  unfold excess at h ⊢
  split at h
  swap
  · omega
  rename_i g
  obtain ⟨pc, g1⟩ := g
  rw [if_pos ⟨pc, g1⟩]
  have pn : ¬P.IsRev (P.next c) := by
    have := (P.gap_spec pc).2
    unfold nextPiece at this
    rwa [g1, pow_one] at this
  have o : ∀ a b : Step, a.opp ≠ b → b ≠ a.opp := fun a b h e => h e.symm
  have t := bound (P.w c.1) (P.fout c) (P.fout (P.next c)) c.2 (P.hor_fout c) (P.hor_fout _)
    (o _ _ pc) (o _ _ pn)
  change turnAbs (P.dirq c) (P.dirq (P.next c)) ≤ 2 at t
  exact ⟨rfl, by omega, by omega, by omega, pn⟩

theorem excess_le_half (c : P.Cell') (h : 0 < P.excess c) :
    (P.excess c : ℤ) ≤ P.half (P.place c).1 (P.place c).2 := by
  obtain ⟨e, l2, lc, lb, pb⟩ := P.excess_pos h
  set b := P.next c with hb
  have hc : hcode 2 (P.w c.1) ≠ 0 := code_hor _ c.2
  have hbb : hcode 2 (P.w b.1) ≠ 0 := code_hor _ b.2
  have hn : hcode 2 (P.w (P.next b).1) ≠ 0 := code_hor _ (P.next b).2
  have dc : P.dirq c = ang (hcode 2 (P.w c.1)) (hcode 2 (P.w b.1)) := rfl
  have db : P.dirq b = ang (hcode 2 (P.w b.1)) (hcode 2 (P.w (P.next b).1)) := rfl
  have c1 : P.len c.1 = 0 ∨ P.len c.1 = 1 := by omega
  have b1 : P.len b.1 = 0 ∨ P.len b.1 = 1 := by omega
  unfold place
  rw [← hb]
  rcases c1 with c0 | c0 <;> rcases b1 with b0 | b0
  · -- H, H
    rw [if_neg (by omega), if_neg (by omega)]
    have eb : b.1 = c.1 + 1 := P.next_edge0 c c0
    have en : (P.next b).1 = b.1 + 1 := P.next_edge0 b b0
    have i2 : b.1 - 3 + 2 = c.1 := by rw [eb]; ring
    have i3 : b.1 - 3 + 3 = b.1 := by ring
    have i4 : b.1 - 3 + 4 = (P.next b).1 := by rw [en]; ring
    simp only [half, turnAt, turnView, i2, i3, i4, if_pos hbb, if_pos (And.intro hc hn)]
    rw [e, c0, b0, Nat.add_zero, Nat.sub_zero, dc, db]
  · -- H, T
    rw [if_neg (by omega), if_pos ⟨c0, b0⟩]
    have eb : b.1 = c.1 + 1 := P.next_edge0 c c0
    have en : (P.next b).1 = b.1 + 2 := P.next_edge1 b b0
    have v := P.vert_after b (by omega)
    have i1 : b.1 - 2 + 1 = c.1 := by rw [eb]; ring
    have i2 : b.1 - 2 + 2 = b.1 := by ring
    have i3 : b.1 - 2 + 3 = b.1 + 1 := by ring
    have i4 : b.1 - 2 + 4 = (P.next b).1 := by rw [en]; ring
    simp only [half, i1, i2, i3, i4, code_vert _ v, ne_eq, not_true_eq_false, if_false]
    rw [if_pos ⟨hbb, hn, hc⟩, e, c0, b0, dc, db]
  · -- T, H
    rw [if_pos ⟨c0, b0⟩]
    have eb : b.1 = c.1 + 2 := P.next_edge1 c c0
    have en : (P.next b).1 = b.1 + 1 := P.next_edge0 b b0
    have v := P.vert_after c (by omega)
    have i2 : c.1 - 2 + 2 = c.1 := by ring
    have i3 : c.1 - 2 + 3 = c.1 + 1 := by ring
    have i4 : c.1 - 2 + 4 = b.1 := by rw [eb]; ring
    have i5 : c.1 - 2 + 5 = (P.next b).1 := by rw [en, eb]; ring
    simp only [half, i2, i3, i4, i5, code_vert _ v, ne_eq, not_true_eq_false, if_false]
    rw [if_pos ⟨hc, hbb, hn⟩, e, c0, b0, dc, db, ang_symm _ _ (P.next b).2 b.2 (fun x => pb (by
      change (P.w b.1).opp = P.w (P.next b).1
      rw [x, Step.opp_opp])), turnAbs_symm]
  · -- T, T
    rw [if_neg (by omega), if_neg (by omega)]
    have eb : b.1 = c.1 + 2 := P.next_edge1 c c0
    have en : (P.next b).1 = b.1 + 2 := P.next_edge1 b b0
    have vc := P.vert_after c (by omega)
    have vb := P.vert_after b (by omega)
    have i1 : b.1 - 3 + 1 = c.1 := by rw [eb]; ring
    have i2 : b.1 - 3 + 2 = c.1 + 1 := by rw [eb]; ring
    have i3 : b.1 - 3 + 3 = b.1 := by ring
    have i4 : b.1 - 3 + 4 = b.1 + 1 := by ring
    have i5 : b.1 - 3 + 5 = (P.next b).1 := by rw [en]; ring
    have u := P.uturn (c.1+1)
    rw [show c.1 + 1 + 2 = b.1 + 1 by rw [eb]; ring] at u
    have same := vertical_eq _ _ vc vb u
    have nz : ¬(hcode 2 (P.w (c.1+1)) ≠ 0 ∧ hcode 2 (P.w (b.1+1)) ≠ 0) := fun x => x.1 (code_vert _ vc)
    simp only [half, turnAt, turnView, i1, i2, i3, i4, i5, if_pos hbb, if_neg nz]
    rw [if_pos ⟨code_vert _ vc, code_vert _ vb, hc, hn⟩]
    simp only [same, beq_self_eq_true, if_true]
    have angle : ∀ x y : ZMod n, P.w x = P.w (b.1) → ang (hcode 2 (P.w c.1)) (hcode 2 (P.w x))
        = ang (hcode 2 (P.w c.1)) (hcode 2 (P.w b.1)) := fun x _ h => by rw [h]
    rw [e, c0, b0, dc, db]

theorem place_inj : Set.InjOn P.place (Finset.univ.filter fun c => 0 < P.excess c) := by
  intro c _ d _ h
  -- `b - 2` for an `H,T` joint and `b' - 3` for another one are never equal
  have mixed : ∀ x y : P.Cell', P.len (P.next x).1 = 1 → (P.next x).1 - 2 = (P.next y).1 - 3 → False := by
    intro x y l e
    have s : (P.next y).1 = (P.next x).1 + 1 := by linear_combination -e
    have := P.vert_after (P.next x) (by omega)
    exact this (s ▸ (P.next y).2)
  unfold place at h
  by_cases a : P.len c.1 = 1 ∧ P.len (P.next c).1 = 0 <;> by_cases a' : P.len d.1 = 1 ∧ P.len (P.next d).1 = 0
  · rw [if_pos a, if_pos a'] at h
    exact Subtype.ext (sub_left_injective (congrArg Prod.fst h))
  · rw [if_pos a, if_neg a'] at h
    split at h <;> exact absurd (congrArg Prod.snd h) (by simp)
  · rw [if_neg a, if_pos a'] at h
    split at h <;> exact absurd (congrArg Prod.snd h) (by simp)
  · rw [if_neg a, if_neg a'] at h
    refine P.next.injective (Subtype.ext ?_)
    split_ifs at h with b b' b'
    · exact sub_left_injective (congrArg Prod.fst h)
    · exact (mixed c d b.2 (congrArg Prod.fst h)).elim
    · exact (mixed d c b'.2 (congrArg Prod.fst h).symm).elim
    · exact sub_left_injective (congrArg Prod.fst h)

theorem sum_excess_le : ∑ c ∈ P.pieces, (P.excess c : ℤ) ≤ ∑ i, P.turnAt i := by
  have z : ∑ c ∈ P.pieces, (P.excess c : ℤ) ≤ ∑ c ∈ Finset.univ.filter (fun c => 0 < P.excess c), (P.excess c : ℤ) := by
    have e : ∑ c ∈ Finset.univ.filter (fun c => 0 < P.excess c), (P.excess c : ℤ) = ∑ c, (P.excess c : ℤ) :=
      Finset.sum_filter_of_ne fun c _ h => by
        have : P.excess c ≠ 0 := fun x => h (by rw [x]; rfl)
        omega
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Int.natCast_nonneg _
  refine z.trans ((Finset.sum_le_sum fun c hc => P.excess_le_half c (Finset.mem_filter.1 hc).2).trans ?_)
  rw [← Finset.sum_image (f := fun p : ZMod n × Bool => P.half p.1 p.2) P.place_inj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => P.half_nonneg _ _).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool, add_comm]
  exact P.half_sum i (P.turnAt_nonneg_all i)

/-- the cost of the joints seen along the vertical axis -/
theorem jointCost_view : 4 * ∑ c, P.jointCost c
    ≤ 2 * ∑ c : P.Cell', (P.len c.1 : ℝ) + ((∑ i, P.turnAt i : ℤ) : ℝ) := by
  refine P.sum_jointCost_le_len.trans ?_
  have : ∑ c ∈ P.pieces, (P.excess c : ℝ) ≤ ((∑ i, P.turnAt i : ℤ) : ℝ) := by exact_mod_cast P.sum_excess_le
  linarith

/-! ### The three views -/

/-- the cells have at most the vertical edges -/
theorem sum_len_le : ∑ c : P.Cell', P.len c.1 ≤ (Finset.univ.filter fun i => ¬(P.w i).val < 4).card := by
  set f : (Σ _ : P.Cell', ℕ) → ZMod n := fun p => p.1.1 + 1 + p.2 with hf
  set S : Finset (Σ _ : P.Cell', ℕ) := Finset.univ.sigma fun c => Finset.range (P.len c.1) with hS
  have card : S.card = ∑ c : P.Cell', P.len c.1 := by
    rw [hS, Finset.card_sigma]; simp
  have inj : Set.InjOn f S := by
    have key : ∀ (a b : P.Cell') (i j : ℕ), i < P.len a.1 → j < P.len b.1 → i ≤ j →
        a.1 + 1 + (i:ZMod n) = b.1 + 1 + j → a = b ∧ i = j := by
      intro a b i j hi hj le e
      have x : a.1 = b.1 + ((j - i : ℕ) : ZMod n) := by
        rw [Nat.cast_sub le]; linear_combination e
      rcases Nat.eq_zero_or_pos (j - i) with z | z
      · rw [z, Nat.cast_zero, add_zero] at x; exact ⟨Subtype.ext x, by omega⟩
      · have v := P.not_hor_run b.1 (j - i - 1) (by omega)
        have : b.1 + 1 + ((j - i - 1 : ℕ) : ZMod n) = a.1 := by
          rw [x, Nat.cast_sub (show 1 ≤ j - i by omega), Nat.cast_one]; ring
        rw [this] at v
        exact absurd a.2 v
    rintro ⟨a, i⟩ hp ⟨b, j⟩ hq e
    rw [hS, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp hq
    rcases le_total i j with le | le
    · obtain ⟨u, v⟩ := key a b i j hp.2 hq.2 le e
      subst u v; rfl
    · obtain ⟨u, v⟩ := key b a j i hq.2 hp.2 le e.symm
      subst u v; rfl
  rw [← card, ← Finset.card_image_of_injOn inj]
  refine Finset.card_le_card (Finset.image_subset_iff.2 fun p hp => ?_)
  rw [hS, Finset.mem_sigma, Finset.mem_range] at hp
  have := P.not_hor_run p.1.1 p.2 hp.2
  simpa [hor, hf] using this

theorem turnAt_views : ∑ A : Fin 3, ∑ i, (P.rot A).turnAt i = turning4 P.w := by
  have h : ∀ (A : Fin 3) (a : Step), hcode 2 (Cells.rot A.val a) = hcode A.val a := by decide
  have q : ∀ (A : Fin 3) (a b : Step), (Cells.rot A.val a == Cells.rot A.val b) = (a == b) := by decide
  rw [Finset.sum_comm, turning4]
  refine Finset.sum_congr rfl fun i _ => ?_
  have w : ∀ (A : Fin 3) (j : ZMod n), (P.rot A).w j = Cells.rot A.val (P.w j) := fun _ _ => rfl
  simp only [turnAt, w, h, q, Fin.sum_univ_three, T4]
  rfl

theorem vertical_views : ∑ A : Fin 3, (Finset.univ.filter fun i => ¬((P.rot A).w i).val < 4).card = n := by
  have one : ∀ a : Step, ∑ A : Fin 3, (if ¬(Cells.rot A.val a).val < 4 then 1 else 0) = 1 := by decide
  have w : ∀ (A : Fin 3) (j : ZMod n), (P.rot A).w j = Cells.rot A.val (P.w j) := fun _ _ => rfl
  simp only [Finset.card_filter, w]
  rw [Finset.sum_comm]
  simp only [one, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]

/-- **The joints.** Over the three views the mean cost of all joints is at most `n/2 + turning4/4`. -/
theorem sum_jointCost_le : ∑ A : Fin 3, ∑ c, (P.rot A).jointCost c ≤ (n:ℝ) / 2 + (turning4 P.w : ℝ) / 4 := by
  have one : ∀ A : Fin 3, 4 * ∑ c, (P.rot A).jointCost c
      ≤ 2 * ((Finset.univ.filter fun i => ¬((P.rot A).w i).val < 4).card : ℝ)
        + ((∑ i, (P.rot A).turnAt i : ℤ) : ℝ) := by
    intro A
    refine ((P.rot A).jointCost_view).trans ?_
    have : ∑ c : (P.rot A).Cell', ((P.rot A).len c.1 : ℝ)
        ≤ ((Finset.univ.filter fun i => ¬((P.rot A).w i).val < 4).card : ℝ) := by exact_mod_cast (P.rot A).sum_len_le
    linarith
  have s := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) => one A
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at s
  have v : ∑ A : Fin 3, ((Finset.univ.filter fun i => ¬((P.rot A).w i).val < 4).card : ℝ) = n := by
    exact_mod_cast P.vertical_views
  have t : ∑ A : Fin 3, ((∑ i, (P.rot A).turnAt i : ℤ) : ℝ) = (turning4 P.w : ℝ) := by
    exact_mod_cast P.turnAt_views
  rw [v, t] at s
  linarith

end Lattice.Polygon
