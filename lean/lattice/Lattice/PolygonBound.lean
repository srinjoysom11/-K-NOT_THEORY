/- Each maximal chain of a polygon whose strands separate at both ends is a `Chain` of the model, and no
payment of a cell is counted twice. Result: `polygon_chains`.

The one theorem about a word is `word_chains`, at the end.

**What is left for stage 4** (statements about the smoothed curve `Q`; none is proved here). For each of the
three axes:
1. `alpha(K)` is at most half the mean of `sum |D_R - t| + sum |D_L + t|` over the joints plus the mean number of
   crossings of `Q` in the wrong order, summed over the two contact structures.
2. The relative order of the two strands at different sides can be chosen freely, independently for each side,
   each `c` and each structure; `f_R - f_L` can then still be computed with one common turn `t` (the writhe does
   not change except for the jump at a reversal, Section 4).
3. Hence a chain of neighbours needs at most one crossing, which can be put into any of its cells. So a `Full`
   chain has mean number of wrong crossings `Chain.cost`, and a chain with a free end (`chain_ends`) has none:
   there the next pair has `g >= 2` (Lemma 4(a), `lemma4a`), or one of its two cells is a reversal
   (`P.fin c = P.fout c`), which has no piece, so that the order at that side is free.
4. Projected pieces without a common side cross only if both are straight and perpendicular
   (`straight_crossing` shows that they are then not in the wrong order). -/
import Lattice.Chains
import Lattice.ChainThm
import Lattice.CellSym

namespace Lattice.Polygon

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### The word around a cell -/

/-- the word of a cell: one edge before the incoming edge, the incoming edge, the vertical run, the outgoing
edge and one edge after it -/
def win (c : P.Cell') : List Step := P.seg (c.1 - 1) (P.len c.1 + 4)

/-- the payment of the cell to the strand above it and to the strand below it -/
def payA (c : P.Cell') : ℕ := Cells.payAbove (P.win c)
def payB (c : P.Cell') : ℕ := Cells.payBelow (P.win c)

theorem seg_one (i : ZMod n) : P.seg i 1 = [P.w i] := by simp [seg, List.range_succ]

theorem seg_run (c : ZMod n) : P.seg (c+1) (P.len c) = List.replicate (P.len c) (P.w (c+1)) := by
  refine List.eq_replicate_iff.2 ⟨P.seg_length _ _, fun a ha => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  exact P.run_letter c k (List.mem_range.1 hk)

theorem vert_letter : ∀ a : Step, ¬a.val < 4 → a = 4 ∨ a = 5 := by decide

theorem vert_del (c : P.Cell') : vert (P.del c) = P.seg (c.1+1) (P.len c.1) := by
  rw [seg_run]
  have d : P.del c = P.len c.1 * P.sg c.1 := by unfold del; rw [zout_eq]; ring
  unfold vert
  have a : (P.del c).natAbs = P.len c.1 := by
    rw [d]; rcases P.sg_cases c.1 with s | s <;> rw [s] <;> simp
  rw [a]
  rcases Nat.eq_zero_or_pos (P.len c.1) with h | h
  · simp [h]
  · congr 1
    have v1 : ¬P.hor (c.1+1) := by
      have := P.not_hor_run c.1 0 h; simpa using this
    unfold vstep
    rcases vert_letter _ v1 with e | e
    · have s : P.sg c.1 = 1 := by unfold sg; rw [if_pos e]
      rw [if_pos (by rw [d, s]; omega), e]
    · have s : P.sg c.1 = -1 := by unfold sg; rw [if_neg (by rw [e]; decide)]
      rw [if_neg (by rw [d, s]; omega), e]

/-- the last letter before the next edge -/
def before (c : P.Cell') : Step := P.w ((P.next c).1 - 1)

theorem next_val (c : P.Cell') : (P.next c).1 = c.1 + 1 + P.len c.1 := rfl

theorem lastV_eq (c : P.Cell') : lastV (P.w c.1) (P.del c) = P.before c := by
  unfold lastV before
  have d : P.del c = P.len c.1 * P.sg c.1 := by unfold del; rw [zout_eq]; ring
  rcases Nat.eq_zero_or_pos (P.len c.1) with h | h
  · rw [if_pos (by rw [d, h]; simp), next_val, h]
    congr 1; rw [Nat.cast_zero]; ring
  · have nz : P.del c ≠ 0 := by
      rw [d]; rcases P.sg_cases c.1 with s | s <;> rw [s] <;> omega
    rw [if_neg nz]
    have v := P.vert_del c
    have e : (P.next c).1 - 1 = c.1 + 1 + ((P.len c.1 - 1 : ℕ) : ZMod n) := by
      rw [next_val, Nat.cast_sub h, Nat.cast_one]; ring
    rw [e, P.run_letter c.1 _ (by omega)]
    rw [seg_run] at v
    unfold vert at v
    have a : (P.del c).natAbs ≠ 0 := by omega
    have := congrArg List.head? v
    simp only [List.head?_replicate, if_neg a, if_neg (show P.len c.1 ≠ 0 by omega), Option.some.injEq] at this
    exact this

theorem win_eq (c : P.Cell') : P.win c =
    P.w (c.1-1) :: P.w c.1 :: (vert (P.del c) ++ [P.w (P.next c).1, P.w ((P.next c).1 + 1)]) := by
  unfold win
  rw [show P.len c.1 + 4 = (((P.len c.1 + 1) + 1) + 1) + 1 by ring, seg_succ, sub_add_cancel, seg_succ,
    show P.len c.1 + 1 + 1 = P.len c.1 + 2 by ring, seg_add, vert_del]
  congr 3
  rw [seg_succ, seg_one, next_val]

theorem win_length (c : P.Cell') (h : P.len c.1 ≤ 1) : (P.win c).length = 4 ∨ (P.win c).length = 5 := by
  unfold win; rw [seg_length]; omega

/-! ### Reading backwards -/

/-- a word read backwards -/
def back' (l : List Step) : List Step := Cells.reverseWord l

theorem back'_append (a b : List Step) : back' (a ++ b) = back' b ++ back' a := by
  simp [back', Cells.reverseWord]

theorem noBacktrack_back {l : List Step} (h : NoBacktrack l) : NoBacktrack (back' l) := by
  intro a c
  have := c.map Step.opp
  simp only [back', Cells.reverseWord, List.map_map, List.map_cons, List.map_nil] at this
  have e : Step.opp ∘ Step.opp = id := funext Step.opp_opp
  rw [e, List.map_id] at this
  have := this.reverse
  simp only [List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Step.opp_opp] at this
  exact h a this

theorem noUTurn_back {l : List Step} (h : NoUTurn l) : NoUTurn (back' l) := by
  intro a b c
  have := c.map Step.opp
  simp only [back', Cells.reverseWord, List.map_map, List.map_cons, List.map_nil] at this
  have e : Step.opp ∘ Step.opp = id := funext Step.opp_opp
  rw [e, List.map_id] at this
  have := this.reverse
  simp only [List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Step.opp_opp] at this
  exact h a b.opp this

/-! ### The chain of the model -/

/-- the vertical step and the leaving side of the upper strand, read in the direction of the lower one -/
def tdel (ε : Bool) (d : P.Cell') : ℤ := if ε then P.del d else -P.del d
def tin (ε : Bool) (d : P.Cell') : ℤ := if ε then P.zin d else P.zout d

/-- the cell of the model -/
def mcell (y : P.State) : Cell := ⟨P.del y.1, P.tdel y.2.2 y.2.1, P.fout y.1, P.fo y.2.2 y.2.1⟩

/-- the states of the chain that starts at `x` -/
def st (x : P.State) (k : ℕ) : P.State := (P.shift ^ k) x

/-- the last letter of the upper strand before its entry into `d`, and the side by which it enters -/
def ut (ε : Bool) (d : P.Cell') : Step :=
  if ε then P.w (d.1 - 1) else (P.w ((P.next d).1 + 1)).opp
def pt (ε : Bool) (d : P.Cell') : Step := (P.fi ε d).opp

/-- the letter of the upper strand after the side by which it leaves `d` -/
def yt (ε : Bool) (d : P.Cell') : Step :=
  if ε then P.w ((P.next d).1 + 1) else (P.w (d.1 - 1)).opp

/-- the chain of the model that belongs to the chain of the polygon starting at `x` -/
def toChain (x : P.State) : Chain where
  xs := P.w (x.1.1 - 1)
  xt := P.ut x.2.2 x.2.1
  ps := P.w x.1.1
  pt := P.pt x.2.2 x.2.1
  ks := P.zin x.1
  kt := P.tin x.2.2 x.2.1
  cells := (List.range (P.size x)).map fun k => P.mcell (P.st x k)
  ys := P.w ((P.next (P.st x (P.size x - 1)).1).1 + 1)
  yt := P.yt x.2.2 (P.st x (P.size x - 1)).2.1

theorem st_zero (x : P.State) : P.st x 0 = x := rfl
theorem st_succ (x : P.State) (k : ℕ) : P.st x (k+1) = P.st (P.shift x) k := by
  unfold st; rw [pow_succ, Equiv.Perm.mul_apply]

theorem range_map_st (x : P.State) (m : ℕ) :
    (List.range (m+1)).map (fun k => P.mcell (P.st x k))
      = P.mcell x :: (List.range m).map (fun k => P.mcell (P.st (P.shift x) k)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  exact congrArg _ (List.map_congr_left fun k _ => by
    simp only [Function.comp_apply, Nat.succ_eq_add_one, st_succ])

theorem st_last (x : P.State) (m : ℕ) (h : 0 < m) : P.st (P.shift x) (m-1) = P.st x m := by
  rw [← st_succ, Nat.sub_add_cancel h]

/-! ### The words -/

theorem sw_eq (y : P.State) : (P.mcell y).sw = P.seg (y.1.1+1) (P.len y.1.1 + 1) := by
  change vert (P.del y.1) ++ [P.w (P.next y.1).1] = _
  rw [vert_del, seg_add, seg_one, next_val]

/-- the body of the lower word is the segment of the polygon from the first cell to the end of the last one -/
theorem bodyS (m : ℕ) : ∀ x : P.State, ∃ L : ℕ, ((List.range m).map fun k => P.mcell (P.st x k)).flatMap Cell.sw
      = P.seg (x.1.1+1) L ∧ (P.st x m).1.1 = x.1.1 + L ∧ m ≤ L := by
  induction m with
  | zero => intro x; exact ⟨0, by simp [seg], by simp [st_zero], le_rfl⟩
  | succ m ih =>
    intro x
    obtain ⟨L, a, b, c⟩ := ih (P.shift x)
    have e : (P.shift x).1.1 = x.1.1 + ((P.len x.1.1 + 1 : ℕ) : ZMod n) := by
      change (P.next x.1).1 = _
      rw [next_val]; push_cast; ring
    refine ⟨(P.len x.1.1 + 1) + L, ?_, ?_, by omega⟩
    · rw [range_map_st, List.flatMap_cons, a, sw_eq, e, seg_add P (x.1.1+1) (P.len x.1.1 + 1) L]
      congr 2; push_cast; ring
    · rw [st_succ, b, e]; push_cast; ring

theorem tw_true (y : P.State) (h : y.2.2 = true) : (P.mcell y).tw = P.seg (y.2.1.1+1) (P.len y.2.1.1 + 1) := by
  change vert (P.tdel y.2.2 y.2.1) ++ [P.fo y.2.2 y.2.1] = _
  rw [h]
  change vert (P.del y.2.1) ++ [P.w (P.next y.2.1).1] = _
  rw [vert_del, seg_add, seg_one, next_val]

theorem vert_neg (c : P.Cell') : vert (-P.del c) = back' (vert (P.del c)) := by
  unfold vert back' Cells.reverseWord
  rw [Int.natAbs_neg, List.reverse_replicate, List.map_replicate]
  rcases eq_or_ne (P.del c) 0 with h | h
  · simp [h]
  · congr 1
    unfold vstep
    have o4 : Step.opp 4 = 5 := by decide
    have o5 : Step.opp 5 = 4 := by decide
    rcases lt_or_gt_of_ne h with h | h
    · rw [if_pos (by omega), if_neg (by omega), o5]
    · rw [if_neg (by omega), if_pos h, o4]

theorem tw_false (y : P.State) (h : y.2.2 = false) : (P.mcell y).tw = back' (P.seg y.2.1.1 (P.len y.2.1.1 + 1)) := by
  change vert (P.tdel y.2.2 y.2.1) ++ [P.fo y.2.2 y.2.1] = _
  rw [h]
  change vert (-P.del y.2.1) ++ [(P.w y.2.1.1).opp] = _
  rw [seg_succ, ← vert_del, vert_neg]
  simp [back', Cells.reverseWord]

theorem bodyT_true (m : ℕ) : ∀ x : P.State, x.2.2 = true → ∃ L : ℕ,
    ((List.range m).map fun k => P.mcell (P.st x k)).flatMap Cell.tw = P.seg (x.2.1.1+1) L ∧
      (P.st x m).2.1.1 = x.2.1.1 + L := by
  induction m with
  | zero => intro x _; exact ⟨0, by simp [seg], by simp [st_zero]⟩
  | succ m ih =>
    intro x h
    obtain ⟨L, a, b⟩ := ih (P.shift x) h
    have e : (P.shift x).2.1.1 = x.2.1.1 + ((P.len x.2.1.1 + 1 : ℕ) : ZMod n) := by
      change (P.tstep x.2.2 x.2.1).1 = _
      rw [h]
      change (P.next x.2.1).1 = _
      rw [next_val]; push_cast; ring
    refine ⟨(P.len x.2.1.1 + 1) + L, ?_, ?_⟩
    · rw [range_map_st, List.flatMap_cons, a, tw_true P x h, e, seg_add P (x.2.1.1+1) (P.len x.2.1.1 + 1) L]
      congr 2; push_cast; ring
    · rw [st_succ, b, e]; push_cast; ring

/-- for the strand read backwards: the edges from the last cell `e` up to the next cell after the first one -/
theorem bodyT_false (m : ℕ) : ∀ x : P.State, x.2.2 = false → ∃ (e : ZMod n) (L : ℕ),
    ((List.range m).map fun k => P.mcell (P.st x k)).flatMap Cell.tw = back' (P.seg e L) ∧
      e + L = (P.next x.2.1).1 ∧ (0 < m → e = (P.st x (m-1)).2.1.1) ∧ (m = 0 → L = 0) := by
  induction m with
  | zero =>
    intro x _
    exact ⟨(P.next x.2.1).1, 0, by simp [seg, back', Cells.reverseWord], by simp, by omega, fun _ => rfl⟩
  | succ m ih =>
    intro x h
    obtain ⟨e, L, a, b, c, d⟩ := ih (P.shift x) h
    have nx : (P.next (P.shift x).2.1).1 = x.2.1.1 := by
      change (P.next (P.tstep x.2.2 x.2.1)).1 = _
      rw [h]
      change (P.next (P.next.symm x.2.1)).1 = _
      rw [Equiv.apply_symm_apply]
    rw [nx] at b
    refine ⟨e, L + (P.len x.2.1.1 + 1), ?_, ?_, fun _ => ?_, by omega⟩
    · rw [range_map_st, List.flatMap_cons, a, tw_false P x h, seg_add P e L (P.len x.2.1.1 + 1), back'_append, b]
    · rw [next_val]; push_cast; linear_combination b
    · rcases Nat.eq_zero_or_pos m with z | z
      · subst z
        rw [d rfl, Nat.cast_zero, add_zero] at b
        rw [b]; rfl
      · rw [c z, Nat.add_sub_cancel, st_last P x m z]

/-- a segment with one more edge at the start and two at the end -/
theorem seg_around (e : ZMod n) (L : ℕ) :
    P.seg (e - 1) (L+3) = P.w (e-1) :: (P.seg e L ++ [P.w (e+L), P.w (e+L+1)]) := by
  rw [seg_succ, sub_add_cancel, seg_add, seg_succ, seg_one]

theorem cons_seg (e : ZMod n) (L : ℕ) : P.w e :: P.seg (e+1) L = P.seg e L ++ [P.w (e+L)] := by
  rw [← seg_succ, seg_add, seg_one]

theorem wordS_eq (x : P.State) : ∃ L : ℕ, (P.toChain x).wordS = P.seg (x.1.1 - 1) L := by
  obtain ⟨L, a, b, c⟩ := P.bodyS (P.size x) x
  have s := P.size_pos x
  refine ⟨L + 3, ?_⟩
  have last : (P.next (P.st x (P.size x - 1)).1).1 = x.1.1 + L := by
    have : (P.next (P.st x (P.size x - 1)).1) = (P.st x (P.size x)).1 := by
      have e : P.st x (P.size x) = P.shift (P.st x (P.size x - 1)) := by
        conv_lhs => rw [show P.size x = P.size x - 1 + 1 by omega]
        exact P.shift_succ x _
      rw [e]; rfl
    rw [this, b]
  change P.w (x.1.1 - 1) :: P.w x.1.1 :: (((List.range (P.size x)).map fun k => P.mcell (P.st x k)).flatMap Cell.sw
    ++ [P.w ((P.next (P.st x (P.size x - 1)).1).1 + 1)]) = _
  rw [a, last, seg_around, ← List.cons_append, cons_seg, List.append_assoc]
  rfl

theorem eps_st (x : P.State) (k : ℕ) : (P.st x k).2.2 = x.2.2 := by
  unfold st; rw [shift_pow]

theorem wordT_good (x : P.State) : GoodWord (P.toChain x).wordT := by
  have s := P.size_pos x
  have good : ∀ i L, GoodWord (P.seg i L) := fun i L => ⟨P.noBacktrack_seg i L, P.noUTurn_seg i L⟩
  change GoodWord (P.ut x.2.2 x.2.1 :: P.pt x.2.2 x.2.1 ::
    (((List.range (P.size x)).map fun k => P.mcell (P.st x k)).flatMap Cell.tw
      ++ [P.yt x.2.2 (P.st x (P.size x - 1)).2.1]))
  cases h : x.2.2
  · obtain ⟨e, L, a, b, c, -⟩ := P.bodyT_false (P.size x) x h
    have key : P.ut false x.2.1 :: P.pt false x.2.1 ::
        (((List.range (P.size x)).map fun k => P.mcell (P.st x k)).flatMap Cell.tw
          ++ [P.yt false (P.st x (P.size x - 1)).2.1]) = back' (P.seg (e - 1) (L + 3)) := by
      have u : P.ut false x.2.1 = (P.w (e+L+1)).opp := by
        rw [b]; rfl
      have p : P.pt false x.2.1 = (P.w (e+L)).opp := by
        rw [b]; rfl
      have y : P.yt false (P.st x (P.size x - 1)).2.1 = (P.w (e-1)).opp := by
        change (P.w ((P.st x (P.size x - 1)).2.1.1 - 1)).opp = _
        rw [← c s]
      rw [a, u, p, y, seg_around]
      simp [back', Cells.reverseWord]
    rw [key]
    exact ⟨noBacktrack_back (good _ _).1, noUTurn_back (good _ _).2⟩
  · obtain ⟨L, a, b⟩ := P.bodyT_true (P.size x) x h
    have key : P.ut true x.2.1 :: P.pt true x.2.1 ::
        (((List.range (P.size x)).map fun k => P.mcell (P.st x k)).flatMap Cell.tw
          ++ [P.yt true (P.st x (P.size x - 1)).2.1]) = P.seg (x.2.1.1 - 1) (L + 3) := by
      have last : (P.next (P.st x (P.size x - 1)).2.1).1 = x.2.1.1 + L := by
        have : P.next (P.st x (P.size x - 1)).2.1 = (P.st x (P.size x)).2.1 := by
          have e : P.st x (P.size x) = P.shift (P.st x (P.size x - 1)) := by
            conv_lhs => rw [show P.size x = P.size x - 1 + 1 by omega]
            exact P.shift_succ x _
          have eps := P.eps_st x (P.size x - 1)
          rw [e]
          change _ = P.tstep (P.st x (P.size x - 1)).2.2 _
          rw [eps, h]; rfl
        rw [this, b]
      have p : P.pt true x.2.1 = P.w x.2.1.1 := by
        change ((P.w x.2.1.1).opp).opp = _; rw [Step.opp_opp]
      have u : P.ut true x.2.1 = P.w (x.2.1.1 - 1) := rfl
      have y : P.yt true (P.st x (P.size x - 1)).2.1 = P.w ((P.next (P.st x (P.size x - 1)).2.1).1 + 1) := rfl
      rw [a, p, u, y, last, seg_around, ← List.cons_append, cons_seg, List.append_assoc]
      rfl
    rw [key]
    exact good _ _

/-! ### The chain is valid -/

/-- a chain of the polygon whose strands separate at both ends -/
def Full (x : P.State) : Prop := P.Start x ∧ ¬P.Behind x ∧ ¬P.Ahead (P.st x (P.size x - 1))

instance : DecidablePred P.Full := fun x => by unfold Full; infer_instance

theorem full_two {x : P.State} (f : P.Full x) : 2 ≤ P.size x := by
  have a : P.Ahead x := f.1.1.2.resolve_right f.2.1
  have s := P.size_pos x
  by_contra h
  have : P.size x - 1 = 0 := by omega
  have l := f.2.2
  rw [this] at l
  exact l a

theorem shape_of (m : ℕ) : ∀ x : P.State, (∀ k, k < m → P.Ahead (P.st x k)) → ¬P.Ahead (P.st x m) →
    Shape ((List.range (m+1)).map fun k => P.mcell (P.st x k)) := by
  induction m with
  | zero => intro x _ h; exact h
  | succ m ih =>
    intro x h e
    rw [range_map_st]
    have rc := ih (P.shift x) (fun k hk => by rw [← st_succ]; exact h _ (by omega)) (by rwa [← st_succ])
    rw [range_map_st] at rc ⊢
    exact ⟨h 0 (by omega), rc⟩

theorem columns_of (m : ℕ) : ∀ x : P.State, (∀ k, k < m → P.IsAbove (P.st x k)) →
    Columns (P.zin x.1) (P.tin x.2.2 x.2.1) ((List.range m).map fun k => P.mcell (P.st x k)) := by
  induction m with
  | zero => intros; trivial
  | succ m ih =>
    intro x h
    have a := h 0 (by omega)
    rw [range_map_st]
    have o := (P.above_order a).1
    have s1 : P.zin x.1 + P.del x.1 = P.zin (P.shift x).1 := by
      change _ = P.zin (P.next x.1)
      rw [zin_next]; unfold del; ring
    have t1 : P.tin x.2.2 x.2.1 + P.tdel x.2.2 x.2.1 = P.tin (P.shift x).2.2 (P.shift x).2.1 := by
      change _ = P.tin x.2.2 (P.tstep x.2.2 x.2.1)
      cases x.2.2
      · simp only [tin, tdel, Bool.false_eq_true, if_false, tstep_false, zout_prev]; unfold del; ring
      · simp only [tin, tdel, if_true, tstep_true, zin_next]; unfold del; ring
    refine ⟨?_, ?_⟩
    · change max (P.zin x.1) (P.zin x.1 + P.del x.1) <
        min (P.tin x.2.2 x.2.1) (P.tin x.2.2 x.2.1 + P.tdel x.2.2 x.2.1)
      change P.hi x.1 < P.lo x.2.1 at o
      unfold hi lo at o
      have e1 : P.zin x.1 + P.del x.1 = P.zout x.1 := by unfold del; ring
      rcases hε : x.2.2
      · have e2 : P.zout x.2.1 + -P.del x.2.1 = P.zin x.2.1 := by unfold del; ring
        simp only [tin, tdel, Bool.false_eq_true, if_false, e1, e2]
        rw [min_comm]; exact o
      · have e2 : P.zin x.2.1 + P.del x.2.1 = P.zout x.2.1 := by unfold del; ring
        simp only [tin, tdel, if_true, e1, e2]; exact o
    · change Columns (P.zin x.1 + P.del x.1) (P.tin x.2.2 x.2.1 + P.tdel x.2.2 x.2.1) _
      rw [s1, t1]
      exact ih (P.shift x) fun k hk => by rw [← st_succ]; exact h _ (by omega)

theorem opp_hor : ∀ a : Step, a.val < 4 → a.opp.val < 4 := by decide

theorem hor_fout (c : P.Cell') : (P.fout c).val < 4 := (P.next c).2
theorem hor_fin (c : P.Cell') : (P.fin c).val < 4 := opp_hor _ c.2

theorem toChain_valid {x : P.State} (f : P.Full x) : (P.toChain x).Valid := by
  have two := P.full_two f
  obtain ⟨L, e⟩ := P.wordS_eq x
  have T := P.wordT_good x
  have hfo : ∀ ε d, (P.fo ε d).val < 4 := fun ε d => by
    cases ε
    · exact P.hor_fin d
    · exact P.hor_fout d
  have hfi : ∀ ε d, (P.fi ε d).val < 4 := fun ε d => by
    cases ε
    · exact P.hor_fout d
    · exact P.hor_fin d
  have links : ∀ k, k + 1 < P.size x → P.Link (P.st x k) := fun k h => P.link_of_lt h
  have above : ∀ k, k < P.size x → P.IsAbove (P.st x k) := fun k h => (P.good_of_lt f.1 h).1
  refine
    { long := by simpa [toChain] using two
      diverge := ?_
      horS := ⟨x.1.2, fun c hc => ?_⟩
      horT := ⟨opp_hor _ (hfi _ _), fun c hc => ?_⟩
      shape := ?_
      columns := P.columns_of _ x above
      backS := by rw [e]; exact P.noBacktrack_seg _ _
      backT := T.1
      uturnS := by rw [e]; exact P.noUTurn_seg _ _
      uturnT := T.2 }
  · intro h
    apply f.2.1
    change P.w x.1.1 = (P.fi x.2.2 x.2.1).opp at h
    change (P.w x.1.1).opp = P.fi x.2.2 x.2.1
    rw [h, Step.opp_opp]
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
    exact P.hor_fout _
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
    exact hfo _ _
  · change Shape ((List.range (P.size x)).map fun k => P.mcell (P.st x k))
    have := P.shape_of (P.size x - 1) x (fun k hk => (links k (by omega)).2.1) f.2.2
    rwa [show P.size x - 1 + 1 = P.size x by omega] at this

/-! ### The payments of the model are the payments of the cells -/

/-- what is known about the letters of the upper strand at a state -/
theorem lastV_t (ε : Bool) (d : P.Cell') : lastV (P.pt ε d) (P.tdel ε d) = P.ut ε (P.tstep ε d) := by
  cases ε
  · have p : P.pt false d = (P.w (P.next d).1).opp := rfl
    have u : P.ut false (P.tstep false d) = (P.w (d.1 + 1)).opp := by
      simp only [ut, Bool.false_eq_true, if_false, tstep_false, Equiv.apply_symm_apply]
    rw [p, u]
    change lastV (P.w (P.next d).1).opp (-P.del d) = _
    have dl : P.del d = P.len d.1 * P.sg d.1 := by unfold del; rw [zout_eq]; ring
    unfold lastV
    rcases Nat.eq_zero_or_pos (P.len d.1) with h | h
    · rw [if_pos (by rw [dl, h]; simp), next_val, h, Nat.cast_zero, add_zero]
    · have v1 : ¬P.hor (d.1+1) := by
        have := P.not_hor_run d.1 0 h; simpa using this
      have nz : -P.del d ≠ 0 := by
        rw [dl]; rcases P.sg_cases d.1 with s | s <;> rw [s] <;> omega
      rw [if_neg nz]
      unfold vstep
      rcases vert_letter _ v1 with e | e
      · have s : P.sg d.1 = 1 := by unfold sg; rw [if_pos e]
        rw [if_neg (by rw [dl, s]; omega), e]; rfl
      · have s : P.sg d.1 = -1 := by unfold sg; rw [if_neg (by rw [e]; decide)]
        rw [if_pos (by rw [dl, s]; omega), e]; rfl
  · have p : P.pt true d = P.w d.1 := by
      change ((P.w d.1).opp).opp = _; rw [Step.opp_opp]
    rw [p]
    exact P.lastV_eq d

theorem pt_next (ε : Bool) (d : P.Cell') : P.pt ε (P.tstep ε d) = P.fo ε d := by
  unfold pt; rw [fi_tstep, Step.opp_opp]

/-- the letter of the upper strand after its leaving side is the first letter of the next cell, or the
last letter of the word -/
theorem head_t (y : P.State) (m : ℕ) (h : m = 0 ∨ P.len (P.tstep y.2.2 y.2.1).1 ≤ n) :
    (((List.range m).map fun k => P.mcell (P.st (P.shift y) k)).flatMap Cell.tw).headD
      (P.yt y.2.2 (P.st y m).2.1) = P.yt y.2.2 y.2.1 := by
  cases m with
  | zero => simp [st_zero]
  | succ m =>
    rw [range_map_st, List.flatMap_cons]
    have eps : (P.shift y).2.2 = y.2.2 := rfl
    have d : (P.shift y).2.1 = P.tstep y.2.2 y.2.1 := rfl
    rcases hε : y.2.2
    · rw [tw_false P _ (eps.trans hε), d, hε]
      have nx : (P.next (P.tstep false y.2.1)).1 = y.2.1.1 := by
        change (P.next (P.next.symm y.2.1)).1 = _
        rw [Equiv.apply_symm_apply]
      set d' := P.tstep false y.2.1
      have v : y.2.1.1 = d'.1 + ((P.len d'.1 + 1 : ℕ) : ZMod n) := by
        rw [← nx, next_val]; push_cast; ring
      have last : P.seg d'.1 (P.len d'.1 + 1) = P.seg d'.1 (P.len d'.1) ++ [P.w (y.2.1.1 - 1)] := by
        rw [seg_add, seg_one]
        congr 3
        rw [v]; push_cast; ring
      rw [last, back'_append]
      simp [back', Cells.reverseWord, yt]
    · rw [tw_true P _ (eps.trans hε), d, hε, seg_succ]
      simp [yt, tstep_true]

theorem len_le (c : P.Cell') : P.len c.1 ≤ n := (P.len_lt c).le

/-- the payments of the model along the chain are the payments of the cells of the polygon -/
theorem payments_eq (m : ℕ) : ∀ x : P.State, (∀ k, k < m → P.IsAbove (P.st x k)) →
    payments (P.before (P.next.symm x.1)) (P.w x.1.1) (P.ut x.2.2 x.2.1) (P.pt x.2.2 x.2.1)
      ((List.range m).map fun k => P.mcell (P.st x k))
      (P.w ((P.st x m).1.1 + 1)) (P.yt x.2.2 (P.st x (m-1)).2.1)
    = ∑ k ∈ Finset.range m, (P.payA (P.st x k).1 + P.payB (P.st x k).2.1) := by
  induction m with
  | zero => intros; simp [payments]
  | succ m ih =>
    intro x h
    have a := h 0 (by omega)
    have l := (P.above_order a).2
    change P.len x.1.1 + P.len x.2.1.1 ≤ 1 at l
    have before_x : P.before (P.next.symm x.1) = P.w (x.1.1 - 1) := by
      unfold before; rw [Equiv.apply_symm_apply]
    -- the two windows
    have ws : P.before (P.next.symm x.1) :: P.w x.1.1 :: (vert (P.del x.1) ++ [P.fout x.1,
        (((List.range m).map fun k => P.mcell (P.st (P.shift x) k)).flatMap Cell.sw).headD (P.w ((P.st x (m+1)).1.1 + 1))])
        = P.win x.1 := by
      have hd : (((List.range m).map fun k => P.mcell (P.st (P.shift x) k)).flatMap Cell.sw).headD
          (P.w ((P.st x (m+1)).1.1 + 1)) = P.w ((P.next x.1).1 + 1) := by
        cases m with
        | zero =>
          have : (P.st x 1).1 = P.next x.1 := rfl
          simp [this]
        | succ m =>
          rw [range_map_st, List.flatMap_cons, sw_eq, seg_succ]
          rfl
      rw [hd, before_x, win_eq]; rfl
    have wt : P.ut x.2.2 x.2.1 :: P.pt x.2.2 x.2.1 :: (vert (P.tdel x.2.2 x.2.1) ++ [P.fo x.2.2 x.2.1,
        (((List.range m).map fun k => P.mcell (P.st (P.shift x) k)).flatMap Cell.tw).headD
          (P.yt x.2.2 (P.st x m).2.1)])
        = if x.2.2 then P.win x.2.1 else Cells.reverseWord (P.win x.2.1) := by
      rw [head_t P x m (Or.inr (P.len_le _))]
      rcases hε : x.2.2
      · simp only [Bool.false_eq_true, if_false]
        rw [win_eq]
        have p : P.pt false x.2.1 = (P.w (P.next x.2.1).1).opp := rfl
        have q : P.tdel false x.2.1 = -P.del x.2.1 := rfl
        have r : P.fo false x.2.1 = (P.w x.2.1.1).opp := rfl
        rw [p, q, r, vert_neg]
        simp [ut, yt, back', Cells.reverseWord]
      · simp only [if_true]
        rw [win_eq]
        have p : P.pt true x.2.1 = P.w x.2.1.1 := by
          change ((P.w x.2.1.1).opp).opp = _; rw [Step.opp_opp]
        have q : P.tdel true x.2.1 = P.del x.2.1 := rfl
        have r : P.fo true x.2.1 = P.w (P.next x.2.1).1 := rfl
        rw [p, q, r]
        simp [ut, yt]
    have pb : Cells.payBelow (if x.2.2 then P.win x.2.1 else Cells.reverseWord (P.win x.2.1)) = P.payB x.2.1 := by
      unfold payB
      split
      · rfl
      · exact Cells.payBelow_reverse _ (P.win_length _ (by omega))
    -- the rest of the chain
    have rc := ih (P.shift x) fun k hk => by rw [← st_succ]; exact h _ (by omega)
    have e1 : P.before (P.next.symm (P.shift x).1) = lastV (P.w x.1.1) (P.del x.1) := by
      change P.before (P.next.symm (P.next x.1)) = _
      rw [Equiv.symm_apply_apply, lastV_eq]
    have e3 : P.ut (P.shift x).2.2 (P.shift x).2.1 = lastV (P.pt x.2.2 x.2.1) (P.tdel x.2.2 x.2.1) :=
      (P.lastV_t _ _).symm
    have e4 : P.pt (P.shift x).2.2 (P.shift x).2.1 = P.fo x.2.2 x.2.1 := P.pt_next _ _
    have e5 : P.w (P.shift x).1.1 = P.fout x.1 := rfl
    have e6 : P.w ((P.st (P.shift x) m).1.1 + 1) = P.w ((P.st x (m+1)).1.1 + 1) := by rw [← st_succ]
    rw [e1, e3, e4, e5, e6] at rc
    have e7 : ∀ (l : List Cell), l = (List.range m).map (fun k => P.mcell (P.st (P.shift x) k)) →
        payments (lastV (P.w x.1.1) (P.del x.1)) (P.fout x.1) (lastV (P.pt x.2.2 x.2.1) (P.tdel x.2.2 x.2.1))
          (P.fo x.2.2 x.2.1) l (P.w ((P.st x (m+1)).1.1 + 1)) (P.yt x.2.2 (P.st x m).2.1)
        = ∑ k ∈ Finset.range m, (P.payA (P.st x (k+1)).1 + P.payB (P.st x (k+1)).2.1) := by
      intro l el
      subst el
      cases m with
      | zero => simp [payments]
      | succ m =>
        have : P.yt (P.shift x).2.2 (P.st (P.shift x) (m+1-1)).2.1 = P.yt x.2.2 (P.st x (m+1)).2.1 := by
          rw [Nat.add_sub_cancel, ← st_succ]; rfl
        rw [this] at rc
        rw [rc]
        exact Finset.sum_congr rfl fun k _ => by rw [st_succ]
    rw [range_map_st, Nat.add_sub_cancel]
    change Cells.payAbove (P.before (P.next.symm x.1) :: P.w x.1.1 :: (vert (P.del x.1) ++ [P.fout x.1, _]))
      + Cells.payBelow (P.ut x.2.2 x.2.1 :: P.pt x.2.2 x.2.1 :: (vert (P.tdel x.2.2 x.2.1) ++ [P.fo x.2.2 x.2.1, _]))
      + payments (lastV (P.w x.1.1) (P.del x.1)) (P.fout x.1) (lastV (P.pt x.2.2 x.2.1) (P.tdel x.2.2 x.2.1))
          (P.fo x.2.2 x.2.1) _ _ _ = _
    rw [ws, wt, pb, e7 _ rfl, Finset.sum_range_succ']
    unfold payA
    simp only [st_zero]
    ring

theorem toChain_payments {x : P.State} (f : P.Full x) : (P.toChain x).payments
    = ∑ k ∈ Finset.range (P.size x), (P.payA (P.st x k).1 + P.payB (P.st x k).2.1) := by
  have s := P.size_pos x
  have h := P.payments_eq (P.size x) x fun k hk => (P.good_of_lt f.1 hk).1
  have e1 : P.before (P.next.symm x.1) = P.w (x.1.1 - 1) := by
    unfold before; rw [Equiv.apply_symm_apply]
  have e2 : (P.st x (P.size x)).1 = P.next (P.st x (P.size x - 1)).1 := by
    have e : P.st x (P.size x) = P.shift (P.st x (P.size x - 1)) := by
      conv_lhs => rw [show P.size x = P.size x - 1 + 1 by omega]
      exact P.shift_succ x _
    rw [e]; rfl
  rw [e1, e2] at h
  exact h

/-! ### No payment is counted twice -/

def fulls : Finset P.State := Finset.univ.filter P.Full

theorem mem_fulls {x : P.State} : x ∈ P.fulls ↔ P.Full x := by simp [fulls]

/-- all pairs (chain, position) -/
def places : Finset (Σ _ : P.State, ℕ) := P.fulls.sigma fun x => Finset.range (P.size x)

theorem mem_places {p : Σ _ : P.State, ℕ} : p ∈ P.places ↔ P.Full p.1 ∧ p.2 < P.size p.1 := by
  simp [places, mem_fulls]

theorem places_inj_of {p q : Σ _ : P.State, ℕ} (hp : p ∈ P.places) (hq : q ∈ P.places)
    (e1 : (P.st p.1 p.2).1 = (P.st q.1 q.2).1) (e2 : (P.st p.1 p.2).2.1 = (P.st q.1 q.2).2.1) : p = q := by
  rw [mem_places] at hp hq
  have g := P.good_of_lt hp.1.1 hp.2
  have g' := P.good_of_lt hq.1.1 hq.2
  have e : P.st p.1 p.2 = P.st q.1 q.2 := by
    have t : P.st p.1 p.2 = ((P.st q.1 q.2).1, (P.st q.1 q.2).2.1, (P.st p.1 p.2).2.2) :=
      Prod.ext e1 (Prod.ext e2 rfl)
    have eps := P.orient_unique (c := (P.st q.1 q.2).1) (d := (P.st q.1 q.2).2.1) (ε := (P.st p.1 p.2).2.2)
      (ε' := (P.st q.1 q.2).2.2) (t ▸ g) g'
    rw [t, eps]
  obtain ⟨a, b⟩ := P.chain_unique hp.1.1 hq.1.1 hp.2 hq.2 e
  obtain ⟨x, k⟩ := p
  obtain ⟨y, m⟩ := q
  simp only at a b
  rw [a, b]

/-- the cells that can be a neighbour: `H` and `T` pieces -/
def low : Finset P.Cell' := Finset.univ.filter fun c => P.len c.1 ≤ 1

theorem sum_places_le : ∑ p ∈ P.places, (P.payA (P.st p.1 p.2).1 + P.payB (P.st p.1 p.2).2.1)
    ≤ ∑ c ∈ P.low, (P.payA c + P.payB c) := by
  have above : ∀ p ∈ P.places, P.IsAbove (P.st p.1 p.2) := fun p hp => by
    rw [mem_places] at hp; exact (P.good_of_lt hp.1.1 hp.2).1
  have one : ∀ (g : (Σ _ : P.State, ℕ) → P.Cell') (f : P.Cell' → ℕ), Set.InjOn g P.places →
      (∀ p ∈ P.places, g p ∈ P.low) → ∑ p ∈ P.places, f (g p) ≤ ∑ c ∈ P.low, f c := by
    intro g f inj mem
    rw [← Finset.sum_image (f := f) inj]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 mem)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine Nat.add_le_add (one (fun p => (P.st p.1 p.2).1) P.payA ?_ ?_) (one (fun p => (P.st p.1 p.2).2.1) P.payB ?_ ?_)
  · intro p hp q hq e
    have a := above p hp
    have b := above q hq
    unfold IsAbove at a b
    change (P.st p.1 p.2).1 = (P.st q.1 q.2).1 at e
    rw [e] at a
    exact P.places_inj_of hp hq e (P.above_unique a b)
  · intro p hp
    have := (P.above_order (above p hp)).2
    simp only [low, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro p hp q hq e
    have a := above p hp
    have b := above q hq
    unfold IsAbove at a b
    change (P.st p.1 p.2).2.1 = (P.st q.1 q.2).2.1 at e
    rw [e] at a
    exact P.places_inj_of hp hq (P.below_unique a b) e
  · intro p hp
    have := (P.above_order (above p hp)).2
    simp only [low, Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- the term of `pay120` (for the vertical axis) that pays for a cell -/
def term (c : P.Cell') : ZMod n := if P.len c.1 = 0 then c.1 - 3 else c.1 - 2

/-- the payments of the cell seen from the term of `F120` -/
def viewPay (i : ZMod n) : ℕ := Cells.cellPayView (P.w (i+1)) (P.w (i+2)) (P.w (i+3)) (P.w (i+4)) (P.w (i+5))

theorem viewPay_term (c : P.Cell') (h : P.len c.1 ≤ 1) : P.viewPay (P.term c) = P.payA c + P.payB c := by
  have hc : (P.w c.1).val < 4 := c.2
  have nx : (P.w (P.next c).1).val < 4 := (P.next c).2
  unfold payA payB Cells.payBelow
  rcases Nat.eq_zero_or_pos (P.len c.1) with z | z
  · have t : P.term c = c.1 - 3 := if_pos z
    rw [t]; unfold viewPay Cells.cellPayView
    have e : (P.next c).1 = c.1 + 1 := by rw [next_val, z, Nat.cast_zero, add_zero]
    have w : P.win c = [P.w (c.1-1), P.w c.1, P.w (c.1+1), P.w (c.1+1+1)] := by
      rw [win_eq, e]
      have : P.del c = 0 := by
        unfold del; rw [zout_eq, z]; simp
      simp [this, vert]
    rw [show c.1 - 3 + 1 = c.1 - 2 by ring, show c.1 - 3 + 2 = c.1 - 1 by ring,
      show c.1 - 3 + 3 = c.1 by ring, show c.1 - 3 + 4 = c.1 + 1 by ring,
      show c.1 - 3 + 5 = c.1 + 1 + 1 by ring]
    rw [if_pos ⟨hc, e ▸ nx⟩, w]
    simp only [List.map_cons, List.map_nil, Cells.fast4_eq]
  · have one : P.len c.1 = 1 := by omega
    have t : P.term c = c.1 - 2 := if_neg (by omega)
    rw [t]; unfold viewPay Cells.cellPayView
    have e : (P.next c).1 = c.1 + 1 + 1 := by rw [next_val, one, Nat.cast_one]
    have v1 : ¬(P.w (c.1+1)).val < 4 := by
      have := P.not_hor_run c.1 0 z; simpa [hor] using this
    have w : P.win c = [P.w (c.1-1), P.w c.1, P.w (c.1+1), P.w (c.1+1+1), P.w (c.1+1+1+1)] := by
      rw [win_eq, vert_del, one, seg_one, e]; rfl
    rw [show c.1 - 2 + 1 = c.1 - 1 by ring, show c.1 - 2 + 2 = c.1 by ring,
      show c.1 - 2 + 3 = c.1 + 1 by ring, show c.1 - 2 + 4 = c.1 + 1 + 1 by ring,
      show c.1 - 2 + 5 = c.1 + 1 + 1 + 1 by ring]
    rw [if_neg (fun h => v1 h.1), if_pos ⟨by omega, hc, e ▸ nx⟩, w]
    simp only [List.map_cons, List.map_nil, Cells.fast5_eq]

theorem sum_low_le : ∑ c ∈ P.low, (P.payA c + P.payB c) ≤ ∑ i, P.viewPay i := by
  have len : ∀ c ∈ P.low, P.len c.1 ≤ 1 := fun c hc => by simpa [low] using hc
  have inj : Set.InjOn P.term P.low := by
    intro c hc d hd e
    have lc := len c hc
    have ld := len d hd
    have mixed : ∀ c d : P.Cell', P.len c.1 = 0 → P.len d.1 ≠ 0 → c.1 - 3 = d.1 - 2 → False := by
      intro c d _ h e
      have : c.1 = d.1 + 1 := by linear_combination e
      have v := P.not_hor_run d.1 0 (by omega)
      rw [Nat.cast_zero, add_zero, ← this] at v
      exact v c.2
    unfold term at e
    split_ifs at e with a b b
    · exact Subtype.ext (sub_left_injective e)
    · exact (mixed c d a b e).elim
    · exact (mixed d c b a e.symm).elim
    · exact Subtype.ext (sub_left_injective e)
  rw [Finset.sum_congr rfl fun c hc => (P.viewPay_term c (len c hc)).symm, ← Finset.sum_image inj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **For one view:** the payments of the chains are at most the sum of the terms of `F120`. -/
theorem sum_payments_le : ∑ x ∈ P.fulls, (P.toChain x).payments ≤ ∑ i, P.viewPay i := by
  have : ∑ x ∈ P.fulls, (P.toChain x).payments
      = ∑ p ∈ P.places, (P.payA (P.st p.1 p.2).1 + P.payB (P.st p.1 p.2).2.1) := by
    rw [places, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun x hx => P.toChain_payments (P.mem_fulls.1 hx)
  rw [this]
  exact P.sum_places_le.trans P.sum_low_le

theorem sum_views : ∑ A : Fin 3, ∑ i, (P.rot A).viewPay i = pay120 P.w := by
  rw [Finset.sum_comm, pay120]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  rfl

/-- **The chains of a polygon.** For each of the three axes, every maximal chain whose strands separate at both
ends is a chain of the model, and the sum of the mean costs of all these chains over the three axes is at most
`pay120 / 120`: no payment is counted twice. -/
theorem polygon_chains (P : Polygon n) :
    (∀ A : Fin 3, ∀ x ∈ (P.rot A).fulls, ((P.rot A).toChain x).Valid) ∧
    ∑ A : Fin 3, ∑ x ∈ (P.rot A).fulls, ((P.rot A).toChain x).cost ≤ (pay120 P.w : ℝ) / 120 := by
  have valid : ∀ A : Fin 3, ∀ x ∈ (P.rot A).fulls, ((P.rot A).toChain x).Valid :=
    fun A x hx => (P.rot A).toChain_valid ((P.rot A).mem_fulls.1 hx)
  refine ⟨valid, ?_⟩
  rw [← sum_views, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun A _ => ?_
  refine (Finset.sum_le_sum fun x hx => cost_le_payments _ (valid A x hx)).trans ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have := (P.rot A).sum_payments_le
  have : ((∑ x ∈ (P.rot A).fulls, ((P.rot A).toChain x).payments : ℕ) : ℝ)
      ≤ ((∑ i, (P.rot A).viewPay i : ℕ) : ℝ) := by exact_mod_cast this
  linarith

/-! ### The other crossings cost nothing -/

/-- two neighbours without a common side that are both straight and perpendicular are never in the wrong order
(the only way in which their projections cross) -/
theorem straight_crossing {c d : P.Cell'} (h : P.Above c d) (sc : P.fout c = (P.fin c).opp)
    (sd : P.fout d = (P.fin d).opp) (ne : P.fin c ≠ P.fin d) (ne' : P.fin c ≠ P.fout d) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (x : ℝ) (ε : Bool) :
    ¬Wrong σ x (P.zin c) (P.tin ε d) (P.w c.1) (P.pt ε d) (P.mcell (c, d, ε)) := by
  intro w
  have s4 := Int.le_ceil (4 * x)
  have s5 := Int.ceil_lt_add_one (4 * x)
  rw [wrong_iff σ x ⌈4 * x⌉ (by linarith) s4] at w
  have M1 : 2 * P.zin c + (P.mcell (c, d, ε)).ds = P.M c := by
    change 2 * P.zin c + P.del c = _; unfold del M; ring
  have M2 : 2 * P.tin ε d + (P.mcell (c, d, ε)).dt = P.M d := by
    change 2 * P.tin ε d + P.tdel ε d = _
    cases ε
    · simp only [tin, tdel, Bool.false_eq_true, if_false]; unfold del M; ring
    · simp only [tin, tdel, if_true]; unfold del M; ring
  have key : ∀ a b : Step, a.val < 4 → b.val < 4 → a ≠ b → a ≠ b.opp →
      ((qdir a.opp a : ℤ) - (qdir b.opp b : ℤ)) % 4 = 2 := by decide
  have ks : qdir (P.w c.1) (P.mcell (c, d, ε)).hs = qdir (P.fin c).opp (P.fin c).opp := by
    change qdir (P.w c.1) (P.fout c) = _
    rw [sc, show P.w c.1 = (P.fin c).opp from (Step.opp_opp _).symm]
  have qs : ∀ a b : Step, a.val < 4 → b.val < 4 → a ≠ b → a ≠ b.opp → ((qdir a a : ℤ) - (qdir b b : ℤ)) % 4 = 2 := by
    decide
  have kt : qdir (P.pt ε d) (P.mcell (c, d, ε)).ht = qdir (P.fo ε d) (P.fo ε d) := by
    change qdir (P.fi ε d).opp (P.fo ε d) = _
    have : (P.fi ε d).opp = P.fo ε d := by
      cases ε
      · change (P.fout d).opp = P.fin d
        rw [sd, Step.opp_opp]
      · exact sd.symm
    rw [this]
  have hfo : (P.fo ε d).val < 4 := by
    cases ε
    · exact P.hor_fin d
    · exact P.hor_fout d
  have diff : (P.fin c).opp ≠ P.fo ε d ∧ (P.fin c).opp ≠ (P.fo ε d).opp := by
    have o : ∀ a b : Step, a ≠ b → a ≠ b.opp → a.opp ≠ b ∧ a.opp ≠ b.opp := by decide
    cases ε
    · refine o _ _ ne ?_
      change P.fin c ≠ (P.fin d).opp
      rw [← sd]; exact ne'
    · refine o _ _ ?_ ?_
      · exact ne'
      · change P.fin c ≠ (P.fout d).opp
        rw [sd, Step.opp_opp]; exact ne
  have two := qs _ _ (opp_hor _ (P.hor_fin c)) hfo diff.1 diff.2
  unfold WrongInt at w
  rw [M1, M2, ks, kt] at w
  have g := h.2
  rcases hσ with rfl | rfl <;> omega

end Lattice.Polygon

namespace Lattice

/-- **Stage 3, the discrete part.** Let `w` be the word of a closed self-avoiding polygon in `Z^3` with no
`a,b,-a` and no `a,b,c,-a,-b` along three axes (these are the fields of `Polygon`). Seen along each of the three
axes (`P.rot A`):
* every pair of neighbouring cells (`g < 2`) with a common side lies in exactly one maximal chain;
* at the two ends of a chain the strands separate (`Full`), or one end is free: the next pair has the same order
  and `g >= 2`;
* every `Full` chain is a valid `Chain` of the two-strand model;
and the sum of the mean costs of all `Full` chains over the three axes is at most `pay120 w / 120`. -/
theorem word_chains {n : ℕ} [NeZero n] (w : ZMod n → Step) (two_lt : 2 < n) (closes : ∑ i, (w i).vec = 0)
    (simple : Function.Injective (vertex w)) (uturn : ∀ i, w (i+2) ≠ (w i).opp)
    (box : ∀ i, (w i).axis ≠ (w (i+1)).axis → (w (i+2)).axis ≠ (w i).axis → (w (i+2)).axis ≠ (w (i+1)).axis →
      ¬(w (i+3) = (w i).opp ∧ w (i+4) = (w (i+1)).opp)) :
    let P : Polygon n := ⟨w, two_lt, closes, simple, uturn, box⟩
    (∀ A : Fin 3, ∀ x : (P.rot A).State, (P.rot A).Good x →
      ∃! q : (P.rot A).State × ℕ, (P.rot A).Start q.1 ∧ q.2 < (P.rot A).size q.1 ∧
        ((P.rot A).shift ^ q.2) q.1 = x) ∧
    (∀ A : Fin 3, ∀ x : (P.rot A).State, (P.rot A).Start x → ¬(P.rot A).Full x →
      let y := (P.rot A).st x ((P.rot A).size x - 1)
      ((P.rot A).Ordered ((P.rot A).shift.symm x) ∧
          4 ≤ (P.rot A).M ((P.rot A).shift.symm x).2.1 - (P.rot A).M ((P.rot A).shift.symm x).1) ∨
        ((P.rot A).Ordered ((P.rot A).shift y) ∧
          4 ≤ (P.rot A).M ((P.rot A).shift y).2.1 - (P.rot A).M ((P.rot A).shift y).1)) ∧
    (∀ A : Fin 3, ∀ x ∈ (P.rot A).fulls, ((P.rot A).toChain x).Valid) ∧
    ∑ A : Fin 3, ∑ x ∈ (P.rot A).fulls, ((P.rot A).toChain x).cost ≤ (pay120 w : ℝ) / 120 := by
  intro P
  refine ⟨fun A x g => (P.rot A).chain_cover x g, fun A x s nf => ?_, (Polygon.polygon_chains P).1,
    (Polygon.polygon_chains P).2⟩
  intro y
  obtain ⟨a, b⟩ := (P.rot A).chain_ends x s
  rcases a with a | ⟨-, o, m⟩
  · rcases b with b | ⟨-, o, m⟩
    · exact absurd ⟨s, a, b⟩ nf
    · exact Or.inr ⟨o, m⟩
  · exact Or.inl ⟨o, m⟩

end Lattice
