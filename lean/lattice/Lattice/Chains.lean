/- "Pieces with common sides" (`10_CORRIDORS_AND_117_32.md`, Section 4) for a polygon, seen along the `z`-axis.

A `State` is a pair of cells `(c, d)` with an orientation `ε`: the lower strand is at `c` and goes forward, the
upper one is at `d` and goes forward (`ε = true`) or backward (`ε = false`). `shift` moves both one cell on.
A chain is a maximal run of states that are linked: neighbours above (`g < 2`) with a common side ahead. -/
import Lattice.Columns

namespace Lattice.Polygon

variable {n : ℕ} [NeZero n] (P : Polygon n)

abbrev State := P.Cell' × P.Cell' × Bool

/-- one cell on, for the upper strand -/
def tstep (ε : Bool) : Equiv.Perm P.Cell' := if ε then P.next else P.next⁻¹

/-- one cell on, for both strands -/
def shift : Equiv.Perm P.State where
  toFun x := (P.next x.1, P.tstep x.2.2 x.2.1, x.2.2)
  invFun x := (P.next.symm x.1, (P.tstep x.2.2).symm x.2.1, x.2.2)
  left_inv x := by simp
  right_inv x := by simp

/-- the side ahead and the side behind of the upper strand, in its direction of travel `ε` -/
def fo (ε : Bool) (d : P.Cell') : Step := if ε then P.fout d else P.fin d
def fi (ε : Bool) (d : P.Cell') : Step := if ε then P.fin d else P.fout d

def IsAbove (x : P.State) : Prop := P.Above x.1 x.2.1
/-- the two strands have a common side ahead, behind -/
def Ahead (x : P.State) : Prop := P.fout x.1 = P.fo x.2.2 x.2.1
def Behind (x : P.State) : Prop := P.fin x.1 = P.fi x.2.2 x.2.1
/-- the chain goes on from `x` to `shift x` -/
def Link (x : P.State) : Prop := P.IsAbove x ∧ P.Ahead x ∧ P.IsAbove (P.shift x)
/-- neighbours with a common side -/
def Good (x : P.State) : Prop := P.IsAbove x ∧ (P.Ahead x ∨ P.Behind x)

instance : DecidablePred P.IsAbove := fun x => by unfold IsAbove; infer_instance
instance : DecidablePred P.Ahead := fun x => by unfold Ahead; infer_instance
instance : DecidablePred P.Behind := fun x => by unfold Behind; infer_instance
instance : DecidablePred P.Link := fun x => by unfold Link; infer_instance
instance : DecidablePred P.Good := fun x => by unfold Good; infer_instance

/-! ### Sides -/

theorem opp_inj : ∀ a b : Step, a.opp = b.opp ↔ a = b := by decide

theorem fin_next (c : P.Cell') : P.fin (P.next c) = (P.fout c).opp := rfl

theorem fout_prev (c : P.Cell') : P.fout (P.next.symm c) = (P.fin c).opp := by
  unfold fout fin
  rw [Equiv.apply_symm_apply, Step.opp_opp]

theorem tstep_true : P.tstep true = P.next := rfl
theorem tstep_false : P.tstep false = P.next.symm := rfl

theorem fi_tstep (ε : Bool) (d : P.Cell') : P.fi ε (P.tstep ε d) = (P.fo ε d).opp := by
  cases ε
  · simp only [fi, fo, Bool.false_eq_true, if_false, tstep_false, fout_prev]
  · simp only [fi, fo, if_true, tstep_true, fin_next]

theorem ahead_iff (x : P.State) : P.Ahead x ↔ P.Behind (P.shift x) := by
  show _ ↔ P.fin (P.next x.1) = P.fi x.2.2 (P.tstep x.2.2 x.2.1)
  rw [fin_next, fi_tstep, opp_inj]; rfl

theorem faces_ne {c d : P.Cell'} (h : P.Above c d) : P.fin d ≠ P.fout d ∧ P.fin c ≠ P.fout c := by
  have l := (P.above_order h).2
  constructor <;> intro e <;> have := P.reversal_len _ e <;> omega

/-! ### What is across a common side -/

/-- `a'` is the cell before or after `a`, and `p` is the height of the edge between them -/
def Adj (a a' : P.Cell') (p : ℤ) : Prop := (a' = P.next a ∧ p = P.zout a) ∨ (a' = P.next.symm a ∧ p = P.zin a)

theorem zin_next (c : P.Cell') : P.zin (P.next c) = P.zout c := by rw [zin_eq]; rfl
theorem zout_prev (c : P.Cell') : P.zout (P.next.symm c) = P.zin c := by
  rw [← zin_next, Equiv.apply_symm_apply]

theorem Adj.mem {a a' : P.Cell'} {p : ℤ} (h : P.Adj a a' p) :
    (P.lo a ≤ p ∧ p ≤ P.hi a) ∧ (P.lo a' ≤ p ∧ p ≤ P.hi a') := by
  unfold lo hi
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := P.zin_next a; omega
  · have := P.zout_prev a; omega

theorem hv_opp : ∀ a : Step, hv a.opp = -hv a := by decide

theorem site_next (c : P.Cell') : P.site (P.next c) = P.site c + hv (P.fout c) := by
  show P.xy ((P.next c).1 + 1) = _
  rw [xy_succ, site_next_in]; rfl

theorem site_prev (c : P.Cell') : P.site (P.next.symm c) = P.site c + hv (P.fin c) := by
  have := P.site_next (P.next.symm c)
  rw [Equiv.apply_symm_apply, fout_prev, hv_opp] at this
  rw [this]; abel

theorem site_tstep (ε : Bool) (d : P.Cell') : P.site (P.tstep ε d) = P.site d + hv (P.fo ε d) := by
  cases ε
  · exact P.site_prev d
  · exact P.site_next d

theorem site_tstep_symm (ε : Bool) (d : P.Cell') : P.site ((P.tstep ε).symm d) = P.site d + hv (P.fi ε d) := by
  cases ε
  · exact P.site_next d
  · exact P.site_prev d

/-- in a reversal the two arms leave the reversal at levels that differ by at least 2: the vertical run of an arm
next to the reversal cannot go against it (that would be `a,b,-a`) -/
theorem reversal_arms (c : P.Cell') (h : P.fin c = P.fout c) :
    4 ≤ |P.M (P.next c) - P.M (P.next.symm c)| := by
  set a := P.next.symm c with ha
  set b := P.next c with hb
  have l := P.reversal_len c h
  have ca : P.next a = c := Equiv.apply_symm_apply _ _
  have c1 : c.1 = a.1 + 1 + P.len a.1 := by rw [← ca]; rfl
  have b1 : b.1 = c.1 + 1 + P.len c.1 := rfl
  have vert_c : ¬P.hor (c.1+1) := by
    have := P.not_hor_run c.1 0 (by omega); simpa using this
  -- the run of the arm before goes the same way
  have A : 1 ≤ P.len a.1 → P.sg a.1 = P.sg c.1 := fun h1 => by
    have v1 := P.not_hor_run a.1 (P.len a.1 - 1) (by omega)
    have r1 := P.run_letter a.1 (P.len a.1 - 1) (by omega)
    have e : a.1 + 1 + ((P.len a.1 - 1 : ℕ) : ZMod n) = c.1 - 1 := by
      rw [c1, Nat.cast_sub h1, Nat.cast_one]; ring
    rw [e] at v1 r1
    have u := P.uturn (c.1-1)
    rw [show c.1 - 1 + 2 = c.1 + 1 by ring] at u
    have := vertical_eq _ _ v1 vert_c u
    unfold sg; rw [← r1, this]
  have B : 1 ≤ P.len b.1 → P.sg b.1 = P.sg c.1 := fun h1 => by
    have v1 : ¬P.hor (b.1+1) := by
      have := P.not_hor_run b.1 0 (by omega); simpa using this
    have r1 := P.run_letter c.1 (P.len c.1 - 1) (by omega)
    have v0 := P.not_hor_run c.1 (P.len c.1 - 1) (by omega)
    have e : c.1 + 1 + ((P.len c.1 - 1 : ℕ) : ZMod n) = b.1 - 1 := by
      rw [b1, Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [e] at v0 r1
    have u := P.uturn (b.1-1)
    rw [show b.1 - 1 + 2 = b.1 + 1 by ring] at u
    have := vertical_eq _ _ v0 v1 u
    unfold sg; rw [this, r1]
  have za : P.zout a = P.zin c := by rw [← zin_next, ca]
  have zb : P.zin b = P.zout c := P.zin_next c
  have oa := P.zout_eq a
  have ob := P.zout_eq b
  have oc := P.zout_eq c
  have Ma : P.M b - P.M a = P.sg c.1 * (2 * P.len c.1 + P.len a.1 + P.len b.1) := by
    have ea : (P.len a.1 : ℤ) * P.sg a.1 = P.len a.1 * P.sg c.1 := by
      rcases Nat.eq_zero_or_pos (P.len a.1) with h | h
      · rw [h]; simp
      · rw [A h]
    have eb : (P.len b.1 : ℤ) * P.sg b.1 = P.len b.1 * P.sg c.1 := by
      rcases Nat.eq_zero_or_pos (P.len b.1) with h | h
      · rw [h]; simp
      · rw [B h]
    unfold M
    linear_combination 2 * zb - 2 * za + ob + oa + 2 * oc + eb + ea
  rw [Ma]
  rcases P.sg_cases c.1 with s | s <;> rw [s, le_abs] <;> omega

/-- Across a common side: neighbours above stay over one site, stay different cells and keep their order. -/
theorem connect {a b a' b' : P.Cell'} {p q : ℤ} (h : P.Above a b) (A : P.Adj a a' p) (B : P.Adj b b' q)
    (s : P.site a' = P.site b') : a' ≠ b' ∧ P.hi a' < P.lo b' := by
  have ma := Adj.mem P A
  have mb := Adj.mem P B
  have o := (P.above_order h).1
  have pq : p < q := by omega
  have ne : a' ≠ b' := by
    intro e
    have ab : a ≠ b := fun x => by
      have := h.2.1; rw [x] at this; omega
    have m3 : |P.M b - P.M a| ≤ 3 := by
      have := h.2; rw [abs_le]; omega
    -- the cell `a'` is a reversal with the arms `a` and `b`
    have both : (a = P.next.symm a' ∧ b = P.next a') ∨ (a = P.next a' ∧ b = P.next.symm a') := by
      rcases A with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rcases B with ⟨eb, -⟩ | ⟨eb, -⟩
      · exact absurd (P.next.injective (ea.symm.trans (e.trans eb))) ab
      · refine Or.inl ⟨by rw [ea, Equiv.symm_apply_apply], ?_⟩
        rw [e, eb, Equiv.apply_symm_apply]
      · refine Or.inr ⟨by rw [ea, Equiv.apply_symm_apply], ?_⟩
        rw [e, eb, Equiv.symm_apply_apply]
      · exact absurd (P.next.symm.injective (ea.symm.trans (e.trans eb))) ab
    have rev : P.fin a' = P.fout a' := by
      have key : P.site (P.next.symm a') = P.site (P.next a') := by
        rcases both with ⟨x, y⟩ | ⟨x, y⟩
        · rw [← x, ← y]; exact h.1
        · rw [← x, ← y]; exact h.1.symm
      rw [site_prev, site_next] at key
      have k := add_left_cancel key
      have inj : ∀ x y : Step, x.val < 4 → y.val < 4 → hv x = hv y → x = y := by decide
      have opp4 : ∀ x : Step, x.val < 4 → x.opp.val < 4 := by decide
      exact inj _ _ (opp4 _ a'.2) (P.next a').2 k
    have far := P.reversal_arms a' rev
    rcases both with ⟨x, y⟩ | ⟨x, y⟩
    · rw [← x, ← y] at far; omega
    · rw [← x, ← y, abs_sub_comm] at far; omega
  refine ⟨ne, ?_⟩
  rcases P.disjoint_columns a' b' ne s with h | h
  · exact h
  · omega

/-- the state `y` consists of two different cells over one site, the first below the second -/
def Ordered (y : P.State) : Prop :=
  y.1 ≠ y.2.1 ∧ P.site y.1 = P.site y.2.1 ∧ P.hi y.1 < P.lo y.2.1

theorem ordered_next {x : P.State} (h : P.IsAbove x) (a : P.Ahead x) : P.Ordered (P.shift x) := by
  have s : P.site (P.next x.1) = P.site (P.tstep x.2.2 x.2.1) := by
    rw [site_next, site_tstep, h.1, a]
  have B : ∃ q, P.Adj x.2.1 (P.tstep x.2.2 x.2.1) q := by
    cases x.2.2
    · exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨q, B⟩ := B
  obtain ⟨ne, o⟩ := P.connect h (Or.inl ⟨rfl, rfl⟩) B s
  exact ⟨ne, s, o⟩

theorem ordered_prev {x : P.State} (h : P.IsAbove x) (a : P.Behind x) : P.Ordered (P.shift.symm x) := by
  have s : P.site (P.next.symm x.1) = P.site ((P.tstep x.2.2).symm x.2.1) := by
    rw [site_prev, site_tstep_symm, h.1, a]
  have B : ∃ q, P.Adj x.2.1 ((P.tstep x.2.2).symm x.2.1) q := by
    cases x.2.2
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨q, B⟩ := B
  obtain ⟨ne, o⟩ := P.connect h (Or.inr ⟨rfl, rfl⟩) B s
  exact ⟨ne, s, o⟩

/-- an ordered state that is not a pair of neighbours has `g ≥ 2` (`M` is twice the level) -/
theorem far_of_ordered {y : P.State} (o : P.Ordered y) (h : ¬P.IsAbove y) : 4 ≤ P.M y.2.1 - P.M y.1 := by
  have := P.lemma2 y.1 y.2.1 o.2.1 o.2.2
  have o2 := o.2.2
  by_contra c
  exact h ⟨o.2.1, by omega, by omega⟩

/-! ### No closed chains -/

theorem next_pow_eq_one {j : ℤ} {a : P.Cell'} (h : (P.next ^ j) a = a) : P.next ^ j = 1 := by
  refine Equiv.ext fun b => ?_
  obtain ⟨k, rfl⟩ := P.reach a b
  rw [Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add,
    Equiv.Perm.mul_apply, h]

theorem shift_pow (x : P.State) (k : ℕ) :
    (P.shift ^ k) x = ((P.next ^ k) x.1, (P.tstep x.2.2 ^ k) x.2.1, x.2.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rfl

/-- **No closed chains.** From every state the run of neighbours above ends. -/
theorem exists_not_above (x : P.State) : ∃ k : ℕ, ¬P.IsAbove ((P.shift ^ k) x) := by
  by_contra h
  push_neg at h
  obtain ⟨c, d, ε⟩ := x
  have idx : ∀ e : P.Cell', ∃ k : ℕ, (P.next ^ k) c = e := fun e => P.reach c e
  choose κ hκ using idx
  set g : P.Cell' → P.Cell' := fun e => (P.tstep ε ^ κ e) d with hg
  have inj : Function.Injective g := by
    intro e e' q
    obtain ⟨σ, hσ, t⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ P.tstep ε = P.next ^ σ := by
      cases ε
      · exact ⟨-1, Or.inr rfl, by rw [zpow_neg_one]; rfl⟩
      · exact ⟨1, Or.inl rfl, by rw [zpow_one]; rfl⟩
    have q' : (P.next ^ (σ * κ e)) d = (P.next ^ (σ * κ e')) d := by
      have := q
      simp only [hg, t] at this
      rwa [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    have fix : (P.next ^ (σ * κ e - σ * κ e')) d = d := by
      rw [show σ * κ e - σ * κ e' = -(σ * κ e') + σ * κ e by ring, zpow_add, Equiv.Perm.mul_apply, q',
        ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    have one := P.next_pow_eq_one fix
    have one' : P.next ^ ((κ e : ℤ) - κ e') = 1 := by
      rcases hσ with s | s <;> subst s
      · simpa using one
      · have := inv_eq_one.2 one
        rw [← zpow_neg] at this
        rwa [show -(-1 * (κ e : ℤ) - -1 * κ e') = (κ e : ℤ) - κ e' by ring] at this
    have : (P.next ^ (κ e : ℤ)) c = (P.next ^ (κ e' : ℤ)) c := by
      rw [show (κ e : ℤ) = κ e' + ((κ e : ℤ) - κ e') by ring, zpow_add, one', mul_one]
    rw [zpow_natCast, zpow_natCast, hκ, hκ] at this
    exact this
  have up : ∀ e, P.zin e < P.zin (g e) := fun e => by
    have a := h (κ e)
    rw [shift_pow] at a
    unfold IsAbove at a
    simp only [hκ] at a
    have o := (P.above_order a).1
    change P.hi e < P.lo (g e) at o
    unfold hi lo at o
    omega
  have bij : Function.Bijective g := Finite.injective_iff_bijective.1 inj
  have s : ∑ e, P.zin (g e) = ∑ e, P.zin e := Equiv.sum_comp (Equiv.ofBijective g bij) P.zin
  have : Nonempty P.Cell' := ⟨c⟩
  have lt : ∑ e, P.zin e < ∑ e, P.zin (g e) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun e _ => up e
  omega

theorem exists_end (x : P.State) : ∃ k : ℕ, ¬P.Link ((P.shift ^ k) x) := by
  obtain ⟨k, hk⟩ := P.exists_not_above x
  exact ⟨k, fun l => hk l.1⟩

/-! ### Every pair of neighbours with a common side lies in exactly one chain -/

/-- the number of cells of the chain that starts at `x` -/
def size (x : P.State) : ℕ := Nat.find (P.exists_end x) + 1

/-- a chain starts at `x` -/
def Start (x : P.State) : Prop := P.Good x ∧ ¬P.Link (P.shift.symm x)

instance : DecidablePred P.Start := fun x => by unfold Start; infer_instance

theorem size_pos (x : P.State) : 0 < P.size x := Nat.succ_pos _

theorem link_of_lt {x : P.State} {k : ℕ} (h : k + 1 < P.size x) : P.Link ((P.shift ^ k) x) := by
  have : k < Nat.find (P.exists_end x) := by unfold size at h; omega
  exact not_not.1 (Nat.find_min (P.exists_end x) this)

theorem end_not_link (x : P.State) : ¬P.Link ((P.shift ^ (P.size x - 1)) x) := by
  unfold size; rw [Nat.add_sub_cancel]; exact Nat.find_spec (P.exists_end x)

theorem shift_succ (x : P.State) (k : ℕ) : (P.shift ^ (k+1)) x = P.shift ((P.shift ^ k) x) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

/-- every state of a chain is a pair of neighbours with a common side -/
theorem good_of_lt {x : P.State} (s : P.Start x) {k : ℕ} (h : k < P.size x) : P.Good ((P.shift ^ k) x) := by
  cases k with
  | zero => simpa using s.1
  | succ k =>
    have l := P.link_of_lt h
    rw [shift_succ]
    exact ⟨l.2.2, Or.inr ((P.ahead_iff _).1 l.2.1)⟩

/-- the orientation of a pair of neighbours with a common side is determined -/
theorem orient_unique {c d : P.Cell'} {ε ε' : Bool} (h : P.Good (c, d, ε)) (h' : P.Good (c, d, ε')) : ε = ε' := by
  obtain ⟨nd, nc⟩ := P.faces_ne h.1
  change P.fin d ≠ P.fout d at nd
  change P.fin c ≠ P.fout c at nc
  by_contra ne
  have a := h.2
  have b := h'.2
  unfold Ahead Behind fo fi at a b
  cases ε <;> cases ε' <;> simp at ne a b <;> rcases a with a | a <;> rcases b with b | b <;>
    first
    | exact nd (a.symm.trans b)
    | exact nd (b.symm.trans a)
    | exact nc (a.trans b.symm)
    | exact nc (b.trans a.symm)

theorem exists_chain (x : P.State) (g : P.Good x) : ∃ s k, P.Start s ∧ k < P.size s ∧ (P.shift ^ k) s = x := by
  have back : ∃ m : ℕ, ¬P.Link (P.shift.symm ((P.shift.symm ^ m) x)) := by
    by_contra h
    push_neg at h
    -- going back for ever would give a closed chain
    have all : ∀ m : ℕ, P.IsAbove ((P.shift.symm ^ m) x) := fun m => by
      cases m with
      | zero => exact g.1
      | succ m => rw [pow_succ', Equiv.Perm.mul_apply]; exact (h m).1
    obtain ⟨k, hk⟩ := P.exists_not_above x
    have per : ∃ T : ℕ, 0 < T ∧ P.shift ^ T = 1 :=
      ⟨orderOf P.shift, orderOf_pos _, pow_orderOf_eq_one _⟩
    obtain ⟨T, T0, hT⟩ := per
    have e : (P.shift ^ k) x = (P.shift.symm ^ (T * k - k)) x := by
      have le : k ≤ T * k := Nat.le_mul_of_pos_left k T0
      have : P.shift ^ k = (P.shift⁻¹) ^ (T * k - k) := by
        rw [inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, Nat.add_sub_cancel' le, pow_mul, hT, one_pow]
      exact congrArg (fun f : Equiv.Perm P.State => f x) this
    exact hk (e ▸ all _)
  classical
  set m := Nat.find back with hm
  set s := (P.shift.symm ^ m) x with hs
  have xs : (P.shift ^ m) s = x := by
    rw [hs, ← Equiv.Perm.mul_apply,
      show P.shift ^ m * P.shift.symm ^ m = 1 by
        change P.shift ^ m * (P.shift⁻¹) ^ m = 1
        rw [inv_pow, mul_inv_cancel]]
    rfl
  have links : ∀ j, j < m → P.Link ((P.shift ^ j) s) := fun j hj => by
    have l := not_not.1 (Nat.find_min back (show m - j - 1 < m by omega))
    have : P.shift.symm ((P.shift.symm ^ (m - j - 1)) x) = (P.shift ^ j) s := by
      rw [hs]
      change (P.shift⁻¹ * (P.shift⁻¹) ^ (m - j - 1)) x = (P.shift ^ j * (P.shift⁻¹) ^ m) x
      refine congrArg (fun f : Equiv.Perm P.State => f x) ?_
      rw [← pow_succ', show m - j - 1 + 1 = m - j by omega]
      rw [eq_comm, ← mul_right_inj (P.shift ^ j)⁻¹, inv_mul_cancel_left, ← inv_pow, ← pow_add]
      congr 1; omega
    rwa [this] at l
  have st : P.Start s := by
    refine ⟨?_, Nat.find_spec back⟩
    rcases Nat.eq_zero_or_pos m with z | z
    · rw [z] at xs; simp only [pow_zero, Equiv.Perm.one_apply] at xs; rw [xs]; exact g
    · have l := links 0 z
      simp only [pow_zero, Equiv.Perm.one_apply] at l
      exact ⟨l.1, Or.inl l.2.1⟩
  refine ⟨s, m, st, ?_, xs⟩
  unfold size
  refine Nat.lt_succ_of_le ((Nat.le_find_iff _ _).2 fun j hj => not_not.2 (links j hj))

theorem chain_unique {s s' : P.State} {k k' : ℕ} (a : P.Start s) (a' : P.Start s') (h : k < P.size s)
    (h' : k' < P.size s') (e : (P.shift ^ k) s = (P.shift ^ k') s') : s = s' ∧ k = k' := by
  have key : ∀ (s s' : P.State) (k k' : ℕ), P.Start s → P.Start s' → k' < P.size s' → k ≤ k' →
      (P.shift ^ k) s = (P.shift ^ k') s' → s = s' ∧ k = k' := by
    intro s s' k k' a a' h' le e
    have e' : s = (P.shift ^ (k' - k)) s' := by
      refine (P.shift ^ k).injective ?_
      rw [e, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' le]
    rcases Nat.eq_zero_or_pos (k' - k) with z | z
    · rw [z, pow_zero, Equiv.Perm.one_apply] at e'; exact ⟨e', by omega⟩
    · exfalso
      have l := P.link_of_lt (x := s') (k := k' - k - 1) (by omega)
      refine a.2 ?_
      have : P.shift.symm s = (P.shift ^ (k' - k - 1)) s' := by
        rw [Equiv.symm_apply_eq, ← shift_succ, show k' - k - 1 + 1 = k' - k by omega]; exact e'
      rwa [this]
  rcases le_total k k' with le | le
  · exact key s s' k k' a a' h' le e
  · obtain ⟨x, y⟩ := key s' s k' k a' a h le e.symm
    exact ⟨x.symm, y.symm⟩

/-- **Every pair of neighbours with a common side lies in exactly one chain.** -/
theorem chain_cover (x : P.State) (g : P.Good x) :
    ∃! q : P.State × ℕ, P.Start q.1 ∧ q.2 < P.size q.1 ∧ (P.shift ^ q.2) q.1 = x := by
  obtain ⟨s, k, a, h, e⟩ := P.exists_chain x g
  refine ⟨(s, k), ⟨a, h, e⟩, ?_⟩
  rintro ⟨s', k'⟩ ⟨a', h', e'⟩
  obtain ⟨u, v⟩ := P.chain_unique a' a h' h (e'.trans e.symm)
  exact Prod.ext u v

/-- **The two ends of a chain.** At each end either the strands separate (no common side), or they stay together
and the next pair has `g ≥ 2` with the order unchanged. -/
theorem chain_ends (x : P.State) (s : P.Start x) :
    (¬P.Behind x ∨ (P.Behind x ∧ P.Ordered (P.shift.symm x) ∧
        4 ≤ P.M (P.shift.symm x).2.1 - P.M (P.shift.symm x).1)) ∧
    (let y := (P.shift ^ (P.size x - 1)) x
     ¬P.Ahead y ∨ (P.Ahead y ∧ P.Ordered (P.shift y) ∧ 4 ≤ P.M (P.shift y).2.1 - P.M (P.shift y).1)) := by
  constructor
  · by_cases b : P.Behind x
    · have o := P.ordered_prev s.1.1 b
      refine Or.inr ⟨b, o, P.far_of_ordered o fun up => s.2 ?_⟩
      have e : P.shift (P.shift.symm x) = x := Equiv.apply_symm_apply _ _
      refine ⟨up, (P.ahead_iff _).2 (by rwa [e]), by rw [e]; exact s.1.1⟩
    · exact Or.inl b
  · intro y
    have gy := P.good_of_lt s (k := P.size x - 1) (by have := P.size_pos x; omega)
    by_cases a : P.Ahead y
    · have o := P.ordered_next gy.1 a
      exact Or.inr ⟨a, o, P.far_of_ordered o fun up => P.end_not_link x ⟨gy.1, a, up⟩⟩
    · exact Or.inl a

end Lattice.Polygon
