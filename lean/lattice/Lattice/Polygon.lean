/- Closed self-avoiding lattice polygons in `ℤ³` as cyclic words, and the passage to `LocallyAllowed`. -/
import Lattice.WordSums
import Mathlib.Tactic.Abel

namespace Lattice

variable {n : ℕ} [NeZero n]

/-- the vertex before step `i`, for a walk that starts at the origin -/
def vertex (w : ZMod n → Step) (i : ZMod n) : Int × Int × Int := ∑ k ∈ Finset.range i.val, (w k).vec

/-- A closed self-avoiding lattice polygon with `n` edges, given by its steps, without `a,b,-a` and without the
word `a,b,c,-a,-b` with `a,b,c` along three axes (a shortest polygon of a nontrivial knot has neither:
`lem:uturn` and the Empty-Box lemma; that they can be removed without changing the knot type is not proved here). -/
structure Polygon (n : ℕ) [NeZero n] where
  w : ZMod n → Step
  /-- more than two edges -/
  two_lt : 2 < n
  /-- the walk closes up -/
  closes : ∑ i, (w i).vec = 0
  /-- the `n` vertices are distinct -/
  simple : Function.Injective (vertex w)
  uturn : ∀ i, w (i+2) ≠ (w i).opp
  box : ∀ i, (w i).axis ≠ (w (i+1)).axis → (w (i+2)).axis ≠ (w i).axis → (w (i+2)).axis ≠ (w (i+1)).axis →
    ¬(w (i+3) = (w i).opp ∧ w (i+4) = (w (i+1)).opp)

theorem sum_range_cast {M : Type*} [AddCommMonoid M] (f : ZMod n → M) : ∑ k ∈ Finset.range n, f k = ∑ i, f i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  change ∑ k ∈ Finset.range (m+1), f k = ∑ i : Fin (m+1), f i
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => congrArg f (Fin.cast_val_eq_self i)

namespace Polygon
variable (P : Polygon n)

/-- the vertices -/
def v (i : ZMod n) : Int × Int × Int := vertex P.w i

theorem v_succ (i : ZMod n) : P.v (i+1) = P.v i + (P.w i).vec := by
  have h1 : 1 < n := by have := P.two_lt; omega
  have : Fact (1 < n) := ⟨h1⟩
  unfold v vertex
  by_cases h : i.val + 1 < n
  · rw [ZMod.val_add_of_lt (by rwa [ZMod.val_one]), ZMod.val_one, Finset.sum_range_succ, ZMod.natCast_rightInverse i]
  · have e : i.val + 1 = n := by have := ZMod.val_lt i; omega
    have z : i + 1 = 0 := by
      have : ((i.val + 1 : ℕ) : ZMod n) = 0 := by rw [e, ZMod.natCast_self]
      rwa [Nat.cast_add, ZMod.natCast_rightInverse i, Nat.cast_one] at this
    have s := Finset.sum_range_succ (fun k : ℕ => (P.w k).vec) i.val
    rw [e, sum_range_cast (fun k => (P.w k).vec), P.closes, ZMod.natCast_rightInverse i] at s
    rw [z, ZMod.val_zero, Finset.sum_range_zero]; exact s

theorem v_injective : Function.Injective P.v := P.simple

/-- no step is followed at once by its opposite -/
theorem back (i : ZMod n) : P.w (i+1) ≠ (P.w i).opp := by
  intro h
  have e : P.v (i+1+1) = P.v i := by
    have o : ∀ c : Step, c.vec + c.opp.vec = 0 := by decide
    rw [v_succ, v_succ, h, add_assoc, o, add_zero]
  have := P.v_injective e
  have two : ((2 : ℕ) : ZMod n) = 0 := by
    have : i + (1 + 1) = i + 0 := by rw [add_zero, ← add_assoc]; exact this
    have := add_left_cancel this
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]; exact this
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 n).1 two)
  have := P.two_lt; omega

/-! ### The polygon has at least 8 edges -/

theorem no_four : ∀ a b : Step, b ≠ a.opp → ∀ c : Step, c ≠ b.opp → c ≠ a.opp → ∀ d : Step, d ≠ c.opp → d ≠ b.opp →
    a ≠ d.opp → a.vec + b.vec + c.vec + d.vec ≠ 0 := by
  decide +kernel

theorem no_six : ∀ a b : Step, b ≠ a.opp → ∀ c : Step, c ≠ b.opp → c ≠ a.opp → ∀ d : Step, d ≠ c.opp → d ≠ b.opp →
    ∀ e : Step, e ≠ d.opp → e ≠ c.opp → a ≠ e.opp → ∀ f : Step, f ≠ e.opp → f ≠ d.opp → a ≠ f.opp → b ≠ f.opp →
    a.vec + b.vec + c.vec + d.vec + e.vec + f.vec = 0 →
    a.axis ≠ b.axis ∧ c.axis ≠ a.axis ∧ c.axis ≠ b.axis ∧ d = a.opp ∧ e = b.opp := by
  decide +kernel

include P in
theorem eight_le : 8 ≤ n := by
  have t := P.two_lt
  have even : (2:ℤ) ∣ n := by
    have odd : ∀ c : Step, (c.vec.1 + c.vec.2.1 + c.vec.2.2) % 2 = 1 := by decide
    let f : Int × Int × Int →+ ℤ :=
      { toFun := fun p => p.1 + p.2.1 + p.2.2
        map_zero' := rfl
        map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add]; ring }
    have s : ∑ i, f (P.w i).vec = 0 := by rw [← map_sum, P.closes, map_zero]
    have : (2:ℤ) ∣ ∑ i : ZMod n, (f (P.w i).vec - 1) := by
      refine Finset.dvd_sum fun i _ => ?_
      have := odd (P.w i)
      change (2:ℤ) ∣ (P.w i).vec.1 + (P.w i).vec.2.1 + (P.w i).vec.2.2 - 1
      omega
    rw [Finset.sum_sub_distrib, s, Finset.sum_const, Finset.card_univ, ZMod.card] at this
    simpa using this
  have h4 : n ≠ 4 := by
    intro e; subst e
    have c := P.closes
    change ∑ i : Fin 4, (P.w i).vec = 0 at c
    rw [Fin.sum_univ_four] at c
    exact no_four (P.w 0) (P.w 1) (P.back 0) (P.w 2) (P.back 1) (P.uturn 0) (P.w 3) (P.back 2) (P.uturn 1) (P.back 3) c
  have h6 : n ≠ 6 := by
    intro e; subst e
    have c := P.closes
    change ∑ i : Fin 6, (P.w i).vec = 0 at c
    rw [Fin.sum_univ_six] at c
    obtain ⟨x1, x2, x3, x4, x5⟩ := no_six (P.w 0) (P.w 1) (P.back 0) (P.w 2) (P.back 1) (P.uturn 0) (P.w 3) (P.back 2)
      (P.uturn 1) (P.w 4) (P.back 3) (P.uturn 2) (P.uturn 4) (P.w 5) (P.back 4) (P.uturn 3) (P.back 5)
      (P.uturn 5) c
    exact P.box 0 x1 x2 x3 ⟨x4, x5⟩
  omega

/-! ### Every window is allowed -/

theorem v_add (i : ZMod n) (m : ℕ) : P.v (i + m) = P.v i + ∑ k ∈ Finset.range m, (P.w (i + k)).vec := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc, v_succ, ih, add_assoc]

/-- `m` steps of the polygon from step `i` -/
def seg (i : ZMod n) (m : ℕ) : List Step := (List.range m).map fun k : ℕ => P.w (i + k)

theorem seg_succ (i : ZMod n) (m : ℕ) : P.seg i (m+1) = P.w i :: P.seg (i+1) m := by
  unfold seg
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · exact List.map_congr_left fun k _ => by
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]; ring_nf

theorem seg_add (i : ZMod n) (a b : ℕ) : P.seg i (a+b) = P.seg i a ++ P.seg (i + a) b := by
  unfold seg
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun k _ => by simp [add_assoc]

@[simp] theorem seg_length (i : ZMod n) (m : ℕ) : (P.seg i m).length = m := by simp [seg]

/-- a subword of a segment consists of consecutive steps of the polygon -/
theorem infix_seg {l : List Step} {i : ZMod n} {m : ℕ} (h : l <:+: P.seg i m) :
    ∃ j : ZMod n, l = P.seg j l.length := by
  obtain ⟨a, b, e⟩ := h
  refine ⟨i + a.length, ?_⟩
  have hm : m = a.length + l.length + b.length := by
    have := congrArg List.length e; simp at this; omega
  rw [hm, seg_add, seg_add] at e
  have e1 := List.append_inj e (by simp)
  have e2 := List.append_inj e1.1 (by simp)
  exact e2.2

theorem noBacktrack_seg (i : ZMod n) (m : ℕ) : NoBacktrack (P.seg i m) := by
  intro a h
  obtain ⟨j, e⟩ := P.infix_seg h
  simp only [List.length_cons, List.length_nil, seg_succ, List.cons.injEq] at e
  exact P.back j (by rw [← e.1, ← e.2.1])

theorem noUTurn_seg (i : ZMod n) (m : ℕ) : NoUTurn (P.seg i m) := by
  intro a b h
  obtain ⟨j, e⟩ := P.infix_seg h
  simp only [List.length_cons, List.length_nil, seg_succ, List.cons.injEq] at e
  have := P.uturn j
  rw [show j + 2 = j+1+1 by ring] at this
  exact this (by rw [← e.1, ← e.2.2.1])

theorem noBox_seg (i : ZMod n) (m : ℕ) : NoBox (P.seg i m) := by
  intro a b c ab ca cb h
  obtain ⟨j, e⟩ := P.infix_seg h
  simp only [List.length_cons, List.length_nil, seg_succ, List.cons.injEq] at e
  obtain ⟨e0, e1, e2, e3, e4, -⟩ := e
  have := P.box j
  rw [show j + 2 = j+1+1 by ring, show j + 3 = j+1+1+1 by ring, show j + 4 = j+1+1+1+1 by ring] at this
  rw [← e0, ← e1, ← e2, ← e3, ← e4] at this
  exact this ab ca cb ⟨rfl, rfl⟩

theorem positions_seg (i : ZMod n) (m : ℕ) :
    ∀ q, positions q (P.seg i m) = (List.range (m+1)).map fun k : ℕ => q + (P.v (i + k) - P.v i) := by
  induction m generalizing i with
  | zero => intro q; simp [seg, positions]
  | succ m ih =>
    intro q
    rw [seg_succ, positions, ih (i+1) (q + (P.w i).vec), List.range_succ_eq_map (n := m+1), List.map_cons,
      List.map_map]
    congr 1
    · simp
    · refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      rw [show i + ((k:ZMod n) + 1) = i + 1 + k by ring, v_succ]; abel

theorem selfAvoiding_seg (i : ZMod n) (m : ℕ) (h : m < n) : SelfAvoiding (P.seg i m) := by
  unfold SelfAvoiding
  rw [positions_seg]
  refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  have e' := P.v_injective (sub_left_injective (add_left_cancel e))
  have c := congrArg ZMod.val (add_left_cancel e')
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at c

/-- **Every window of 7 steps satisfies the conditions of the finite computations.** -/
theorem locallyAllowed (P : Polygon n) : LocallyAllowed P.w := by
  intro i
  have e : [P.w i, P.w (i+1), P.w (i+2), P.w (i+3), P.w (i+4), P.w (i+5), P.w (i+6)] = P.seg i 7 := by
    simp [seg, List.range_succ]
  rw [e]
  have := P.eight_le
  exact ⟨⟨P.noBacktrack_seg i 7, P.noUTurn_seg i 7, P.selfAvoiding_seg i 7 (by omega)⟩, P.noBox_seg i 7⟩

/-! ### The three views -/

/-- the permutation of the coordinates that belongs to `Cells.rot A` -/
def perm (A : Fin 3) : Int × Int × Int →+ Int × Int × Int where
  toFun p := match A.val with
    | 0 => (p.2.1, p.2.2, p.1)
    | 1 => (p.2.2, p.1, p.2.1)
    | _ => p
  map_zero' := by fin_cases A <;> rfl
  map_add' a b := by fin_cases A <;> rfl

theorem vec_rot : ∀ (A : Fin 3) (c : Step), (Cells.rot A.val c).vec = perm A c.vec := by decide
theorem rot_opp : ∀ (A : Fin 3) (c : Step), (Cells.rot A.val c).opp = Cells.rot A.val c.opp := by decide
theorem rot_axis : ∀ (A : Fin 3) (a b : Step), (Cells.rot A.val a).axis ≠ (Cells.rot A.val b).axis → a.axis ≠ b.axis := by
  decide
theorem rot_inj : ∀ (A : Fin 3) (a b : Step), Cells.rot A.val a = Cells.rot A.val b → a = b := by decide
theorem perm_inj (A : Fin 3) : Function.Injective (perm A) := by
  intro a b h
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  fin_cases A <;> simp only [perm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h ⊢ <;> tauto

/-- the polygon seen with another axis as the vertical one -/
def rot (A : Fin 3) : Polygon n where
  w i := Cells.rot A.val (P.w i)
  two_lt := P.two_lt
  closes := by simp only [vec_rot, ← map_sum, P.closes, map_zero]
  simple := by
    have : vertex (fun i => Cells.rot A.val (P.w i)) = perm A ∘ vertex P.w := by
      funext i; simp only [vertex, vec_rot, Function.comp_apply, map_sum]
    rw [this]; exact (perm_inj A).comp P.simple
  uturn i h := P.uturn i (rot_inj A _ _ (by rwa [rot_opp] at h))
  box i ab ca cb h := by
    rw [rot_opp, rot_opp] at h
    exact P.box i (rot_axis A _ _ ab) (rot_axis A _ _ ca) (rot_axis A _ _ cb) ⟨rot_inj A _ _ h.1, rot_inj A _ _ h.2⟩

end Polygon
end Lattice
