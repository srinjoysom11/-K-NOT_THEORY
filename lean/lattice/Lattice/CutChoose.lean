/- **The choice of the sides.** For one of the four constants (`n = 1, .., 4`) each chain gets one crossing at most.
The strand that runs on the other one passes it on the left or on the right at each face of the chain
(`lam`, a sign). At an end with no common side the sign is forced by the square; elsewhere it is chosen. The crossing
is in the one cell where the sign changes (`istar`). The signs then fix the order of the offsets of the two joints on
each shared face (`req`), and the point of the chapter is that no two chains ask for different orders
(`req_unique`). -/
import Lattice.CutPlane

open Ropelength Real Set

namespace Lattice
namespace Cut

open Sharp (cell K K_pos cell_succ cell_eq cell_per cell_surj)
open Polygon (hv)

variable {n : ℕ} [NeZero n] (P : Polygon n)

/-! ### Signs of the square -/

/-- the sign of the cross product of the outward direction of a side with the direction along it -/
def chi (s : Step) : ℤ := if s = 0 ∨ s = 3 then 1 else -1

/-- twice the signed area of the triangle of the three side midpoints, times two -/
def tz (a b c : Step) : ℤ :=
  ((hv b).1 - (hv a).1) * ((hv c).2 - (hv a).2) - ((hv b).2 - (hv a).2) * ((hv c).1 - (hv a).1)

theorem chi_cases (s : Step) : chi s = 1 ∨ chi s = -1 := by unfold chi; split <;> simp
theorem chi_opp : ∀ s : Step, s.val < 4 → chi s.opp = -chi s := by decide
theorem tz_cases : ∀ a b c : Step, a.val < 4 → b.val < 4 → c.val < 4 → a ≠ b → a ≠ c → b ≠ c →
    tz a b c = 2 ∨ tz a b c = -2 := by decide

/-! ### The crossing cell of a chain -/

/-- the last state of the chain that starts at `x` -/
def lst (x : P.State) : P.State := P.st x (P.size x - 1)

/-- the side of the other strand at the start, when the two strands enter by different sides -/
def g0 (x : P.State) : ℤ := (tz (P.fin x.1) (P.fout x.1) (P.fi x.2.2 x.2.1)).sign
/-- the same at the end -/
def g1 (x : P.State) : ℤ := (tz (P.fin (lst P x).1) (P.fout (lst P x).1) (P.fo x.2.2 (lst P x).2.1)).sign

def s0 (x : P.State) : ℤ := if ¬P.Behind x then g0 P x else if ¬P.Ahead (lst P x) then g1 P x else 1
def s1 (x : P.State) : ℤ := if ¬P.Ahead (lst P x) then g1 P x else s0 P x

/-- the order in this cell is not certainly right, for the structure `σ` and the constant number `m` -/
def Wn (σ m : ℤ) (y : P.State) : Prop := WrongInt σ m (P.M y.1) (P.M y.2.1) (P.dirq y.1) (P.dirq y.2.1)

instance (σ m : ℤ) (y : P.State) : Decidable (Wn P σ m y) := by unfold Wn WrongInt; infer_instance

/-- the cell of the chain that carries the crossing -/
def istar (m : ℤ) (x : P.State) : ℕ :=
  if h : ∃ k, k < P.size x ∧ ¬Wn P (-s1 P x) m (P.st x k) then Nat.find h else 0

/-- the sign at the face `t` of the chain -/
def lam (m : ℤ) (x : P.State) (t : ℕ) : ℤ := if t ≤ istar P m x then s0 P x else s1 P x

theorem istar_lt (m : ℤ) (x : P.State) : istar P m x < P.size x := by
  unfold istar
  split
  next h => exact (Nat.find_spec h).1
  next => exact P.size_pos x

theorem istar_wrong {m : ℤ} {x : P.State} (h : Wn P (-s1 P x) m (P.st x (istar P m x))) :
    ∀ k, k < P.size x → Wn P (-s1 P x) m (P.st x k) := by
  intro k hk
  by_contra c
  have e : ∃ k, k < P.size x ∧ ¬Wn P (-s1 P x) m (P.st x k) := ⟨k, hk, c⟩
  unfold istar at h
  rw [dif_pos e] at h
  exact (Nat.find_spec e).2 h

theorem lam_zero (m : ℤ) (x : P.State) : lam P m x 0 = s0 P x := by unfold lam; rw [if_pos (Nat.zero_le _)]
theorem lam_size (m : ℤ) (x : P.State) : lam P m x (P.size x) = s1 P x := by
  unfold lam; rw [if_neg]; have := istar_lt P m x; omega

/-! ### The number of a piece -/

/-- the number of the piece of a cell that is not a reversal -/
noncomputable def pj (c : P.Cell') : ℤ := Classical.epsilon fun j => cell P (p P j) = c

theorem pj_spec {c : P.Cell'} (h : ¬P.IsRev c) : cell P (p P (pj P c)) = c := by
  refine Classical.epsilon_spec (p := fun j => cell P (p P j) = c) ?_
  obtain ⟨q, -, -, hq⟩ := cell_surj P c
  have : ¬IsR P q := by rw [isR_iff, hq]; exact h
  obtain ⟨j, hj⟩ := p_surj P this
  exact ⟨j, show cell P (p P j) = c by rw [hj, hq]⟩

theorem cell_p_per (j : ℤ) : cell P (p P (j + N P)) = cell P (p P j) := by rw [p_per, cell_per]

theorem cell_p_mod {j k : ℤ} (h : (N P : ℤ) ∣ k - j) : cell P (p P k) = cell P (p P j) := by
  obtain ⟨q, hq⟩ := h
  have per : Function.Periodic (fun i => cell P (p P i)) (N P : ℤ) := cell_p_per P
  have := per.int_mul q j
  simp only [Int.cast_id] at this
  rwa [show j + q * (N P:ℤ) = k by rw [mul_comm]; omega] at this

theorem above_nr {c d : P.Cell'} (h : P.Above c d) : ¬P.IsRev c ∧ ¬P.IsRev d := by
  obtain ⟨a, b⟩ := P.faces_ne h
  exact ⟨b, a⟩

/-! ### Edges on one face -/

theorem mid_cell {q r : ℤ} (h : cell P q = cell P r) : mid P q = mid P r := by
  unfold mid S site cout; rw [h]
theorem cin_cell {q r : ℤ} (h : cell P q = cell P r) : cin P q = cin P r := by unfold cin; rw [h]
theorem cout_cell {q r : ℤ} (h : cell P q = cell P r) : cout P q = cout P r := by unfold cout; rw [h]
theorem zin_cell {q r : ℤ} (h : cell P q = cell P r) : zin P q = zin P r := by unfold zin; rw [h]
theorem zout_cell {q r : ℤ} (h : cell P q = cell P r) : zout P q = zout P r := by unfold zout; rw [h]

/-- the side of the cell `q` by which the face of an edge is seen -/
theorem sides {q r : ℤ} (m : mid P q = mid P r) :
    (site P q = site P r ∧ cout P q = cout P r) ∨
      (site P q = site P r + hv (cout P r) ∧ cout P q = (cout P r).opp) := by
  unfold mid S at m
  rcases faces (cout_hor P q) (cout_hor P r) m with ⟨s, t⟩ | ⟨s, t⟩
  · exact Or.inl ⟨s.symm, t.symm⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rw [t, Polygon.hv_opp, s]; abel
    · rw [t]; exact (opp_opp _).symm

theorem tau_face {j k : ℤ} (m : mid P (p P j) = mid P (p P k)) :
    tau (cout P (p P j)) = tau (cout P (p P k)) := by
  rcases sides P m with ⟨-, t⟩ | ⟨-, t⟩
  · rw [t]
  · rw [t, tau_opp]

/-- a cell has one edge on each of its two sides: an edge of the side `s` at a level of the cell is that edge -/
theorem own_edge {e a q : ℤ} {s : Step} {l : ℤ} (ea : cell P e = cell P a) (ne : cin P a ≠ cout P a)
    (le : e = q ∧ cout P e = s ∨ e = q+1 ∧ cin P e = s)
    (ca : (s = cin P a ∧ l = zin P a) ∨ (s = cout P a ∧ l = zout P a)) : zout P q = l := by
  rcases le with ⟨rfl, t⟩ | ⟨rfl, t⟩
  · have out : s = cout P a := t.symm.trans (cout_cell P ea)
    rcases ca with ⟨c1, -⟩ | ⟨-, c2⟩
    · exact absurd (c1.symm.trans out) ne
    · rw [c2]; exact zout_cell P ea
  · have inn : s = cin P a := t.symm.trans (cin_cell P ea)
    rcases ca with ⟨-, c2⟩ | ⟨c1, -⟩
    · have := zin_cell P ea
      rw [zin_succ] at this
      rw [c2]; exact this
    · exact absurd (inn.symm.trans c1) ne

/-- **No edge of a face lies between the two edges of a pair of neighbours.** `c` is the cell `a`, `d` is the cell
`b`; `la, ld` are the levels of their edges on the face `s` of the square. -/
theorem no_between {c d : P.Cell'} (A : P.Above c d) {a b q : ℤ} (ha : cell P a = c) (hb : cell P b = d)
    {s : Step} (sh : s.val < 4) (mq : mid P q = S P a + u s / 2) {la ld : ℤ}
    (ca : (s = cin P a ∧ la = zin P a) ∨ (s = cout P a ∧ la = zout P a))
    (da : (s = cin P b ∧ ld = zin P b) ∨ (s = cout P b ∧ ld = zout P b))
    (l : la < zout P q) (h : zout P q < ld) : False := by
  set x := zout P q with hx
  -- the cell at this site that has the edge
  obtain ⟨e, se, le, he⟩ : ∃ e : ℤ, site P e = site P a ∧ (e = q ∧ cout P e = s ∨ e = q+1 ∧ cin P e = s)
      ∧ (P.lo (cell P e) ≤ x ∧ x ≤ P.hi (cell P e)) := by
    have m' := mq
    unfold mid S at m'
    rcases faces (cout_hor P q) sh m' with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · exact ⟨q, x1.symm, Or.inl ⟨rfl, x2.symm⟩, zout_mem P q⟩
    · have c1 : cin P (q+1) = s := by rw [cin_succ, x2]
      refine ⟨q+1, ?_, Or.inr ⟨rfl, c1⟩, ?_⟩
      · rw [site_succ]; exact x1.symm
      · rw [hx, ← zin_succ]; exact zin_mem P (q+1)
  have sa : P.site (cell P e) = P.site c := by rw [← ha]; exact se
  have sd : P.site c = P.site d := A.1
  have o := (P.above_order A).1
  have nec : cin P a ≠ cout P a := by
    have := (P.faces_ne A).2
    unfold cin cout; rw [ha]; exact this
  have ned : cin P b ≠ cout P b := by
    have := (P.faces_ne A).1
    unfold cin cout; rw [hb]; exact this
  have ec : cell P e ≠ c := fun k => by
    have := own_edge P (k.trans ha.symm) nec le ca
    omega
  have ed : cell P e ≠ d := fun k => by
    have := own_edge P (k.trans hb.symm) ned le da
    omega
  -- a third cell over the site, between the two: they are too far apart
  have lac : P.lo c ≤ la ∧ la ≤ P.hi c := by
    rcases ca with ⟨-, c2⟩ | ⟨-, c2⟩
    · rw [c2, ← ha]; exact zin_mem P a
    · rw [c2, ← ha]; exact zout_mem P a
  have ldd : P.lo d ≤ ld ∧ ld ≤ P.hi d := by
    rcases da with ⟨-, c2⟩ | ⟨-, c2⟩
    · rw [c2, ← hb]; exact zin_mem P b
    · rw [c2, ← hb]; exact zout_mem P b
  have dc := P.disjoint_columns (cell P e) c ec sa
  have dd := P.disjoint_columns (cell P e) d ed (sa.trans sd)
  have e' : ∀ c : P.Cell', P.M c = P.lo c + P.hi c := fun c => by
    unfold Polygon.M Polygon.lo Polygon.hi; omega
  have := e' c
  have := e' d
  have := A.2.2
  have : P.lo (cell P e) ≤ P.hi (cell P e) := by unfold Polygon.lo Polygon.hi; omega
  omega

/-! ### What a shared face asks of its two joints -/

/-- a pair of neighbours with a common side ahead (`b = true`) or behind -/
structure Inc (y : P.State) (b : Bool) : Prop where
  above : P.IsAbove y
  side : if b then P.Ahead y else P.Behind y

/-- the joint of the lower strand on the shared face, and that of the upper one -/
noncomputable def jJ (y : P.State) (b : Bool) : ℤ := if b then pj P y.1 else pj P y.1 - 1
noncomputable def jK (y : P.State) (b : Bool) : ℤ := if b = y.2.2 then pj P y.2.1 else pj P y.2.1 - 1
/-- the level of the edge of the lower strand on the face, and that of the upper one -/
def lc (y : P.State) (b : Bool) : ℤ := if b then P.zout y.1 else P.zin y.1
def ld (y : P.State) (b : Bool) : ℤ := if b = y.2.2 then P.zout y.2.1 else P.zin y.2.1
/-- the side of the lower cell on which the face is -/
def fs (y : P.State) (b : Bool) : Step := if b then P.fout y.1 else P.fin y.1

theorem fs_hor (y : P.State) (b : Bool) : (fs P y b).val < 4 := by
  unfold fs; split
  · exact P.hor_fout _
  · exact P.hor_fin _

/-- what is known of the face of an incidence -/
structure FaceData (y : P.State) (b : Bool) : Prop where
  c : cell P (p P (pj P y.1)) = y.1
  d : cell P (p P (pj P y.2.1)) = y.2.1
  /-- the edges of the lower and the upper joint on the face -/
  edgeJ : ∃ r, p P (jJ P y b) ≤ r ∧ r < p P (jJ P y b + 1) ∧ zout P r = lc P y b
  edgeK : ∃ r, p P (jK P y b) ≤ r ∧ r < p P (jK P y b + 1) ∧ zout P r = ld P y b
  midJ : mid P (p P (jJ P y b)) = S P (p P (pj P y.1)) + u (fs P y b) / 2
  midK : mid P (p P (jK P y b)) = S P (p P (pj P y.1)) + u (fs P y b) / 2
  sideK : fs P y b = if b = y.2.2 then P.fout y.2.1 else P.fin y.2.1
  lt : lc P y b < ld P y b

theorem exit_edge (j : ℤ) : ∃ r, p P j ≤ r ∧ r < p P (j+1) ∧ zout P r = zout P (p P j) :=
  ⟨p P j, le_rfl, p_succ_lt P j, rfl⟩

theorem entry_edge (j : ℤ) : ∃ r, p P (j-1) ≤ r ∧ r < p P (j-1+1) ∧ zout P r = zin P (p P j) := by
  have lt := p_succ_lt P (j-1)
  rw [sub_add_cancel] at lt ⊢
  refine ⟨p P j - 1, by omega, by omega, ?_⟩
  rw [← zin_succ, sub_add_cancel]

theorem face_data {y : P.State} {b : Bool} (h : Inc P y b) : FaceData P y b := by
  obtain ⟨nc, nd⟩ := above_nr P h.above
  have hc := pj_spec P nc
  have hd := pj_spec P nd
  have sd : site P (p P (pj P y.2.1)) = site P (p P (pj P y.1)) := by
    unfold site; rw [hc, hd]; exact h.above.1.symm
  have sS : S P (p P (pj P y.2.1)) = S P (p P (pj P y.1)) := by unfold S; rw [sd]
  have o := (P.above_order h.above).1
  have lcm : P.lo y.1 ≤ lc P y b ∧ lc P y b ≤ P.hi y.1 := by
    unfold lc Polygon.lo Polygon.hi; split <;> omega
  have ldm : P.lo y.2.1 ≤ ld P y b ∧ ld P y b ≤ P.hi y.2.1 := by
    unfold ld Polygon.lo Polygon.hi; split <;> omega
  have midc : mid P (p P (jJ P y b)) = S P (p P (pj P y.1)) + u (fs P y b) / 2 := by
    unfold jJ fs
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [mid_entry]; unfold cin; rw [hc]
    · simp only [if_true]
      unfold mid cout; rw [hc]
  have side : fs P y b = (if b = y.2.2 then P.fout y.2.1 else P.fin y.2.1) := by
    have s := h.side
    unfold fs
    cases b <;> cases e : y.2.2 <;>
      simp only [Polygon.Ahead, Polygon.Behind, Polygon.fo, Polygon.fi, e, Bool.false_eq_true,
        if_true, if_false, Bool.true_eq_false] at s ⊢ <;> exact s
  refine ⟨hc, hd, ?_, ?_, midc, ?_, side, by omega⟩
  · unfold jJ lc
    cases b
    · simp only [Bool.false_eq_true, if_false]
      have := entry_edge P (pj P y.1)
      have z : zin P (p P (pj P y.1)) = P.zin y.1 := by unfold zin; rw [hc]
      rwa [z] at this
    · simp only [if_true]
      have := exit_edge P (pj P y.1)
      have z : zout P (p P (pj P y.1)) = P.zout y.1 := by unfold zout; rw [hc]
      rwa [z] at this
  · unfold jK ld
    by_cases c : b = y.2.2
    · simp only [if_pos c]
      have := exit_edge P (pj P y.2.1)
      have z : zout P (p P (pj P y.2.1)) = P.zout y.2.1 := by unfold zout; rw [hd]
      rwa [z] at this
    · simp only [if_neg c]
      have := entry_edge P (pj P y.2.1)
      have z : zin P (p P (pj P y.2.1)) = P.zin y.2.1 := by unfold zin; rw [hd]
      rwa [z] at this
  · rw [side, ← sS]
    unfold jK
    split
    · unfold mid cout; rw [hd]
    · rw [mid_entry]; unfold cin; rw [hd]

/-- the edges of one joint lie on one side of the edges of another on the same face -/
theorem order_joints {j k q q' r r' : ℤ} (m : mid P (p P j) = mid P (p P k)) (ne : ¬(N P : ℤ) ∣ k - j)
    (a : p P j ≤ q) (b : q < p P (j+1)) (a' : p P k ≤ q') (b' : q' < p P (k+1))
    (c : p P j ≤ r) (d : r < p P (j+1)) (c' : p P k ≤ r') (d' : r' < p P (k+1))
    (lt : zout P q < zout P q') : zout P r < zout P r' :=
  joint_order P m ne a b a' b' c d c' d' lt

/-- the two joints of a shared face are different -/
theorem joints_ne {y : P.State} {b : Bool} (h : Inc P y b) : ¬(N P : ℤ) ∣ jK P y b - jJ P y b := by
  intro dv
  have F := face_data P h
  obtain ⟨nc, nd⟩ := above_nr P h.above
  set J := jJ P y b with hJ
  have eK := cell_p_mod P dv
  have eK' : cell P (p P (jK P y b + 1)) = cell P (p P (J+1)) :=
    cell_p_mod P (by rwa [show jK P y b + 1 - (J+1) = jK P y b - J by ring])
  -- both cells are ends of the joint `J`
  have hc : y.1 = cell P (p P J) ∨ y.1 = cell P (p P (J+1)) := by
    rw [hJ]; unfold jJ
    cases b
    · right; simp only [Bool.false_eq_true, if_false, sub_add_cancel]; exact F.c.symm
    · left; simp only [if_true]; exact F.c.symm
  have hd : y.2.1 = cell P (p P J) ∨ y.2.1 = cell P (p P (J+1)) := by
    unfold jK at eK eK'
    split at eK
    next c => left; rw [← eK, F.d]
    next c =>
      right
      rw [if_neg c, sub_add_cancel] at eK'
      rw [← eK', F.d]
  have ne : y.1 ≠ y.2.1 := fun e => by
    have := h.above.2.1
    rw [e] at this; omega
  have m3 : |P.M y.2.1 - P.M y.1| ≤ 3 := by
    have := h.above.2; rw [abs_le]; omega
  have two : |Mc P (p P (J+1)) - Mc P (p P J)| ≤ 3 := by
    unfold Mc
    rcases hc with x | x <;> rcases hd with z | z
    · exact absurd (x.trans z.symm) ne
    · rw [← x, ← z]; exact m3
    · rw [← x, ← z, abs_sub_comm]; exact m3
    · exact absurd (x.trans z.symm) ne
  -- so the joint has no reversal, and the pieces are in two cubes
  have adj : p P (J+1) = p P J + 1 := by
    have lt := p_succ_lt P J
    by_contra g
    have := long_joint P J (by omega)
    omega
  have same : site P (p P J) = site P (p P (J+1)) := by
    unfold site
    rcases hc with x | x <;> rcases hd with z | z
    · exact absurd (x.trans z.symm) ne
    · rw [← x, ← z]; exact h.above.1
    · rw [← x, ← z]; exact h.above.1.symm
    · exact absurd (x.trans z.symm) ne
  rw [adj, site_succ] at same
  have z : hv (cout P (p P J)) = 0 := by
    have := same.symm
    rwa [add_eq_left] at this
  have nz : ∀ s : Step, s.val < 4 → hv s ≠ 0 := by decide
  exact nz _ (cout_hor P _) z

/-- two incidences with the same upper joint are one face of one chain -/
theorem inc_same {y y' : P.State} {b b' : Bool} (h : Inc P y b) (h' : Inc P y' b')
    (dv : (N P : ℤ) ∣ jK P y' b' - jK P y b) :
    (y' = y ∧ b' = b) ∨ (b = true ∧ b' = false ∧ y' = P.shift y) ∨
      (b = false ∧ b' = true ∧ y = P.shift y') := by
  have F := face_data P h
  have F' := face_data P h'
  -- the joints of the two incidences
  have mK : mid P (p P (jK P y' b')) = mid P (p P (jK P y b)) := mid_cell P (cell_p_mod P dv)
  have mJJ : mid P (p P (jJ P y' b')) = mid P (p P (jJ P y b)) := by
    rw [F'.midJ, ← F'.midK, mK, F.midK, ← F.midJ]
  obtain ⟨r, r1, r2, rz⟩ := F.edgeJ
  obtain ⟨t, t1, t2, tz'⟩ := F.edgeK
  obtain ⟨r', r1', r2', rz'⟩ := F'.edgeJ
  obtain ⟨t', t1', t2', tz''⟩ := F'.edgeK
  have mr : mid P r = mid P (p P (jJ P y b)) := mid_joint P r1 r2
  have mr' : mid P r' = mid P (p P (jJ P y b)) := (mid_joint P r1' r2').trans mJJ
  have mt : mid P t = mid P (p P (jK P y b)) := mid_joint P t1 t2
  have mt' : mid P t' = mid P (p P (jK P y b)) := (mid_joint P t1' t2').trans mK
  have JK : mid P (p P (jJ P y b)) = mid P (p P (jK P y b)) := by rw [F.midJ, F.midK]
  -- the face seen from the two cells
  have ca : ∀ (y : P.State) (b : Bool), FaceData P y b →
      (fs P y b = cin P (p P (pj P y.1)) ∧ lc P y b = zin P (p P (pj P y.1))) ∨
        (fs P y b = cout P (p P (pj P y.1)) ∧ lc P y b = zout P (p P (pj P y.1))) := by
    intro y b F
    unfold fs lc cin cout zin zout
    rw [F.c]
    cases b <;> simp
  have da : ∀ (y : P.State) (b : Bool), FaceData P y b →
      (fs P y b = cin P (p P (pj P y.2.1)) ∧ ld P y b = zin P (p P (pj P y.2.1))) ∨
        (fs P y b = cout P (p P (pj P y.2.1)) ∧ ld P y b = zout P (p P (pj P y.2.1))) := by
    intro y b F
    have e := F.sideK
    unfold cin cout zin zout
    rw [F.d]
    unfold ld
    split
    next c => rw [if_pos c] at e; exact Or.inr ⟨e, rfl⟩
    next c => rw [if_neg c] at e; exact Or.inl ⟨e, rfl⟩
  -- the joint `K` of `y'` has the edge `t'`; so has the joint `K` of `y`
  obtain ⟨u0, u1, u2, uz⟩ : ∃ q, p P (jK P y b) ≤ q ∧ q < p P (jK P y b + 1) ∧ zout P q = ld P y' b' := by
    obtain ⟨q, hq⟩ := dv
    have per : ∀ (w i : ℤ), p P (i + w * N P) = p P i + w * K P := by
      intro w i
      have pp : Function.Periodic (fun i => p P i - i / (N P:ℤ) * K P) (N P : ℤ) := fun x => by
        have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
        simp only [p_per]
        rw [show x + (N P:ℤ) = x + 1 * (N P:ℤ) by ring, Int.add_mul_ediv_right _ _ N0]; ring
      have N0 : (N P : ℤ) ≠ 0 := by have := N_pos P; omega
      have v := pp.int_mul w i
      simp only [Int.cast_id] at v
      rw [Int.add_mul_ediv_right _ _ N0, add_mul] at v
      omega
    have e : jK P y' b' = jK P y b + q * N P := by rw [mul_comm q]; omega
    have A := per q (jK P y b)
    have B := per q (jK P y b + 1)
    rw [← e] at A
    rw [show jK P y b + 1 + q * (N P:ℤ) = jK P y' b' + 1 by rw [e]; ring] at B
    refine ⟨t' - q * K P, by omega, by omega, ?_⟩
    have zp : Function.Periodic (zout P) (K P) := fun x => (zout_per P x).symm
    have := zp.sub_int_mul_eq (x := t') q
    simp only [Int.cast_id] at this
    rw [this, tz'']
  have mu0 : mid P u0 = mid P (p P (jK P y b)) := mid_joint P u1 u2
  have neK := joints_ne P h
  have neK' : ¬(N P : ℤ) ∣ jK P y b - jJ P y' b' := by
    intro c
    refine joints_ne P h' ?_
    have := dvd_add dv c
    rwa [show jK P y' b' - jK P y b + (jK P y b - jJ P y' b') = jK P y' b' - jJ P y' b' by ring] at this
  have mJ'K : mid P (p P (jJ P y' b')) = mid P (p P (jK P y b)) := mJJ.trans JK
  -- first: the two lower joints have the same edge on this face
  have lcd : lc P y b < ld P y b := F.lt
  have lcd' : lc P y' b' < ld P y' b' := F'.lt
  have J'below : lc P y' b' < ld P y b := by
    have := order_joints P mJ'K neK' r1' r2' u1 u2 r1' r2' t1 t2 (by rw [rz', uz]; exact lcd')
    rwa [rz', tz'] at this
  have Jbelow : lc P y b < ld P y' b' := by
    have := order_joints P JK neK r1 r2 t1 t2 r1 r2 u1 u2 (by rw [rz, tz']; exact lcd)
    rwa [rz, uz] at this
  have nb : ∀ (y : P.State) (b : Bool) (F : FaceData P y b) (A : P.IsAbove y) (q : ℤ),
      mid P q = S P (p P (pj P y.1)) + u (fs P y b) / 2 → lc P y b < zout P q → zout P q < ld P y b → False :=
    fun y b F A q mq l h => no_between P A F.c F.d (fs_hor P y b) mq (ca y b F) (da y b F) l h
  have face' : S P (p P (pj P y'.1)) + u (fs P y' b') / 2 = S P (p P (pj P y.1)) + u (fs P y b) / 2 := by
    rw [← F'.midK, mK, F.midK]
  have elc : lc P y b = lc P y' b' := by
    rcases lt_trichotomy (lc P y b) (lc P y' b') with c | c | c
    · exact (nb y b F h.above r' (mr'.trans F.midJ) (by rw [rz']; exact c) (by rw [rz']; exact J'below)).elim
    · exact c
    · refine (nb y' b' F' h'.above r ?_ (by rw [rz]; exact c) (by rw [rz]; exact Jbelow)).elim
      rw [mr, F.midJ, face']
  have eld : ld P y b = ld P y' b' := by
    rcases lt_trichotomy (ld P y b) (ld P y' b') with c | c | c
    · refine (nb y' b' F' h'.above t ?_ (by rw [tz', ← elc]; exact lcd) (by rw [tz']; exact c)).elim
      rw [mt, F.midK, face']
    · exact c
    · exact (nb y b F h.above u0 (mu0.trans F.midK) (by rw [uz, elc]; exact lcd') (by rw [uz]; exact c)).elim
  -- so the two pairs use the same two edges
  have e1 : cell P r = cell P r' := edge_unique P (mr.trans mr'.symm) (by rw [rz, rz', elc])
  have e2 : cell P t = cell P t' := edge_unique P (mt.trans mt'.symm) (by rw [tz', tz'', eld])
  -- the cells at an edge
  have cellsJ : ∀ (y : P.State) (b : Bool) (F : FaceData P y b) (r : ℤ), p P (jJ P y b) ≤ r →
      r < p P (jJ P y b + 1) → zout P r = lc P y b → cell P (if b then r else r + 1) = y.1 := by
    intro y b F r a c z
    cases b
    · simp only [Bool.false_eq_true, if_false]
      have J1 : jJ P y false + 1 = pj P y.1 := by unfold jJ; simp
      rw [J1] at c
      have last : r + 1 = p P (pj P y.1) := by
        by_contra ne
        obtain ⟨σ, hσ, up⟩ := levels P (jJ P y false)
        have := up r (p P (pj P y.1) - 1) a (by omega) (by rw [J1]; omega)
        have z' : zout P (p P (pj P y.1) - 1) = lc P y false := by
          rw [← zin_succ, sub_add_cancel]
          unfold zin lc; rw [F.c]; simp
        rw [z, z'] at this
        omega
      rw [last, F.c]
    · simp only [if_true]
      have J0 : jJ P y true = pj P y.1 := by unfold jJ; simp
      rw [J0] at a c
      have first : r = p P (pj P y.1) := by
        by_contra ne
        obtain ⟨σ, hσ, up⟩ := levels P (pj P y.1)
        have := up (p P (pj P y.1)) r le_rfl (by omega) c
        have z' : zout P (p P (pj P y.1)) = lc P y true := by
          unfold zout lc; rw [F.c]; simp
        rw [z, z'] at this
        rcases hσ with s | s <;> rw [s] at this <;> omega
      rw [first, F.c]
  have cellsK : ∀ (y : P.State) (b : Bool) (F : FaceData P y b) (r : ℤ), p P (jK P y b) ≤ r →
      r < p P (jK P y b + 1) → zout P r = ld P y b → cell P (if b = y.2.2 then r else r + 1) = y.2.1 := by
    intro y b F r a c z
    by_cases e : b = y.2.2
    swap
    · rw [if_neg e]
      have J1 : jK P y b + 1 = pj P y.2.1 := by unfold jK; rw [if_neg e]; simp
      rw [J1] at c
      have last : r + 1 = p P (pj P y.2.1) := by
        by_contra ne
        obtain ⟨σ, hσ, up⟩ := levels P (jK P y b)
        have := up r (p P (pj P y.2.1) - 1) a (by omega) (by rw [J1]; omega)
        have z' : zout P (p P (pj P y.2.1) - 1) = ld P y b := by
          rw [← zin_succ, sub_add_cancel]
          unfold zin ld; rw [F.d, if_neg e]
        rw [z, z'] at this
        omega
      rw [last, F.d]
    · rw [if_pos e]
      have J0 : jK P y b = pj P y.2.1 := by unfold jK; rw [if_pos e]
      rw [J0] at a c
      have first : r = p P (pj P y.2.1) := by
        by_contra ne
        obtain ⟨σ, hσ, up⟩ := levels P (pj P y.2.1)
        have := up (p P (pj P y.2.1)) r le_rfl (by omega) c
        have z' : zout P (p P (pj P y.2.1)) = ld P y b := by
          unfold zout ld; rw [F.d, if_pos e]
        rw [z, z'] at this
        rcases hσ with s | s <;> rw [s] at this <;> omega
      rw [first, F.d]
  have c1 := cellsJ y b F r r1 r2 rz
  have c2 := cellsJ y' b' F' r' r1' r2' rz'
  have d1 := cellsK y b F t t1 t2 tz'
  have d2 := cellsK y' b' F' t' t1' t2' tz''
  have nx : ∀ q q' : ℤ, cell P q = cell P q' → cell P (q+1) = cell P (q'+1) := fun q q' e => by
    rw [cell_succ, cell_succ, e]
  have sites : P.site y'.1 = P.site y'.2.1 := h'.above.1
  by_cases bb : b' = b
  · -- the same side of the face
    subst bb
    refine Or.inl ⟨?_, rfl⟩
    have yc : y'.1 = y.1 := by
      rw [← c1, ← c2]
      cases b'
      · exact nx _ _ e1.symm
      · exact e1.symm
    -- the two upper cells are over the same site
    have yd : y'.2.1 = y.2.1 := by
      by_contra ne
      have s : P.site y'.2.1 = P.site y.2.1 := by rw [← sites, yc]; exact h.above.1
      have dc := P.disjoint_columns _ _ ne s
      have i1 : P.lo y.2.1 ≤ ld P y b' ∧ ld P y b' ≤ P.hi y.2.1 := by
        unfold ld Polygon.lo Polygon.hi; split <;> omega
      have i2 : P.lo y'.2.1 ≤ ld P y' b' ∧ ld P y' b' ≤ P.hi y'.2.1 := by
        unfold ld Polygon.lo Polygon.hi; split <;> omega
      omega
    have ye : y'.2.2 = y.2.2 := by
      have g : ∀ (y : P.State) (b : Bool), Inc P y b → P.Good y := fun y b h => by
        refine ⟨h.above, ?_⟩
        have s := h.side
        cases b
        · exact Or.inr s
        · exact Or.inl s
      have a := g _ _ h
      have a' := g _ _ h'
      have : y' = (y.1, y.2.1, y'.2.2) := by rw [← yc, ← yd]
      rw [this] at a'
      exact P.orient_unique a' a
    exact Prod.ext yc (Prod.ext yd ye)
  · -- the two sides of the face
    have key : ∀ (y y' : P.State) (h : Inc P y true) (h' : Inc P y' false),
        (∀ q, cell P q = y.1 → cell P (q+1) = y'.1) →
        y'.2.1 = P.tstep y.2.2 y.2.1 → y' = P.shift y := by
      intro y y' h h' hc hd
      have yc : y'.1 = P.next y.1 := by
        obtain ⟨q, -, -, hq⟩ := cell_surj P y.1
        rw [← hc q hq, cell_succ, hq]
      have a : P.Good (P.shift y) := by
        have s : P.Ahead y := by simpa using h.side
        refine ⟨?_, Or.inr ((P.ahead_iff y).1 s)⟩
        unfold Polygon.IsAbove
        change P.Above (P.next y.1) (P.tstep y.2.2 y.2.1)
        rw [← yc, ← hd]; exact h'.above
      have a' : P.Good y' := ⟨h'.above, Or.inr (by simpa using h'.side)⟩
      have e : y' = ((P.shift y).1, (P.shift y).2.1, y'.2.2) := by
        change y' = (P.next y.1, P.tstep y.2.2 y.2.1, y'.2.2)
        rw [← yc, ← hd]
      have a'' : P.Good ((P.shift y).1, (P.shift y).2.1, y'.2.2) := e ▸ a'
      have o := P.orient_unique a'' (show P.Good ((P.shift y).1, (P.shift y).2.1, (P.shift y).2.2) from a)
      exact e.trans (by rw [o])
    have other : ∀ (y y' : P.State) (r r' t t' : ℤ), Inc P y true → Inc P y' false → cell P r = cell P r' →
        cell P t = cell P t' → cell P r = y.1 → cell P (r'+1) = y'.1 →
        cell P (if true = y.2.2 then t else t+1) = y.2.1 →
        cell P (if false = y'.2.2 then t' else t'+1) = y'.2.1 → y' = P.shift y := by
      intro y y' r r' t t' h h' e1 e2 c1 c2 d1 d2
      have yc : y'.1 = P.next y.1 := by rw [← c2, cell_succ, ← e1, c1]
      -- the upper cell of `y'` is not the upper cell of `y`, since the lower ones differ in site
      have ne : y'.2.1 ≠ y.2.1 := by
        intro e
        have s1 : P.site y'.1 = P.site y.1 := by
          rw [h'.above.1, e, ← h.above.1]
        rw [yc, P.site_next] at s1
        have nz : ∀ s : Step, s.val < 4 → hv s ≠ 0 := by decide
        exact nz _ (P.hor_fout y.1) (by rwa [add_eq_left] at s1)
      have yd : y'.2.1 = P.tstep y.2.2 y.2.1 := by
        cases ε : y.2.2
        · rw [ε] at d1
          simp only [Bool.true_eq_false, if_false] at d1
          cases ε' : y'.2.2
          · rw [ε'] at d2
            simp only [if_true] at d2
            rw [P.tstep_false, Equiv.eq_symm_apply, ← d2, ← d1, ← e2, cell_succ]
          · rw [ε'] at d2
            simp only [Bool.false_eq_true, if_false] at d2
            exact absurd (by rw [← d2, ← d1, cell_succ, cell_succ, e2]) ne
        · rw [ε] at d1
          simp only [if_true] at d1
          cases ε' : y'.2.2
          · rw [ε'] at d2
            simp only [if_true] at d2
            exact absurd (by rw [← d2, ← d1, e2]) ne
          · rw [ε'] at d2
            simp only [Bool.false_eq_true, if_false] at d2
            rw [P.tstep_true, ← d2, cell_succ, ← e2, d1]
      exact key y y' h h' (fun q hq => by
        rw [yc, cell_succ, hq]) yd
    cases b <;> cases b'
    · exact absurd rfl bb
    · refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
      exact other y' y r' r t' t h' h e1.symm e2.symm (by simpa using c2) (by simpa using c1)
        (by simpa using d2) (by simpa using d1)
    · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
      exact other y y' r r' t t' h h' e1 e2 (by simpa using c1) (by simpa using c2)
        (by simpa using d1) (by simpa using d2)
    · exact absurd rfl bb

/-! ### The order that a shared face asks for -/

theorem inc_good {y : P.State} {b : Bool} (h : Inc P y b) : P.Good y := by
  refine ⟨h.above, ?_⟩
  have s := h.side
  cases b
  · exact Or.inr s
  · exact Or.inl s

open Classical in
/-- the chain that contains a pair of neighbours with a common side, and the place of the pair in it -/
noncomputable def chainOf (y : P.State) : P.State × ℕ :=
  if h : ∃ q : P.State × ℕ, P.Start q.1 ∧ q.2 < P.size q.1 ∧ P.st q.1 q.2 = y then h.choose else (y, 0)

theorem chainOf_spec {y : P.State} (g : P.Good y) :
    P.Start (chainOf P y).1 ∧ (chainOf P y).2 < P.size (chainOf P y).1
      ∧ P.st (chainOf P y).1 (chainOf P y).2 = y := by
  have e : ∃ q : P.State × ℕ, P.Start q.1 ∧ q.2 < P.size q.1 ∧ P.st q.1 q.2 = y := by
    obtain ⟨s, k, a, h, e⟩ := P.exists_chain y g
    exact ⟨(s, k), a, h, e⟩
  unfold chainOf
  rw [dif_pos e]
  exact e.choose_spec

theorem chainOf_eq {x : P.State} {k : ℕ} (s : P.Start x) (h : k < P.size x) : chainOf P (P.st x k) = (x, k) := by
  have g : P.Good (P.st x k) := P.good_of_lt s h
  obtain ⟨a, b, c⟩ := chainOf_spec P g
  obtain ⟨u, v⟩ := P.chain_unique a s b h c
  exact Prod.ext u v

/-- the sign of `o K - o J` that the shared face asks for -/
noncomputable def req (m : ℤ) (y : P.State) (b : Bool) : ℤ :=
  lam P m (chainOf P y).1 ((chainOf P y).2 + if b then 1 else 0)
    * (if b then chi (P.fout y.1) else -chi (P.fin y.1))

theorem req_shift (m : ℤ) {y : P.State} (h : Inc P y true) (h' : Inc P (P.shift y) false) :
    req P m (P.shift y) false = req P m y true := by
  obtain ⟨s, lt, e⟩ := chainOf_spec P (inc_good P h)
  set x := (chainOf P y).1 with hx
  set k := (chainOf P y).2 with hk
  have link : P.Link (P.st x k) := by
    rw [e]; exact ⟨h.above, by simpa using h.side, h'.above⟩
  have lt' : k + 1 < P.size x := by
    by_contra c
    have : k = P.size x - 1 := by omega
    rw [this] at link
    exact P.end_not_link x link
  have e' : P.st x (k+1) = P.shift y := by
    rw [← e]; exact P.shift_succ x k
  have c := chainOf_eq P s lt'
  rw [e'] at c
  have side : chi (P.fin (P.shift y).1) = -chi (P.fout y.1) := by
    change chi (P.fin (P.next y.1)) = _
    rw [P.fin_next]
    exact chi_opp _ (P.hor_fout _)
  unfold req
  rw [c, ← hx, ← hk]
  simp only [Bool.false_eq_true, if_false, if_true, add_zero, side, neg_neg]

/-- **No two shared faces ask for different orders of the same joint.** -/
theorem req_unique (m : ℤ) {y y' : P.State} {b b' : Bool} (h : Inc P y b) (h' : Inc P y' b')
    (dv : (N P : ℤ) ∣ jK P y' b' - jK P y b) : req P m y' b' = req P m y b := by
  rcases inc_same P h h' dv with ⟨e, f⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩
  · rw [e, f]
  · subst e f g; exact req_shift P m h h'
  · subst e f g; exact (req_shift P m h' h).symm

open Classical in
/-- the sign of the offset of the joint `k` -/
noncomputable def sgnj (m : ℤ) (k : ℤ) : ℤ :=
  if h : ∃ q : P.State × Bool, Inc P q.1 q.2 ∧ (N P : ℤ) ∣ jK P q.1 q.2 - k
  then req P m h.choose.1 h.choose.2 else 1

theorem lam_cases (m : ℤ) (x : P.State) (t : ℕ) (s : P.Start x) : lam P m x t = 1 ∨ lam P m x t = -1 := by
  have two : ∀ a b c : Step, a.val < 4 → b.val < 4 → c.val < 4 → a ≠ b → a ≠ c → b ≠ c →
      (tz a b c).sign = 1 ∨ (tz a b c).sign = -1 := by
    intro a b c ha hb hc ab ac bc
    rcases tz_cases a b c ha hb hc ab ac bc with h | h <;> rw [h] <;> decide
  have hfi : ∀ d : P.Cell', (P.fi x.2.2 d).val < 4 := fun d => by
    unfold Polygon.fi; split
    · exact P.hor_fin d
    · exact P.hor_fout d
  have hfo : ∀ d : P.Cell', (P.fo x.2.2 d).val < 4 := fun d => by
    unfold Polygon.fo; split
    · exact P.hor_fout d
    · exact P.hor_fin d
  have opp : ∀ d : P.Cell', P.IsAbove (x.1, d, x.2.2) → P.fi x.2.2 d ≠ P.fo x.2.2 d := by
    intro d A
    have := (P.faces_ne A).1
    unfold Polygon.fi Polygon.fo
    cases x.2.2
    · simpa using Ne.symm this
    · simpa using this
  have c0 : ¬P.Behind x → g0 P x = 1 ∨ g0 P x = -1 := by
    intro nb
    have G := s.1
    have a : P.Ahead x := G.2.resolve_right nb
    refine two _ _ _ (P.hor_fin _) (P.hor_fout _) (hfi _) (P.faces_ne G.1).2 nb ?_
    intro e
    exact opp _ G.1 (e.symm.trans a)
  have c1 : ¬P.Ahead (lst P x) → g1 P x = 1 ∨ g1 P x = -1 := by
    intro na
    have G : P.Good (lst P x) := P.good_of_lt s (by have := P.size_pos x; omega)
    have ε : (lst P x).2.2 = x.2.2 := P.eps_st x _
    have b : P.Behind (lst P x) := G.2.resolve_left na
    unfold Polygon.Behind at b
    rw [ε] at b
    have na' : P.fout (lst P x).1 ≠ P.fo x.2.2 (lst P x).2.1 := by
      unfold Polygon.Ahead at na; rwa [ε] at na
    refine two _ _ _ (P.hor_fin _) (P.hor_fout _) (hfo _) (P.faces_ne G.1).2 ?_ na'
    intro e
    have ab : P.IsAbove (x.1, (lst P x).2.1, x.2.2) → False → False := fun _ h => h
    have := (P.faces_ne G.1).1
    refine absurd (b.symm.trans e) ?_
    unfold Polygon.fi Polygon.fo
    cases x.2.2
    · simpa using Ne.symm this
    · simpa using this
  have a0 : s0 P x = 1 ∨ s0 P x = -1 := by
    unfold s0
    split
    next h => exact c0 h
    next h =>
      split
      next h' => exact c1 h'
      next => exact Or.inl rfl
  have a1 : s1 P x = 1 ∨ s1 P x = -1 := by
    unfold s1; split
    next h => exact c1 h
    next => exact a0
  unfold lam; split
  · exact a0
  · exact a1

theorem req_cases (m : ℤ) {y : P.State} {b : Bool} (h : Inc P y b) : req P m y b = 1 ∨ req P m y b = -1 := by
  obtain ⟨s, -, -⟩ := chainOf_spec P (inc_good P h)
  have c : (if b then chi (P.fout y.1) else -chi (P.fin y.1)) = 1
      ∨ (if b then chi (P.fout y.1) else -chi (P.fin y.1)) = -1 := by
    split
    · exact chi_cases _
    · rcases chi_cases (P.fin y.1) with x | x <;> rw [x] <;> simp
  unfold req
  rcases lam_cases P m _ ((chainOf P y).2 + if b then 1 else 0) s with a | a <;> rcases c with c | c <;>
    rw [a, c] <;> simp

theorem sgnj_cases (m k : ℤ) : sgnj P m k = 1 ∨ sgnj P m k = -1 := by
  unfold sgnj; split
  next h => exact req_cases P m h.choose_spec.1
  next => exact Or.inl rfl

theorem sgnj_of (m : ℤ) {y : P.State} {b : Bool} (h : Inc P y b) {k : ℤ} (d : (N P : ℤ) ∣ jK P y b - k) :
    sgnj P m k = req P m y b := by
  have e : ∃ q : P.State × Bool, Inc P q.1 q.2 ∧ (N P : ℤ) ∣ jK P q.1 q.2 - k := ⟨(y, b), h, d⟩
  unfold sgnj
  rw [dif_pos e]
  refine req_unique P m h e.choose_spec.1 ?_
  have := dvd_sub e.choose_spec.2 d
  rwa [show jK P e.choose.1 e.choose.2 - k - (jK P y b - k) = jK P e.choose.1 e.choose.2 - jK P y b by ring] at this

theorem sgnj_eq (m : ℤ) {y : P.State} {b : Bool} (h : Inc P y b) : sgnj P m (jK P y b) = req P m y b :=
  sgnj_of P m h (by simp)

theorem sgnj_per (m k : ℤ) : sgnj P m (k + N P) = sgnj P m k := by
  have sh : ∀ a : ℤ, ((N P : ℤ) ∣ a - (k + N P)) ↔ (N P : ℤ) ∣ a - k := fun a => by
    rw [show a - (k + (N P:ℤ)) = a - k - N P by ring]
    exact dvd_sub_self_right
  by_cases h : ∃ q : P.State × Bool, Inc P q.1 q.2 ∧ (N P : ℤ) ∣ jK P q.1 q.2 - k
  · obtain ⟨⟨y, b⟩, i, d⟩ := h
    rw [sgnj_of P m i d, sgnj_of P m i ((sh _).2 d)]
  · have h' : ¬∃ q : P.State × Bool, Inc P q.1 q.2 ∧ (N P : ℤ) ∣ jK P q.1 q.2 - (k + N P) :=
      fun ⟨q, i, d⟩ => h ⟨q, i, (sh _).1 d⟩
    unfold sgnj
    rw [dif_neg h, dif_neg h']

/-! ### The offsets -/

/-- the number of joints on the face of the joint `j` that are below it -/
noncomputable def rnk (j : ℤ) : ℕ :=
  ((Finset.range (N P)).filter fun k : ℕ => mid P (p P k) = mid P (p P j) ∧ zout P (p P k) < zout P (p P j)).card

theorem rnk_le (j : ℤ) : rnk P j ≤ N P := by
  unfold rnk
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem rnk_per (j : ℤ) : rnk P (j + N P) = rnk P j := by
  have a : mid P (p P (j + N P)) = mid P (p P j) := mid_cell P (cell_p_per P j)
  have b : zout P (p P (j + N P)) = zout P (p P j) := zout_cell P (cell_p_per P j)
  unfold rnk; rw [a, b]

/-- a joint below another one on the same face has a smaller number -/
theorem rnk_lt {j k : ℤ} (m : mid P (p P j) = mid P (p P k)) (lt : zout P (p P j) < zout P (p P k))
    (ne : ¬(N P : ℤ) ∣ k - j) : rnk P j < rnk P k := by
  have N0 : (0:ℤ) < N P := by exact_mod_cast N_pos P
  set r := (j % (N P:ℤ)).toNat with hr
  have r0 := Int.emod_nonneg j N0.ne'
  have r1 := Int.emod_lt_of_pos j N0
  have rj : (N P : ℤ) ∣ (r:ℤ) - j := by
    refine ⟨-(j / (N P:ℤ)), ?_⟩
    have := Int.emod_add_mul_ediv j (N P)
    rw [hr, Int.toNat_of_nonneg r0, mul_neg]
    omega
  have c := cell_p_mod P rj
  have mr : mid P (p P r) = mid P (p P j) := mid_cell P c
  have zr : zout P (p P r) = zout P (p P j) := zout_cell P c
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun e => ?_⟩)
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1.trans m, hx.2.2.trans lt⟩
  · have mem : r ∈ (Finset.range (N P)).filter fun x : ℕ =>
        mid P (p P x) = mid P (p P k) ∧ zout P (p P x) < zout P (p P k) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, mr.trans m, zr ▸ lt⟩
    rw [← e, Finset.mem_filter] at mem
    rw [zr] at mem
    exact lt_irrefl _ mem.2.2

/-- joints of one face have different levels -/
theorem level_ne {j k : ℤ} (m : mid P (p P j) = mid P (p P k)) (ne : ¬(N P : ℤ) ∣ k - j) :
    zout P (p P j) ≠ zout P (p P k) := by
  intro e
  exact ne (p_cell P (edge_unique P m e))

/-- the unit of the offsets -/
noncomputable def U : ℝ := 1 / (200 * 3 ^ N P)

theorem U_pos : 0 < U P := by unfold U; positivity

/-- the offset of the joint `j`, with a free small part `t` -/
noncomputable def off (m : ℤ) (t : ℕ → ℝ) (j : ℤ) : ℝ :=
  (sgnj P m j : ℝ) * (U P * 3 ^ rnk P j + t ((j % (N P:ℤ)).toNat))

/-- the free parts are small -/
def Free (t : ℕ → ℝ) : Prop := ∀ r, 0 < t r ∧ t r < U P / 4

theorem off_abs (m : ℤ) {t : ℕ → ℝ} (f : Free P t) (j : ℤ) :
    |off P m t j| = U P * 3 ^ rnk P j + t ((j % (N P:ℤ)).toNat) := by
  have a := U_pos P
  have b := (f ((j % (N P:ℤ)).toNat)).1
  have p : 0 < U P * 3 ^ rnk P j + t ((j % (N P:ℤ)).toNat) := by positivity
  have one : |(sgnj P m j : ℝ)| = 1 := by
    rcases sgnj_cases P m j with h | h <;> rw [h] <;> simp
  unfold off
  rw [abs_mul, one, one_mul, abs_of_pos p]

theorem off_small (m : ℤ) {t : ℕ → ℝ} (f : Free P t) (j : ℤ) : |off P m t j| ≤ 1/100 := by
  rw [off_abs P m f]
  have a : (3:ℝ) ^ rnk P j ≤ 3 ^ N P := pow_le_pow_right₀ (by norm_num) (rnk_le P j)
  have b : U P * 3 ^ N P = 1/200 := by unfold U; field_simp
  have c : U P ≤ 1/200 := by
    rw [← b]
    exact le_mul_of_one_le_right (U_pos P).le (one_le_pow₀ (by norm_num))
  have d := mul_le_mul_of_nonneg_left a (U_pos P).le
  have e := (f ((j % (N P:ℤ)).toNat)).2
  linarith

theorem off_per (m : ℤ) (t : ℕ → ℝ) : Function.Periodic (off P m t) (N P : ℤ) := fun j => by
  unfold off
  rw [sgnj_per, rnk_per, Int.add_emod_right]

/-- the higher joint of a face has the larger offset -/
theorem off_lt (m : ℤ) {t : ℕ → ℝ} (f : Free P t) {j k : ℤ} (h : rnk P j < rnk P k) :
    |off P m t j| < |off P m t k| := by
  rw [off_abs P m f, off_abs P m f]
  have a : (3:ℝ) ^ (rnk P j + 1) ≤ 3 ^ rnk P k := pow_le_pow_right₀ (by norm_num) h
  have b := mul_le_mul_of_nonneg_left a (U_pos P).le
  rw [pow_succ] at b
  have c : U P ≤ U P * 3 ^ rnk P j := le_mul_of_one_le_right (U_pos P).le (one_le_pow₀ (by norm_num))
  have d := (f ((j % (N P:ℤ)).toNat)).2
  have e := (f ((k % (N P:ℤ)).toNat)).1
  have := U_pos P
  nlinarith

theorem off_sep (m : ℤ) {t : ℕ → ℝ} (f : Free P t) : Sepd P (off P m t) := by
  intro j k e
  have s := off_small P m f
  have mm : mid P (p P j) = mid P (p P k) := face_mid P (s j) (s k) e
  have ee : off P m t j = off P m t k := by
    unfold Fp at e
    rw [mm, ← tau_face P mm] at e
    have := add_left_cancel e
    have tne : tau (cout P (p P j)) ≠ 0 := fun h => by
      have := norm_tau (cout P (p P j))
      rw [h, norm_zero] at this; norm_num at this
    exact_mod_cast mul_right_cancel₀ tne this
  by_contra ne
  rcases lt_or_gt_of_ne (level_ne P mm ne) with h | h
  · have := off_lt P m f (rnk_lt P mm h ne)
    rw [ee] at this; exact lt_irrefl _ this
  · have ne' : ¬(N P : ℤ) ∣ j - k := fun x => ne (by rw [← neg_sub]; exact x.neg_right)
    have := off_lt P m f (rnk_lt P mm.symm h ne')
    rw [ee] at this; exact lt_irrefl _ this

/-- **The offsets of a shared face are in the order asked for.** -/
theorem off_order (m : ℤ) {t : ℕ → ℝ} (f : Free P t) {y : P.State} {b : Bool} (h : Inc P y b) :
    0 < (off P m t (jK P y b) - off P m t (jJ P y b)) * (req P m y b : ℝ) := by
  have F := face_data P h
  have ne := joints_ne P h
  have mm : mid P (p P (jJ P y b)) = mid P (p P (jK P y b)) := by rw [F.midJ, F.midK]
  obtain ⟨r, r1, r2, rz⟩ := F.edgeJ
  obtain ⟨t', t1, t2, tz'⟩ := F.edgeK
  have lv : zout P (p P (jJ P y b)) < zout P (p P (jK P y b)) :=
    order_joints P mm ne r1 r2 t1 t2 le_rfl (p_succ_lt P _) le_rfl (p_succ_lt P _)
      (by rw [rz, tz']; exact F.lt)
  have lt := off_lt P m f (rnk_lt P mm lv ne)
  have sK : (sgnj P m (jK P y b) : ℝ) = req P m y b := by rw [sgnj_eq P m h]
  have pos : 0 < |off P m t (jK P y b)| := lt_of_le_of_lt (abs_nonneg _) lt
  have val : off P m t (jK P y b) = (req P m y b : ℝ) * |off P m t (jK P y b)| := by
    rw [off_abs P m f]; unfold off; rw [sK]
  have one : (req P m y b : ℝ) * (req P m y b : ℝ) = 1 := by
    rcases req_cases P m h with x | x <;> rw [x] <;> norm_num
  have a := abs_le.1 (le_refl |off P m t (jJ P y b)|)
  have key : (off P m t (jK P y b) - off P m t (jJ P y b)) * (req P m y b : ℝ)
      = |off P m t (jK P y b)| - off P m t (jJ P y b) * (req P m y b : ℝ) := by
    conv_lhs => rw [val]
    linear_combination |off P m t (jK P y b)| * one
  have b' : off P m t (jJ P y b) * (req P m y b : ℝ) ≤ |off P m t (jJ P y b)| := by
    rcases req_cases P m h with x | x <;> rw [x] <;> push_cast
    · rw [mul_one]; exact le_abs_self _
    · rw [mul_neg, mul_one]; exact neg_le_abs _
  rw [key]; linarith

end Cut
end Lattice
