/- The unit squares are unknotted, and the two shortening moves (`lem:uturn` and the Empty-Box lemma):
`open_moves`. Then `flip_shortens`. -/
import Lattice.Cuts

open Ropelength Set

namespace Lattice
namespace Closed
variable {n : ℕ} [NeZero n] (C : Closed n)

theorem w_st (j : ZMod n) : C.w j = C.st j.val := by
  unfold st; rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem ext_st {C D : Closed n} (h : ∀ j : ℕ, j < n → C.st j = D.st j) : C = D :=
  Closed.ext fun j => by rw [C.w_st, D.w_st]; exact h _ (ZMod.val_lt j)

theorem shift_w (i : ℕ) (j : ZMod n) : (C.shift i).w j = C.w (i + j) := by
  rw [(C.shift i).w_st, shift_st, C.w_st]
  unfold st
  rw [Int.cast_add]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### Unit squares -/

/-- the boundary of the unit square with sides `a, b` -/
def quad (a b : Step) (h : a.axis ≠ b.axis) : Closed 4 where
  w := ![a, b, a.opp, b.opp]
  two_lt := by omega
  closes := by
    have : ∀ a b : Step, ∑ i : ZMod 4, ((![a, b, a.opp, b.opp] : Fin 4 → Step) i).vec = 0 := by decide +kernel
    exact this a b
  simple := by
    have : ∀ a b : Step, a.axis ≠ b.axis →
        Function.Injective (vertex (n := 4) ![a, b, a.opp, b.opp]) := by decide +kernel
    exact this a b h

theorem quad_rot (a b : Step) (h : a.axis ≠ b.axis) (h' : b.axis ≠ a.opp.axis) :
    (quad a b h).shift (1:ℕ) = quad b a.opp h' := by
  refine Closed.ext fun j => ?_
  rw [shift_w]
  have : ∀ a b : Step, ∀ j : ZMod 4, (![a, b, a.opp, b.opp] : Fin 4 → Step) ((1:ℕ) + j : ZMod 4)
      = (![b, a.opp, b.opp, a.opp.opp] : Fin 4 → Step) j := by decide +kernel
  exact this a b j

theorem quad_link_rot (a b : Step) (h : a.axis ≠ b.axis) (h' : b.axis ≠ a.opp.axis) :
    (quad a b h).link.Equiv (quad b a.opp h').link := by
  rw [← quad_rot a b h h']
  exact (quad a b h).link_shift _

/-- **Turning one side of a square:** `quad a b` and `quad c b` have the same knot type, when `c` is perpendicular
to both `a` and `b`. -/
theorem quad_hinge (IE : IsotopyExtensionThm) (a b c : Step) (ab : a.axis ≠ b.axis) (ca : c.axis ≠ a.axis)
    (cb : c.axis ≠ b.axis) : (quad a b ab).link.Equiv (quad c b cb).link := by
  have ab' : b.axis ≠ a.opp.axis := by rw [axis_opp]; exact ab.symm
  set X := quad b a.opp ab' with hX
  have Xst : X.st 0 = b ∧ X.st 1 = a.opp ∧ X.st 2 = b.opp ∧ X.st 3 = a.opp.opp := ⟨rfl, rfl, rfl, rfl⟩
  have free : ∀ a b c : Step, a.axis ≠ b.axis → c.axis ≠ a.axis → c.axis ≠ b.axis → ∀ j : ZMod 4,
      vertex (n := 4) ![b, a.opp, b.opp, a.opp.opp] j ≠ c.vec ∧
      vertex (n := 4) ![b, a.opp, b.opp, a.opp.opp] j ≠ c.vec + b.vec := by decide +kernel
  obtain ⟨Y, Yst, XY⟩ := X.face_grow IE c (by rw [Xst.1]; exact cb) (fun m => (free a b c ab ca cb _).1)
    (fun m => (free a b c ab ca cb _).2)
  have Y0 : Y.st 0 = c := by simpa using Yst 0 (by omega)
  have Y1 : Y.st 1 = b := by simpa [Xst.1] using Yst 1 (by omega)
  have Y2 : Y.st 2 = c.opp := by simpa using Yst 2 (by omega)
  have Y3 : Y.st 3 = a.opp := by
    have := Yst 3 (by omega)
    simpa [Xst.2.1] using this
  have Y4 : Y.st 4 = b.opp := by
    have := Yst 4 (by omega)
    simpa [Xst.2.2.1] using this
  have Y5 : Y.st 5 = a := by
    have := Yst 5 (by omega)
    simpa [Xst.2.2.2, Step.opp_opp] using this
  set Z := Y.shift (3:ℕ) with hZ
  have Zst : ∀ m : ℤ, Z.st m = Y.st (3 + m) := fun m => Y.shift_st 3 m
  have Z0 : Z.st 0 = a.opp := by rw [Zst]; exact Y3
  have Z1 : Z.st 1 = b.opp := by rw [Zst]; exact Y4
  have Z2 : Z.st 2 = a := by rw [Zst]; exact Y5
  have Z3 : Z.st 3 = c := by
    rw [Zst, show (3:ℤ) + 3 = 0 + (6:ℕ) by rfl, Y.st_per]; exact Y0
  have Z4 : Z.st 4 = b := by
    rw [Zst, show (3:ℤ) + 4 = 1 + (6:ℕ) by rfl, Y.st_per]; exact Y1
  have Z5 : Z.st 5 = c.opp := by
    rw [Zst, show (3:ℤ) + 5 = 2 + (6:ℕ) by rfl, Y.st_per]; exact Y2
  obtain ⟨W, Wst, ZW⟩ := Z.face_cut IE (by rw [Z0, Z1, axis_opp, axis_opp]; exact ab)
    (by rw [Z0, Z2, Step.opp_opp]) (by omega) 4 rfl
  have eq : W = (quad c b cb).shift (3:ℕ) := by
    refine ext_st fun j hj => ?_
    rw [Wst j hj, (quad c b cb).shift_st]
    interval_cases j
    · rw [if_pos rfl, Z1]; rfl
    · rw [if_neg (by omega)]; exact Z3
    · rw [if_neg (by omega)]; exact Z4
    · rw [if_neg (by omega)]; exact Z5
  refine (quad_link_rot a b ab ab').trans (XY.trans ((Y.link_shift (3:ℕ)).trans (ZW.trans ?_)))
  rw [eq]
  exact ((quad c b cb).link_shift _).symm

/-- **Every unit square of the lattice is unknotted.** -/
theorem quad_unknot (IE : IsotopyExtensionThm) (a b : Step) (h : a.axis ≠ b.axis) : IsUnknot (quad a b h).link := by
  let R : Step → Step → Prop := fun a b => ∀ h : a.axis ≠ b.axis, IsUnknot (quad a b h).link
  have hinge : ∀ a b c : Step, a.axis ≠ b.axis → c.axis ≠ a.axis → c.axis ≠ b.axis → R c b → R a b :=
    fun a b c ab ca cb r _ => (quad_hinge IE a b c ab ca cb).trans (r cb)
  have rot : ∀ a b : Step, a.axis ≠ b.axis → R a b → R b a.opp := fun a b ab r h' =>
    (quad_link_rot a b ab (by rw [axis_opp]; exact ab.symm)).symm.trans (r ab)
  have base : R 0 2 := fun h => by
    have : quad 0 2 h = Closed.square := Closed.ext (by
      have : ∀ j : ZMod 4, (![(0:Step), 2, Step.opp 0, Step.opp 2] : Fin 4 → Step) j
          = (![0, 2, 1, 3] : Fin 4 → Step) j := by decide +kernel
      exact this)
    rw [this]; exact Closed.square.link_poly.trans Closed.square.link_poly.symm
  -- the second side along `y`
  have h4 : ∀ a : Step, a.axis = 2 → R a 2 := fun a ha =>
    hinge a 2 0 (by rw [ha]; decide) (by rw [ha]; decide) (by decide) base
  have h0 : ∀ a : Step, a.axis = 0 → R a 2 := fun a ha =>
    hinge a 2 4 (by rw [ha]; decide) (by rw [ha]; decide) (by decide) (h4 4 (by decide))
  have axes : ∀ a : Step, a.axis ≠ 1 → a.axis = 0 ∨ a.axis = 2 := by decide
  have one : ∀ a : Step, a.axis ≠ 1 → R a 2 := fun a ha => (axes a ha).elim (h0 a) (h4 a)
  have two : ∀ a : Step, a.axis ≠ 1 → R 2 a := fun a ha => by
    have ha' : a.opp.axis ≠ 1 := by rwa [axis_opp]
    have := rot a.opp 2 (by rw [show Step.axis 2 = 1 by decide]; exact ha') (one _ ha')
    rwa [Step.opp_opp] at this
  have three : ∀ a : Step, a.axis ≠ 1 → R a 3 := fun a ha => by
    have := rot 2 a (by rw [show Step.axis 2 = 1 by decide]; exact ha.symm) (two a ha)
    rwa [show Step.opp 2 = 3 by decide] at this
  have four : ∀ a : Step, a.axis ≠ 1 → R 3 a := fun a ha => by
    have ha' : a.opp.axis ≠ 1 := by rwa [axis_opp]
    have := rot a.opp 3 (by rw [show Step.axis 3 = 1 by decide]; exact ha') (three _ ha')
    rwa [Step.opp_opp] at this
  have ys : ∀ a : Step, a.axis = 1 → a = 2 ∨ a = 3 := by decide
  by_cases bb : b.axis = 1
  · have aa : a.axis ≠ 1 := fun e => h (e.trans bb.symm)
    rcases ys b bb with e | e <;> subst e
    exacts [one a aa h, three a aa h]
  by_cases aa : a.axis = 1
  · rcases ys a aa with e | e <;> subst e
    exacts [two b bb h, four b bb h]
  exact hinge a b 2 h (fun e => aa e.symm) (fun e => bb e.symm) (two b bb) h

/-- a polygon of length four is unknotted -/
theorem unknot_four (IE : IsotopyExtensionThm) (C : Closed 4) : IsUnknot C.link := by
  have key : ∀ a b c d : Step, a.vec + b.vec + c.vec + d.vec = 0 → b ≠ a.opp → c ≠ b.opp → d ≠ c.opp →
      a.axis ≠ b.axis ∧ c = a.opp ∧ d = b.opp := by decide +kernel
  have sum : (C.st 0).vec + (C.st 1).vec + (C.st 2).vec + (C.st 3).vec = 0 := by
    have s0 := C.U_succ 0
    have s1 := C.U_succ 1
    have s2 := C.U_succ 2
    have s3 := C.U_succ 3
    have p := C.U_per 0
    rw [zero_add, C.U_zero] at s0 p
    rw [s0, show (1:ℤ)+1 = 2 by rfl] at s1
    rw [s1, show (2:ℤ)+1 = 3 by rfl] at s2
    rw [s2, show (3:ℤ)+1 = ((4:ℕ):ℤ) by rfl, p] at s3
    rw [zero_add] at s3
    exact s3.symm
  obtain ⟨ab, c, d⟩ := key _ _ _ _ sum (C.no_back 0) (C.no_back 1) (C.no_back 2)
  have : C = quad (C.st 0) (C.st 1) ab := by
    refine ext_st fun j hj => ?_
    interval_cases j
    exacts [rfl, rfl, c, d]
  rw [this]; exact quad_unknot IE _ _ _

/-! ### The shortening moves -/

/-- the polygon contains `a,b,-a` -/
def HasUTurn (w : ZMod n → Step) : Prop := ∃ i, w (i+2) = (w i).opp
/-- the polygon contains `a,b,c,-a,-b` along three different axes -/
def HasBox (w : ZMod n → Step) : Prop := ∃ i, (w i).axis ≠ (w (i+1)).axis ∧ (w (i+2)).axis ≠ (w i).axis ∧
  (w (i+2)).axis ≠ (w (i+1)).axis ∧ w (i+3) = (w i).opp ∧ w (i+4) = (w (i+1)).opp

/-- there is a polygon of the same type with fewer edges -/
def Shorter (C : Closed n) : Prop := ∃ (m : ℕ) (_ : NeZero m), m < n ∧ ∃ C' : Closed m, C.link.Equiv C'.link

theorem shift_val (i : ZMod n) (j : ℕ) : (C.shift (i.val:ℕ)).st j = C.w (i + j) := by
  rw [shift_st]; unfold st
  rw [Int.cast_add]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem shorter_of_uturn (IE : IsotopyExtensionThm) (nt : ¬IsUnknot C.link) (h : HasUTurn C.w) : Shorter C := by
  obtain ⟨i, h⟩ := h
  have four := C.four_le
  have big : 4 < n := by
    rcases lt_or_eq_of_le four with h | h
    · exact h
    · subst h; exact absurd (unknot_four IE C) nt
  set D := C.shift (i.val:ℕ) with hD
  have D2 : D.st 2 = (D.st 0).opp := by
    have a : D.st 0 = C.w i := by
      have := C.shift_val i 0; rw [show ((0:ℕ):ZMod n) = 0 from Nat.cast_zero, add_zero] at this; exact this
    have b : D.st 2 = C.w (i+2) := C.shift_val i 2
    rw [a, b]; exact h
  have turn : ∀ a b : Step, b ≠ a.opp → a.opp ≠ b.opp → a.axis ≠ b.axis := by decide
  have D01 : (D.st 0).axis ≠ (D.st 1).axis := by
    refine turn _ _ (D.no_back 0) ?_
    have := D.no_back 1
    rwa [show (1:ℤ)+1 = 2 by rfl, D2] at this
  have : NeZero (n-2) := ⟨by omega⟩
  obtain ⟨E, -, e⟩ := D.face_cut IE D01 D2 big (n-2) (by omega)
  exact ⟨n-2, this, by omega, E, (C.link_shift _).trans e⟩

theorem shorter_of_box (IE : IsotopyExtensionThm) (nt : ¬IsUnknot C.link) (h : HasBox C.w) : Shorter C := by
  obtain ⟨i, ab, ca, cb, h3, h4⟩ := h
  have four := C.four_le
  have big : 4 < n := by
    rcases lt_or_eq_of_le four with h | h
    · exact h
    · subst h; exact absurd (unknot_four IE C) nt
  set D := C.shift (i.val:ℕ) with hD
  have Dv : ∀ j : ℕ, D.st j = C.w (i + j) := C.shift_val i
  have e0 : D.st 0 = C.w i := by simpa using Dv 0
  have e1 : D.st 1 = C.w (i+1) := by simpa using Dv 1
  have e2 : D.st 2 = C.w (i+2) := by simpa using Dv 2
  have e3 : D.st 3 = C.w (i+3) := by simpa using Dv 3
  have e4 : D.st 4 = C.w (i+4) := by simpa using Dv 4
  have d01 : (D.st 0).axis ≠ (D.st 1).axis := by rw [e0, e1]; exact ab
  have d02 : (D.st 0).axis ≠ (D.st 2).axis := by rw [e0, e2]; exact ca.symm
  have d12 : (D.st 1).axis ≠ (D.st 2).axis := by rw [e1, e2]; exact cb.symm
  have d3 : D.st 3 = (D.st 0).opp := by rw [e3, e0]; exact h3
  have d4 : D.st 4 = (D.st 1).opp := by rw [e4, e1]; exact h4
  have CD : C.link.Equiv D.link := C.link_shift _
  have U5 : D.U 5 = (D.st 2).vec := by
    have o1 : ∀ a b c : Step, a.vec + b.vec + c.vec + a.opp.vec = b.vec + c.vec := by decide
    have o2 : ∀ b c : Step, b.vec + c.vec + b.opp.vec = c.vec := by decide
    have s3 := D.U_succ 2
    have s4 := D.U_succ 3
    have s5 := D.U_succ 4
    rw [D.U_two, show (2:ℤ)+1 = 3 by rfl] at s3
    rw [s3, d3, o1, show (3:ℤ)+1 = 4 by rfl] at s4
    rwa [s4, d4, o2] at s5
  have n5 : n ≠ 5 := fun c => by
    have p := D.U_per 0
    rw [zero_add, D.U_zero, show (n:ℤ) = 5 by exact_mod_cast c, U5] at p
    exact vec_ne_zero _ p
  rcases lt_or_ge 6 n with big6 | small
  · have : NeZero (n-4) := ⟨by omega⟩
    obtain ⟨E, -, e⟩ := D.box_cut IE d01 d02 d12 d3 d4 big6 (n-4) (by omega)
    exact ⟨n-4, this, by omega, E, CD.trans e⟩
  -- a hexagon: flip one corner, then it has three sides of a square
  exfalso
  have n6 : n = 6 := by omega
  subst n6
  have d5 : D.st 5 = (D.st 2).opp := by
    have s := D.U_succ 5
    have p := D.U_per 0
    rw [zero_add, D.U_zero] at p
    rw [U5, show (5:ℤ)+1 = ((6:ℕ):ℤ) by rfl, p] at s
    have o : ∀ a b : Step, (0 : Int × Int × Int) = a.vec + b.vec → b = a.opp := by decide
    exact o _ _ s
  have U3 : D.U 3 = (D.st 0).vec + (D.st 1).vec + (D.st 2).vec := by
    have s := D.U_succ 2
    rwa [D.U_two] at s
  have U4 : D.U 4 = (D.st 1).vec + (D.st 2).vec := by
    have o1 : ∀ a b c : Step, a.vec + b.vec + c.vec + a.opp.vec = b.vec + c.vec := by decide
    have s := D.U_succ 3
    rwa [U3, d3, o1] at s
  have free : ∀ m, D.U m ≠ (D.st 1).vec := fun m => by
    have key : ∀ a b c : Step, a.axis ≠ b.axis → a.axis ≠ c.axis → b.axis ≠ c.axis →
        (0 : Int × Int × Int) ≠ b.vec ∧ a.vec ≠ b.vec ∧ a.vec + b.vec ≠ b.vec ∧ a.vec + b.vec + c.vec ≠ b.vec ∧
        b.vec + c.vec ≠ b.vec ∧ c.vec ≠ b.vec := by decide +kernel
    obtain ⟨k0, k1, k2, k3, k4, k5⟩ := key _ _ _ d01 d02 d12
    have r0 := Int.emod_nonneg m (show (6:ℤ) ≠ 0 by omega)
    have r1 := Int.emod_lt_of_pos m (show (0:ℤ) < 6 by omega)
    rw [← D.U_emod]
    have : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
    change D.U (m % 6) ≠ _
    rcases this with c | c | c | c | c | c <;> rw [c]
    · rwa [D.U_zero]
    · rwa [D.U_one]
    · rwa [D.U_two]
    · rwa [U3]
    · rwa [U4]
    · rwa [U5]
  obtain ⟨F, Fst, -, DF⟩ := D.face_flip IE d01 free
  set G := F.shift (1:ℕ) with hG
  have Gst : ∀ m : ℤ, G.st m = F.st (1 + m) := fun m => F.shift_st 1 m
  have G0 : G.st 0 = D.st 0 := by
    rw [Gst, Fst, show (1 + 0 : ℤ) % (6:ℕ) = 1 by rfl, if_neg one_ne_zero, if_pos rfl]
  have G1 : G.st 1 = D.st 2 := by
    rw [Gst, Fst, show (1 + 1 : ℤ) % (6:ℕ) = 2 by rfl, if_neg two_ne_zero, if_neg (by omega)]
    rfl
  have G2 : G.st 2 = (D.st 0).opp := by
    rw [Gst, Fst, show (1 + 2 : ℤ) % (6:ℕ) = 3 by rfl, if_neg (by omega), if_neg (by omega),
      show (1 + 2 : ℤ) = 3 by rfl, d3]
  obtain ⟨E, -, GE⟩ := G.face_cut IE (by rw [G0, G1]; exact d02) (by rw [G2, G0]) (by omega) 4 rfl
  exact nt (CD.trans (DF.trans ((F.link_shift (1:ℕ)).trans (GE.trans (unknot_four IE E)))))

end Closed

/-- **The two shortening moves** (`lem:uturn` and the Empty-Box lemma). A nontrivial polygon with a word
`a,b,-a`, or `a,b,c,-a,-b` along three axes, has a shorter polygon of the same type. -/
def OpenMoves : Prop :=
  IsotopyExtensionThm → ∀ (n : ℕ) [NeZero n] (C : Closed n), ¬IsUnknot C.link →
    ((∃ i, C.w (i+2) = (C.w i).opp) ∨ (∃ i, (C.w i).axis ≠ (C.w (i+1)).axis ∧ (C.w (i+2)).axis ≠ (C.w i).axis ∧
      (C.w (i+2)).axis ≠ (C.w (i+1)).axis ∧ C.w (i+3) = (C.w i).opp ∧ C.w (i+4) = (C.w (i+1)).opp)) →
    ∃ (m : ℕ) (_ : NeZero m), m < n ∧ ∃ C' : Closed m, C.link.Equiv C'.link

theorem open_moves : OpenMoves := fun IE _ _ C nt h =>
  h.elim (C.shorter_of_uturn IE nt) (C.shorter_of_box IE nt)

namespace Closed
variable {n : ℕ} [NeZero n] (C : Closed n)

/-- **A flip that opens a shortening.** `C'` has the steps of `C` with the two steps of one corner exchanged, and
the fourth corner of that square is not a vertex of `C`. If `C'` contains `a,b,-a` or a box word, then there is a
polygon of the type of `C` with fewer edges. -/
theorem flip_shortens (IE : IsotopyExtensionThm) (nt : ¬IsUnknot C.link) (i : ZMod n)
    (turn : (C.w i).axis ≠ (C.w (i+1)).axis) (free : ∀ j, vertex C.w j ≠ vertex C.w i + (C.w (i+1)).vec)
    (C' : Closed n) (flipped : ∀ j, C'.w j = if j = i then C.w (i+1) else if j = i+1 then C.w i else C.w j)
    (h : HasUTurn C'.w ∨ HasBox C'.w) : Shorter C := by
  have four := C.four_le
  set D := C.shift (i.val:ℕ) with hD
  have Dv : ∀ j : ℕ, D.st j = C.w (i + j) := C.shift_val i
  have e0 : D.st 0 = C.w i := by simpa using Dv 0
  have e1 : D.st 1 = C.w (i+1) := by simpa using Dv 1
  have Ui : ∀ m : ℤ, C.U (i.val + m) = vertex C.w (i + m) := fun m => by
    unfold U; rw [Int.cast_add]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have U0 : C.U i.val = vertex C.w i := by simpa using Ui 0
  have free' : ∀ m, D.U m ≠ (D.st 1).vec := fun m c => by
    rw [hD, shift_U] at c
    rw [← hD, e1, Ui, U0] at c
    refine free (i + m) ?_
    rw [← c]; abel
  obtain ⟨F, Fst, -, DF⟩ := D.face_flip IE (by rw [e0, e1]; exact turn) free'
  -- the flipped polygon is `C'`, started at `i`
  have eq : F = C'.shift (i.val:ℕ) := by
    refine ext_st fun j hj => ?_
    rw [Fst, C'.shift_val i j, flipped]
    have jm : (j:ℤ) % (n:ℤ) = j := Int.emod_eq_of_lt (by omega) (by omega)
    have one : ((1:ℕ):ZMod n) = 1 := Nat.cast_one
    have cast0 : i + (j:ZMod n) = i ↔ j = 0 := by
      rw [add_eq_left, ZMod.natCast_eq_zero_iff]
      exact ⟨fun d => Nat.eq_zero_of_dvd_of_lt d hj, fun h => h ▸ dvd_zero _⟩
    have cast1 : i + (j:ZMod n) = i + 1 ↔ j = 1 := by
      rw [add_right_inj, ← one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj,
        Nat.mod_eq_of_lt (show 1 < n by omega)]
    simp only [jm, cast0, cast1, Nat.cast_eq_zero, Nat.cast_eq_one, e0, e1, Dv]
  have CF : C.link.Equiv C'.link := by
    refine (C.link_shift (i.val:ℕ)).trans (DF.trans ?_)
    rw [eq]
    exact (C'.link_shift _).symm
  have nt' : ¬IsUnknot C'.link := fun u => nt (CF.trans u)
  obtain ⟨m, _, lt, E, e⟩ := h.elim (C'.shorter_of_uturn IE nt') (C'.shorter_of_box IE nt')
  exact ⟨m, inferInstance, lt, E, CF.trans e⟩

end Closed
end Lattice
