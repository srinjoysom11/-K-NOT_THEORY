import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.Nodup
/- Unit steps of the cubic lattice and the local conditions on words.
This file is the common base of the two finite computations. -/

namespace Lattice

/-- A unit step of `ℤ³`, in the order of `check_corners.py`: `0..5` are `+x, -x, +y, -y, +z, -z` (e w n s u d). -/
abbrev Step := Fin 6

namespace Step

/-- the opposite step (`c ^ 1` in the Python code) -/
def opp (c : Step) : Step := if c.val % 2 = 0 then c + 1 else c - 1

/-- the axis of a step: `0, 1, 2` for `x, y, z` -/
def axis (c : Step) : Nat := c.val / 2

/-- the step as a vector of `ℤ³` -/
def vec : Step → Int × Int × Int
  | 0 => (1, 0, 0) | 1 => (-1, 0, 0) | 2 => (0, 1, 0) | 3 => (0, -1, 0) | 4 => (0, 0, 1) | 5 => (0, 0, -1)

theorem opp_opp : ∀ c : Step, c.opp.opp = c := by decide

/-- sanity check: the opposite step is the negative vector -/
theorem vec_opp : ∀ c : Step, c.opp.vec = (-c.vec.1, -c.vec.2.1, -c.vec.2.2) := by decide

end Step

/-- the points visited by a walk that starts at `p` -/
def positions : Int × Int × Int → List Step → List (Int × Int × Int)
  | p, [] => [p]
  | p, c :: w => p :: positions (p + c.vec) w

/-- no step is followed at once by its opposite -/
def NoBacktrack (w : List Step) : Prop := ∀ a : Step, ¬[a, a.opp] <:+: w

/-- no `a, b, -a` -/
def NoUTurn (w : List Step) : Prop := ∀ a b : Step, ¬[a, b, a.opp] <:+: w

/-- no `a, b, c, -a, -b` with `a, b, c` along three different axes (the Empty-Box word) -/
def NoBox (w : List Step) : Prop :=
  ∀ a b c : Step, a.axis ≠ b.axis → c.axis ≠ a.axis → c.axis ≠ b.axis → ¬[a, b, c, a.opp, b.opp] <:+: w

/-- no point is visited twice -/
def SelfAvoiding (w : List Step) : Prop := (positions (0, 0, 0) w).Nodup

/-- the words of `check_words.py` -/
structure Embedded (w : List Step) : Prop where
  back : NoBacktrack w
  uturn : NoUTurn w
  self : SelfAvoiding w

/-- the words of `check_corners.py` (`allowed`) -/
structure Allowed (w : List Step) : Prop extends Embedded w where
  box : NoBox w

end Lattice
