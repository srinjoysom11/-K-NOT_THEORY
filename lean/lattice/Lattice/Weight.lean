/- The integer weight of a window of 7 steps, exactly as `weight` in
`lattice_conjecture/corridors/check_corners.py`, and the weight of a window of 6 steps of
`arc_index/check_words.py`. All numbers are natural numbers so that the kernel evaluates them quickly.

Encodings. Seen along the view axis `A`, a step is `0` (vertical) or `1 + d`, where `d = 0,1,2,3` stands for
the horizontal directions e, n, w, s. Directions of pieces are in units of 1/4 half-turn, modulo 8. -/
import Lattice.Step

namespace Lattice

/-- the horizontal code of step `c` in view `A` -/
def hcode (A : Nat) (c : Step) : Nat :=
  if c.val / 2 = A then 0
  else if c.val / 2 = (A + 1) % 3 then (if c.val % 2 = 0 then 1 else 3)
  else (if c.val % 2 = 0 then 2 else 4)

/-- the direction of the sum of two horizontal steps (`ANG` in the Python code); `x`, `y` are nonzero codes,
not opposite -/
def ang (x y : Nat) : Nat :=
  if y = x then 2 * (x - 1)
  else if (y + 4 - x) % 4 = 1 then 2 * (x - 1) + 1
  else (2 * (x - 1) + 7) % 8

/-- the turn from direction `x` to direction `y`, modulo 8 -/
def turnMod (x y : Nat) : Nat := (y + 8 - x) % 8

/-- the absolute value of the turn -/
def turnAbs (x y : Nat) : Nat := if turnMod x y ≤ 4 then turnMod x y else 8 - turnMod x y

/-- `turn x y ∈ (0, t)`, where `t` is given modulo 8 -/
def sameSense (x y t : Nat) : Bool := turnMod x y == 0 || turnMod x y == t

/-- the code of the opposite step -/
def codeOpp (k : Nat) : Nat := if k = 0 then 0 else (k + 1) % 4 + 1

/-- payment `S` of a straight piece in a run of at least 3 edges, per side, in units 1/116 -/
def payS : Nat := 9
/-- payment `Z[m]` of a group `a, b^m, a` -/
def payZ (m : Nat) : Nat := if m = 1 then 11 else if m = 2 then 2 else 0
/-- payment of the end of a straight half-level piece -/
def payStraight : Nat := 5
/-- payment of the end of a bent half-level piece, straight piece two further on -/
def payBentS : Nat := 6
/-- payment of the end of a bent half-level piece otherwise -/
def payBent : Nat := 24

/-- the payments of the end of a half-level piece (`T`) in one reading direction `g0 .. g6`, `g3` vertical.
This is the body of the loop `for o in (1,-1)` of `weight`. -/
def payEnd (g0 g1 g2 g4 g5 g6 : Nat) : Nat :=
  let p := ang g2 g4
  if p % 2 = 0 then
    if g5 = 0 ∨ g5 = g4 ∨ g1 = 0 then 0
    else
      let t := turnMod p (ang g4 g5)
      if !sameSense (ang g1 g2) p t || (g6 != 0 && !sameSense (ang g4 g5) (ang g5 g6) t) then 0
      else payStraight
  else
    if g1 = 0 ∨ g1 ≠ g2 ∨ g5 = 0 then 0
    else
      let t := turnMod (ang g1 g2) p
      if !sameSense p (ang g4 g5) t || (g0 != 0 && !sameSense (ang g0 g1) (ang g1 g2) t) then 0
      else if g0 ≠ 0 ∧ g0 = g1 then payBentS else payBent

/-- the number of further steps equal to `h3` in the list, plus the first different one; used for `a, b^m, a` -/
def groupPay (h2 h3 h4 h5 h6 : Nat) : Nat :=
  if h4 ≠ h3 then (if h4 = h2 then 2 * payZ 1 else 0)
  else if h5 ≠ h3 then (if h5 = h2 then 2 * payZ 2 else 0)
  else if h6 ≠ h3 then (if h6 = h2 then 2 * payZ 3 else 0)
  else 0

/-- `F116`, the payments of one view, at the middle step `h3` -/
def payView (h0 h1 h2 h3 h4 h5 h6 : Nat) (same24 : Bool) : Nat :=
  if h3 ≠ 0 then
    (if h3 = h4 ∧ (h2 = h3 ∨ h5 = h4) then 2 * payS else 0) +
    (if h2 ≠ 0 ∧ h2 ≠ h3 then groupPay h2 h3 h4 h5 h6 else 0)
  else if h2 ≠ 0 ∧ h4 ≠ 0 then
    payEnd h0 h1 h2 h4 h5 h6 + payEnd (codeOpp h6) (codeOpp h5) (codeOpp h4) (codeOpp h2) (codeOpp h1) (codeOpp h0)
  else 0

/-- `T4`, four times the turning excess of one view, at the middle step. It is an integer because of the
branch `e2 ≠ e4`, which does not occur for allowed words. -/
def turnView (h1 h2 h3 h4 h5 : Nat) (same24 : Bool) : Int :=
  if h3 ≠ 0 then
    if h2 ≠ 0 ∧ h4 ≠ 0 then (turnAbs (ang h2 h3) (ang h3 h4) : Int)
    else if h2 = 0 ∧ h4 = 0 ∧ h1 ≠ 0 ∧ h5 ≠ 0 then
      let t := turnAbs (ang h1 h3) (ang h3 h5)
      if same24 then ((t - 2 : Nat) : Int) else (t : Int) - 2
    else 0
  else if h2 ≠ 0 ∧ h4 ≠ 0 then
    ((if h1 ≠ 0 then turnAbs (ang h1 h2) (ang h2 h4) - 1 else 0) +
     (if h5 ≠ 0 then turnAbs (ang h5 h4) (ang h2 h4) - 1 else 0) : Nat)
  else 0

section Window
variable (e0 e1 e2 e3 e4 e5 e6 : Step)

/-- four times the turning excess, over the three views -/
def T4 : Int :=
  turnView (hcode 0 e1) (hcode 0 e2) (hcode 0 e3) (hcode 0 e4) (hcode 0 e5) (e2 == e4) +
  turnView (hcode 1 e1) (hcode 1 e2) (hcode 1 e3) (hcode 1 e4) (hcode 1 e5) (e2 == e4) +
  turnView (hcode 2 e1) (hcode 2 e2) (hcode 2 e3) (hcode 2 e4) (hcode 2 e5) (e2 == e4)

/-- 116 times the payments, over the three views -/
def F116 : Nat :=
  payView (hcode 0 e0) (hcode 0 e1) (hcode 0 e2) (hcode 0 e3) (hcode 0 e4) (hcode 0 e5) (hcode 0 e6) (e2 == e4) +
  payView (hcode 1 e0) (hcode 1 e1) (hcode 1 e2) (hcode 1 e3) (hcode 1 e4) (hcode 1 e5) (hcode 1 e6) (e2 == e4) +
  payView (hcode 2 e0) (hcode 2 e1) (hcode 2 e2) (hcode 2 e3) (hcode 2 e4) (hcode 2 e5) (hcode 2 e6) (e2 == e4)

/-- 1 if the vertex after the middle step is a corner -/
def corner : Nat := if e3 = e4 then 0 else 1

/-- `weight` of `check_corners.py`: `29*T4 + F116 + 20*C - 50` -/
def weight : Int :=
  29 * T4 e1 e2 e3 e4 e5 + (F116 e0 e1 e2 e3 e4 e5 e6 : Int) + 20 * (corner e3 e4 : Int) - 50

end Window
end Lattice
