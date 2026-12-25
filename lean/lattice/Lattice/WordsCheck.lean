/- The finite computation of `arc_index/check_words.py` (Lemma `lem:words` of `arc_index_bound.tex`):
`12 T* + 5 C + 3 h* ≤ 25 L`. Six steps are three steps of a halved polygon.
`check a` covers all words of 6 steps that begin with `a`. -/
import Lattice.Local
import Lattice.WordsData

namespace Lattice.Words

/-- the component of a step of `ℤ³` along axis `A` -/
def comp (v : Int × Int × Int) (A : Nat) : Int :=
  match A % 3 with
  | 0 => v.1 | 1 => v.2.1 | _ => v.2.2

/-- the direction, in units of 1/4 half-turn, of a nonzero horizontal vector with coordinates `x, y` -/
def angle (x y : Int) : Nat :=
  if 0 < x then (if 0 < y then 1 else if y < 0 then 7 else 0)
  else if x < 0 then (if 0 < y then 3 else if y < 0 then 5 else 4)
  else (if 0 < y then 2 else 6)

/-- the absolute value of the turn -/
def turn (p q : Nat) : Nat := if (q + 8 - p) % 8 ≤ 4 then (q + 8 - p) % 8 else 8 - (q + 8 - p) % 8

/-- is the step seen as a point from direction `A`? -/
def isVert (s : Int × Int × Int) (A : Nat) : Bool := comp s (A + 1) == 0 && comp s (A + 2) == 0

def dirOf (s : Int × Int × Int) (A : Nat) : Nat := angle (comp s (A + 1)) (comp s (A + 2))

/-- `cost4` of `check_words.py`: four times the cost charged to the step `b` with neighbours `a, c` in view `A` -/
def cost4 (a b c : Int × Int × Int) (A : Nat) : Nat :=
  let ra := comp a A
  let rb := comp b A
  let rc := comp c A
  if !isVert b A then
    if isVert a A then 0 else max (ra + rb).natAbs (turn (dirOf a A) (dirOf b A))
  else if !isVert a A && !isVert c A then
    max (ra + 2 * rb + rc).natAbs (turn (dirOf a A) (dirOf c A))
  else
    let s : Int := if 0 < rb then 1 else if rb < 0 then -1 else 0
    (2 * (rb.natAbs : Int) + (if isVert a A then 0 else s * ra) + (if isVert c A then 0 else s * rc)).toNat

/-- `step_cost`: the sum over the three views -/
def stepCost (x0 x1 x2 x3 x4 x5 : Step) : Nat :=
  let a := x0.vec + x1.vec
  let b := x2.vec + x3.vec
  let c := x4.vec + x5.vec
  cost4 a b c 0 + cost4 a b c 1 + cost4 a b c 2

/-- 1 if the middle vertex is a corner -/
def corner (x2 x3 : Step) : Nat := if x2 = x3 then 0 else 1
/-- 1 if the middle vertex is a hook `c, a, a, -c` -/
def hook (x1 x2 x3 x4 : Step) : Nat := if x2 = x3 ∧ x1.opp = x4 then 1 else 0

/-- `12 τ + 5 [corner] + 3 [hook] - 25` -/
def weight (x0 x1 x2 x3 x4 x5 : Step) : Int :=
  3 * (stepCost x0 x1 x2 x3 x4 x5 : Int) + 5 * (corner x2 x3 : Int) + 3 * (hook x1 x2 x3 x4 : Int) - 25

def pot (a b c d e : Step) : Nat :=
  (chunks.getD (6 * a.val + b.val) 0 >>> (5 * ((c.val * 6 + d.val) * 6 + e.val))) % 32

def arc (a b c d e f : Step) : Bool :=
  decide ((pot a b c d e : Int) + weight a b c d e f ≤ (pot b c d e f : Int))

def check (a : Step) : Bool :=
  letters.all fun b => !(b != a.opp) || letters.all fun c => !(ok3 a b c) || letters.all fun d =>
    !(ok3 b c d && !closed4 a b c d) || letters.all fun e =>
    !(ok3 c d e && !closed4 b c d e) || letters.all fun f =>
    !(ok3 d e f && !closed4 c d e f && !closed6 a b c d e f) || arc a b c d e f

theorem of_guard {p q : Bool} (h : (!p || q) = true) (hp : p = true) : q = true := by
  subst hp; simpa using h

theorem sub {l w : List Step} (s : List Step) (t : List Step) (h : w = s ++ l ++ t) : l <:+: w := ⟨s, t, h.symm⟩

theorem arc_of_check {a b c d e f : Step} (h : check a = true) (E : Embedded [a, b, c, d, e, f]) :
    (pot a b c d e : Int) + weight a b c d e f ≤ (pot b c d e f : Int) := by
  have h1 := of_guard (List.all_eq_true.1 h b (mem_letters b)) (ok2_of E (sub [] [c, d, e, f] rfl))
  have h2 := of_guard (List.all_eq_true.1 h1 c (mem_letters c)) (ok3_of E (sub [] [d, e, f] rfl))
  have h3 := of_guard (List.all_eq_true.1 h2 d (mem_letters d)) (by
    rw [ok3_of E (sub [a] [e, f] rfl), closed4_of E (sub [] [e, f] rfl)]; rfl)
  have h4 := of_guard (List.all_eq_true.1 h3 e (mem_letters e)) (by
    rw [ok3_of E (sub [a, b] [f] rfl), closed4_of E (sub [a] [f] rfl)]; rfl)
  have h5 := of_guard (List.all_eq_true.1 h4 f (mem_letters f)) (by
    rw [ok3_of E (sub [a, b, c] [] rfl), closed4_of E (sub [a, b] [] rfl), closed6_of E (sub [] [] rfl)]; rfl)
  exact of_decide_eq_true h5

end Lattice.Words
