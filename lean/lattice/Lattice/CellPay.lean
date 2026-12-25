/- Section 2 of `lattice_conjecture/11_CELL_PAYMENTS_34_9.md`: the payment of a cell, and the weight of a window
of 7 steps as in Part B of `lattice_conjecture/corridors/check_cells.py`.

`payAbove` is the definition (the table of the text and its symmetries). `fast4`, `fast5` are the same numbers
read from one big numeral, for the kernel; `CellPayEq.lean` proves that they agree. -/
import Lattice.Weight
import Lattice.CellsData

namespace Lattice.Cells

/-- the table of Section 2: payment to the strand above, unit 1/120. Letters: `0..5` = e w n s u d.
A word of 4 letters is an `H` cell (two edges before and two after the vertex), a word of 5 letters is a `T` cell
(two edges before and two after the vertical edge). -/
def table : List (List Step × Nat) :=
  [([0,0,0,0], 10),           -- ee.ee
   ([0,2,0,2], 9),            -- en.en
   ([0,2,0,5], 9),            -- en.ed
   ([0,2,0,4], 9),            -- en.eu
   ([0,2,0,2], 9),            -- en.en
   ([0,0,2,0], 9),            -- ee.ne
   ([0,0,4,2,2], 9),          -- ee.u.nn
   ([0,0,0,5], 6),            -- ee.ed
   ([0,0,0,4], 6),            -- ee.eu
   ([0,0,0,2], 6),            -- ee.en
   ([0,2,2,0], 4),            -- en.ne
   ([0,0,2,5], 2),            -- ee.nd
   ([0,0,2,4], 2),            -- ee.nu
   ([0,0,2,2], 2)]            -- ee.nn

/-- a quarter turn of the horizontal plane: e -> n -> w -> s -> e -/
def quarter (c : Step) : Step :=
  match c.val with
  | 0 => 2 | 2 => 1 | 1 => 3 | 3 => 0 | 4 => 4 | _ => 5

/-- the reflection of the horizontal plane that exchanges n and s -/
def flipNS (c : Step) : Step :=
  match c.val with
  | 2 => 3 | 3 => 2 | _ => c

/-- the eight symmetries of the horizontal plane -/
def planar : List (Step → Step) :=
  [id, quarter, quarter ∘ quarter, quarter ∘ quarter ∘ quarter,
   flipNS, quarter ∘ flipNS, quarter ∘ quarter ∘ flipNS, quarter ∘ quarter ∘ quarter ∘ flipNS]

/-- reversing the direction of travel -/
def reverseWord (w : List Step) : List Step := w.reverse.map Step.opp

/-- all words that the text identifies with `w` -/
def variants (w : List Step) : List (List Step) :=
  planar.map (fun m => w.map m) ++ planar.map (fun m => reverseWord (w.map m))

/-- a word as a number in base 6 -/
def idx (w : List Step) : Nat := w.foldl (fun n c => n * 6 + c.val) 0

/-- the table and its symmetries for words of `k` letters, written into one number with 4 bits for each word.
Equal entries are combined by bitwise or; `pay_of_table` shows that no two different entries meet. -/
def built (k : Nat) : Nat :=
  table.foldl (fun acc e =>
    if e.1.length = k then (variants e.1).foldl (fun acc w => acc ||| (e.2 <<< (4 * idx w))) acc else acc) 0

theorem built4 : built 4 = table4 := by decide +kernel
theorem built5 : built 5 = table5 := by decide +kernel

/-- the payment of a cell to the strand above it, for a word of 4 letters (`H` cell) or 5 letters (`T` cell) -/
def payAbove (w : List Step) : Nat := (built w.length >>> (4 * idx w)) % 16

/-- every word that the text identifies with an entry of the table pays the value of that entry -/
theorem pay_of_table : ∀ e ∈ table, ∀ w ∈ variants e.1, payAbove w = e.2 := by
  have key : ∀ e ∈ table, ∀ w ∈ variants e.1,
      ((if w.length = 4 then table4 else table5) >>> (4 * idx w)) % 16 = e.2 ∧ (w.length = 4 ∨ w.length = 5) := by
    decide +kernel
  intro e he w hw
  obtain ⟨h, l | l⟩ := key e he w hw
  · rw [payAbove, l, built4]; rwa [if_pos l] at h
  · rw [payAbove, l, built5]; rw [if_neg (by omega)] at h; exact h

/-- exchange u and d -/
def mir (c : Step) : Step :=
  match c.val with
  | 4 => 5 | 5 => 4 | _ => c

/-- the payment to the strand below -/
def payBelow (w : List Step) : Nat := payAbove (w.map mir)

def fast4 (a b c d : Step) : Nat := (table4 >>> (4 * (((a.val * 6 + b.val) * 6 + c.val) * 6 + d.val))) % 16

def fast5 (a b c d e : Step) : Nat :=
  (table5 >>> (4 * ((((a.val * 6 + b.val) * 6 + c.val) * 6 + d.val) * 6 + e.val))) % 16

theorem idx4 (a b c d : Step) : idx [a, b, c, d] = ((a.val * 6 + b.val) * 6 + c.val) * 6 + d.val := by
  simp [idx]
theorem idx5 (a b c d e : Step) :
    idx [a, b, c, d, e] = (((a.val * 6 + b.val) * 6 + c.val) * 6 + d.val) * 6 + e.val := by simp [idx]

theorem fast4_eq (a b c d : Step) : fast4 a b c d = payAbove [a, b, c, d] := by
  simp only [fast4, payAbove, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, built4, idx4]

theorem fast5_eq (a b c d e : Step) : fast5 a b c d e = payAbove [a, b, c, d, e] := by
  simp only [fast5, payAbove, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, built5, idx5]

/-- the axis of the view becomes the vertical axis (`ROT` in the Python code) -/
def rot (A : Nat) (c : Step) : Step :=
  match A with
  | 0 => (c + 4)
  | 1 => (c + 2)
  | _ => c

/-- the two payments of the middle cell of a window, seen along the vertical axis. `v3` is the middle step. -/
def cellPayView (v1 v2 v3 v4 v5 : Step) : Nat :=
  if v3.val < 4 ∧ v4.val < 4 then
    fast4 v2 v3 v4 v5 + fast4 (mir v2) (mir v3) (mir v4) (mir v5)
  else if 3 < v3.val ∧ v2.val < 4 ∧ v4.val < 4 then
    fast5 v1 v2 v3 v4 v5 + fast5 (mir v1) (mir v2) (mir v3) (mir v4) (mir v5)
  else 0

/-- 120 times the payments, over the three views -/
def F120 (e1 e2 e3 e4 e5 : Step) : Nat :=
  cellPayView (rot 0 e1) (rot 0 e2) (rot 0 e3) (rot 0 e4) (rot 0 e5) +
  cellPayView (rot 1 e1) (rot 1 e2) (rot 1 e3) (rot 1 e4) (rot 1 e5) +
  cellPayView e1 e2 e3 e4 e5

/-- `weight` of `check_cells.py`: `30*T4 + F120 + 8*C - 40` -/
def weight (e1 e2 e3 e4 e5 : Step) : Int :=
  30 * Lattice.T4 e1 e2 e3 e4 e5 + (F120 e1 e2 e3 e4 e5 : Int) + 8 * (Lattice.corner e3 e4 : Int) - 40

end Lattice.Cells
