/- The model of a chain: two strands that run over common cells (Section 4 of `10_CORRIDORS_AND_117_32.md`,
Section 3 of `11_CELL_PAYMENTS_34_9.md`).

Seen from above, the two strands go through the same cells `0 .. N-1`. A side of a cell is described by the
horizontal step that crosses it, in the direction in which the strand `s` travels. The strand `t` is described
in the same direction of travel (if it really runs the other way, take its word backwards with every step
reversed; `CellSym.lean` shows that the payments do not change). The sides between consecutive cells are common.
The strands come from different sides into the first cell and leave the last cell by different sides.
In each cell a strand may make a vertical step `ds` (`dt`); a strand with `|d| = 1` is a `T` piece, with `d = 0`
an `H` piece. `s` is the lower strand. -/
import Lattice.Heights
import Lattice.CellPay

namespace Lattice

/-- one cell: the vertical steps of the two strands in it and the horizontal steps by which they leave it -/
structure Cell where
  ds : ℤ
  dt : ℤ
  hs : Step
  ht : Step

/-- the letter of a vertical step -/
def vstep (d : ℤ) : Step := if 0 < d then 4 else 5

/-- the vertical edges of a cell -/
def vert (d : ℤ) : List Step := List.replicate d.natAbs (vstep d)

/-- the letters of `s` and of `t` that belong to a cell -/
def Cell.sw (c : Cell) : List Step := vert c.ds ++ [c.hs]
def Cell.tw (c : Cell) : List Step := vert c.dt ++ [c.ht]

/-- the last letter before the horizontal step that leaves the cell -/
def lastV (p : Step) (d : ℤ) : Step := if d = 0 then p else vstep d

/-- A chain. `ps, pt` are the sides by which the strands enter the first cell, `ks, kt` their levels there.
`xs, xt, ys, yt` are the edges of the two polygons just before and after the part that is shown. -/
structure Chain where
  xs : Step
  xt : Step
  ps : Step
  pt : Step
  ks : ℤ
  kt : ℤ
  cells : List Cell
  ys : Step
  yt : Step

/-- the word of the strand `s`, with one more edge at each end -/
def Chain.wordS (X : Chain) : List Step := X.xs :: X.ps :: (X.cells.flatMap Cell.sw ++ [X.ys])
def Chain.wordT (X : Chain) : List Step := X.xt :: X.pt :: (X.cells.flatMap Cell.tw ++ [X.yt])

/-- the sides are common except at the last cell, where the strands separate -/
def Shape : List Cell → Prop
  | [] => False
  | [c] => c.hs ≠ c.ht
  | c :: c' :: rest => c.hs = c.ht ∧ Shape (c' :: rest)

/-- in every cell the two strands occupy disjoint ranges of levels, `s` below `t` -/
def Columns : ℤ → ℤ → List Cell → Prop
  | _, _, [] => True
  | ks, kt, c :: rest => max ks (ks + c.ds) < min kt (kt + c.dt) ∧ Columns (ks + c.ds) (kt + c.dt) rest

/-- the conditions on a chain. The conditions on the two words are those of a shortest polygon
(`no backtrack`, `no a,b,-a`); self-avoidance of one strand is not needed. -/
structure Chain.Valid (X : Chain) : Prop where
  long : 2 ≤ X.cells.length
  diverge : X.ps ≠ X.pt
  horS : X.ps.val < 4 ∧ ∀ c ∈ X.cells, c.hs.val < 4
  horT : X.pt.val < 4 ∧ ∀ c ∈ X.cells, c.ht.val < 4
  shape : Shape X.cells
  columns : Columns X.ks X.kt X.cells
  backS : NoBacktrack X.wordS
  backT : NoBacktrack X.wordT
  uturnS : NoUTurn X.wordS
  uturnT : NoUTurn X.wordT

/-- the direction of the piece from the side `p` to the side `h`, in units of 1/4 half-turn -/
def qdir (p h : Step) : ℕ := ang (hcode 2 p) (hcode 2 h)

/-- the lower strand is not below the upper one in this cell, in the structure `σ`, for this `c`.
The level of a piece is `k + d/2`, its direction `qdir/4` half-turns. -/
def Wrong (σ c : ℝ) (ks kt : ℤ) (ps pt : Step) (cell : Cell) : Prop :=
  height σ (kt + cell.dt / 2) (qdir pt cell.ht / 4) c ≤ height σ (ks + cell.ds / 2) (qdir ps cell.hs / 4) c

/-- wrong in every cell, for the same `c` and the same structure -/
def WrongAll (σ c : ℝ) : ℤ → ℤ → Step → Step → List Cell → Prop
  | _, _, _, _, [] => True
  | ks, kt, ps, pt, cell :: rest =>
    Wrong σ c ks kt ps pt cell ∧ WrongAll σ c (ks + cell.ds) (kt + cell.dt) cell.hs cell.ht rest

/-- the payments that the two strands make to each other in the cells of the chain, in units of 1/120:
`s` pays to above, `t` pays to below; each depends on two edges before and two after -/
def payments : Step → Step → Step → Step → List Cell → Step → Step → ℕ
  | _, _, _, _, [], _, _ => 0
  | us, ps, ut, pt, c :: rest, ys, yt =>
    Cells.payAbove (us :: ps :: (vert c.ds ++ [c.hs, (rest.flatMap Cell.sw).headD ys])) +
    Cells.payBelow (ut :: pt :: (vert c.dt ++ [c.ht, (rest.flatMap Cell.tw).headD yt])) +
    payments (lastV ps c.ds) c.hs (lastV pt c.dt) c.ht rest ys yt

def Chain.payments (X : Chain) : ℕ := Lattice.payments X.xs X.ps X.xt X.pt X.cells X.ys X.yt

/-! ### The condition in integers -/

/-- `Wrong` for `n = ⌈4c⌉`. `Ms, Mt` are twice the levels, `qs, qt` the directions, `σ` is `1` or `-1`. -/
def WrongInt (σ n Ms Mt qs qt : ℤ) : Prop :=
  Mt + n + (σ * qt - Mt - n) % 4 ≤ Ms + n + (σ * qs - Ms - n) % 4

theorem height_eq (σ M q : ℤ) (c : ℝ) (n : ℤ) (h1 : (n:ℝ) - 1 < 4 * c) (h2 : 4 * c ≤ n) :
    height σ (M / 2) (q / 4) c = ((M + n + (σ * q - M - n) % 4 : ℤ) : ℝ) / 4 := by
  set N : ℤ := n + M - σ * q with hN
  have hz : ⌈c + (M:ℝ) / 2 / 2 - σ * (q / 4)⌉ = -((-N) / 4) := by
    rw [Int.ceil_eq_iff]
    have a : 4 * (-((-N) / 4)) - 4 < N := by omega
    have b : N ≤ 4 * (-((-N) / 4)) := by omega
    have a' : (4:ℝ) * ((-((-N) / 4) : ℤ) : ℝ) - 4 ≤ (N:ℝ) - 1 := by exact_mod_cast (by omega : 4 * (-((-N) / 4)) - 4 ≤ N - 1)
    have b' : (N:ℝ) ≤ 4 * ((-((-N) / 4) : ℤ) : ℝ) := by exact_mod_cast b
    have e : (N:ℝ) = n + M - σ * q := by rw [hN]; push_cast; ring
    constructor <;> linarith
  have key : σ * q + 4 * (-((-N) / 4)) = M + n + (σ * q - M - n) % 4 := by omega
  unfold height
  rw [hz]
  have := congrArg (fun z : ℤ => (z:ℝ)) key
  push_cast at this ⊢
  linarith

theorem wrong_iff (σ : ℤ) (c : ℝ) (n : ℤ) (h1 : (n:ℝ) - 1 < 4 * c) (h2 : 4 * c ≤ n) (ks kt : ℤ)
    (ps pt : Step) (cell : Cell) :
    Wrong σ c ks kt ps pt cell ↔
      WrongInt σ n (2 * ks + cell.ds) (2 * kt + cell.dt) (qdir ps cell.hs) (qdir pt cell.ht) := by
  have e1 : (ks:ℝ) + (cell.ds:ℝ) / 2 = ((2 * ks + cell.ds : ℤ) : ℝ) / 2 := by push_cast; ring
  have e2 : (kt:ℝ) + (cell.dt:ℝ) / 2 = ((2 * kt + cell.dt : ℤ) : ℝ) / 2 := by push_cast; ring
  have s := height_eq σ (2 * ks + cell.ds) (qdir ps cell.hs) c n h1 h2
  have t := height_eq σ (2 * kt + cell.dt) (qdir pt cell.ht) c n h1 h2
  simp only [Int.cast_natCast] at s t
  unfold Wrong WrongInt
  rw [e1, e2, s, t, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 4), Int.cast_le]

/-- `WrongAll` for `n = ⌈4c⌉` -/
def WrongAllInt (σ n : ℤ) : ℤ → ℤ → Step → Step → List Cell → Prop
  | _, _, _, _, [] => True
  | ks, kt, ps, pt, cell :: rest =>
    WrongInt σ n (2 * ks + cell.ds) (2 * kt + cell.dt) (qdir ps cell.hs) (qdir pt cell.ht) ∧
      WrongAllInt σ n (ks + cell.ds) (kt + cell.dt) cell.hs cell.ht rest

theorem wrongAll_iff (σ : ℤ) (c : ℝ) (n : ℤ) (h1 : (n:ℝ) - 1 < 4 * c) (h2 : 4 * c ≤ n) :
    ∀ (cells : List Cell) (ks kt : ℤ) (ps pt : Step),
      WrongAll σ c ks kt ps pt cells ↔ WrongAllInt σ n ks kt ps pt cells := by
  intro cells
  induction cells with
  | nil => intros; rfl
  | cons a rest ih =>
    intro ks kt ps pt
    simp only [WrongAll, WrongAllInt, wrong_iff σ c n h1 h2, ih]

end Lattice
