/- The finite check of Lemma 5', run directly on the strand model, without a list of chains and without
symmetry reductions: a search over all pairs of strands, cell by cell, up to 6 cells.

State: the structure `σ`, the phase `r = 2 ks + n` mod 4, the gap `G = kt - ks`, the last two letters of each
strand, the windows of the previous cell (its payment needs the next letter) and the payments so far. -/
import Lattice.CellPay
import Lattice.Local

namespace Lattice.Search

/-- the horizontal steps -/
def hsteps : List Step := [0, 1, 2, 3]

theorem hstep_cases : ∀ h : Step, h.val < 4 → h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by decide

/-- the vertical steps of a cell: none, `s` up, `s` down, `t` up, `t` down -/
def moves : List (Fin 5) := [0, 1, 2, 3, 4]

def mds (m : Fin 5) : Int := match m.val with | 1 => 1 | 2 => -1 | _ => 0
def mdt (m : Fin 5) : Int := match m.val with | 3 => 1 | 4 => -1 | _ => 0
/-- the vertical letter of `s`, of `t` -/
def vS (m : Fin 5) : Option Step := match m.val with | 1 => some 4 | 2 => some 5 | _ => none
def vT (m : Fin 5) : Option Step := match m.val with | 3 => some 4 | 4 => some 5 | _ => none

/-- the columns are disjoint -/
def disj (m : Fin 5) (G : Nat) : Bool := match m.val with | 1 => 1 < G | 4 => 1 < G | _ => 0 < G
/-- twice the difference of the levels in the cell -/
def diff (m : Fin 5) (G : Nat) : Nat :=
  match m.val with | 1 => 2 * G - 1 | 2 => 2 * G + 1 | 3 => 2 * G + 1 | 4 => 2 * G - 1 | _ => 2 * G
/-- `r + ds` -/
def mid (m : Fin 5) (r : Nat) : Nat := match m.val with | 1 => r + 1 | 2 => r + 3 | _ => r
def nextR (m : Fin 5) (r : Nat) : Nat := match m.val with | 1 => (r + 2) % 4 | 2 => (r + 2) % 4 | _ => r
def nextG (m : Fin 5) (G : Nat) : Nat :=
  match m.val with | 1 => G - 1 | 2 => G + 1 | 3 => G + 1 | 4 => G - 1 | _ => G

/-- `WrongInt` with `σ = true` for `ξ_R` -/
def wrong (σ : Bool) (r G : Nat) (m : Fin 5) (qs qt : Nat) : Bool :=
  let a := ((if σ then qs else 8 - qs) + 8 - mid m r) % 4
  let b := ((if σ then qt else 8 - qt) + 16 - mid m r - diff m G) % 4
  decide (diff m G + b ≤ a)

/-- the direction of a piece -/
def q (p h : Step) : Nat := ang (hcode 2 p) (hcode 2 h)

/-- the window of a cell without its last letter: two letters before, the vertical letter, the leaving step -/
structure Win where
  a : Step
  b : Step
  v : Option Step
  c : Step

/-- payment to above, when `y` is the next letter -/
def closeS (w : Win) (y : Step) : Nat :=
  match w.v with
  | none => Cells.fast4 w.a w.b w.c y
  | some v => Cells.fast5 w.a w.b v w.c y

/-- payment to below -/
def closeT (w : Win) (y : Step) : Nat :=
  match w.v with
  | none => Cells.fast4 (Cells.mir w.a) (Cells.mir w.b) (Cells.mir w.c) (Cells.mir y)
  | some v => Cells.fast5 (Cells.mir w.a) (Cells.mir w.b) (Cells.mir v) (Cells.mir w.c) (Cells.mir y)

/-- `y` may follow the window: no backtrack and no `a,b,-a` -/
def okPad (w : Win) (y : Step) : Bool := y != w.c.opp && y != (w.v.getD w.b).opp

/-- the least payment over the possible next letters -/
def least (f : Step → Nat) (w : Win) : Nat :=
  letters.foldr (fun y m => if okPad w y then min (f y) m else m) 1000

def final (acc : Nat) (a b : Win) : Bool := decide (30 ≤ acc + least (closeS a) a + least (closeT b) b)

/-- the strand with last letters `u, p` may continue with the vertical letter `v` and the step `h` -/
def stepOk (u p : Step) (v : Option Step) (h : Step) : Bool :=
  match v with
  | none => h != p.opp && h != u.opp
  | some v => v != u.opp && h != p.opp

/-- the payments of the previous cell, now that the next letters are known -/
def settle (pend : Option (Win × Win)) (y z : Step) : Nat :=
  match pend with
  | none => 0
  | some (a, b) => closeS a y + closeT b z

/-- one cell; `next` continues the search -/
def step (next : Nat → Nat → Step → Step → Step → Step → Option (Win × Win) → Nat → Bool)
    (σ : Bool) (r G : Nat) (us ps ut pt : Step) (pend : Option (Win × Win)) (acc : Nat) : Bool :=
  moves.all fun m => !(disj m G) || hsteps.all fun hs => !(stepOk us ps (vS m) hs) || hsteps.all fun ht =>
    !(stepOk ut pt (vT m) ht && wrong σ r G m (q ps hs) (q pt ht)) ||
    (let acc' := acc + settle pend ((vS m).getD hs) ((vT m).getD ht)
     let a : Win := ⟨us, ps, vS m, hs⟩
     let b : Win := ⟨ut, pt, vT m, ht⟩
     if hs != ht then pend.isNone || final acc' a b
     else next (nextR m r) (nextG m G) ((vS m).getD ps) hs ((vT m).getD pt) ht (some (a, b)) acc')

/-- the search; a beginning of `fuel + 1` cells that has not separated must already pay 30 -/
def search (σ : Bool) : Nat → Nat → Nat → Step → Step → Step → Step → Option (Win × Win) → Nat → Bool
  | 0 => step (fun _ _ _ _ _ _ pend acc => match pend with | some (a, b) => final acc a b | none => false) σ
  | fuel + 1 => step (search σ fuel) σ

/-- all starts with structure `σ`, phase `r`, gap `G` and first sides `ps, pt`; beginnings of 6 cells -/
def check (σ : Bool) (r G : Nat) (ps pt : Step) : Bool :=
  letters.all fun xs => xs == ps.opp || letters.all fun xt => xt == pt.opp ||
    search σ 5 r G xs ps xt pt none 0

end Lattice.Search
