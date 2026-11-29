/-
  L42.Col.Check — the separation test: the colouring count of a word's diagram is not one of the counts
  of the target knot.

  `elimCert` is Gaussian elimination modulo p (a program, not proved: only its output is checked).  From
  the reduced row echelon form E = L R it reads the certificate of L42/Col/Count.lean:
  * the free columns F (the columns without a pivot);
  * for a free column f, the vector m_f with 1 at f, 0 at the other free columns and -E[r][f] at the
    pivot column of every row r; it solves R because row r of E says x_pivot(r) + sum_f E[r][f] x_f = 0;
  * for the pivot column b of row r, the multipliers l = row r of L, so sum_i l_i R_i = row r of E
    = e_b + sum_f E[r][f] e_f, which is e_b - sum_f m_f[b] e_f modulo p.
  `countCert` accepts the certificate only if `certOk` holds, so by `count_cert` its value is the exact
  number of colourings (`countCert_sound`).  Inverses are found by search (p is a small prime); for a
  modulus that is not prime the program may fail to find a certificate, and then the test answers false,
  which is always safe.
-/
import L42.Col.Count

namespace L42.Col
open Lean42.Spec

/-- an inverse of a modulo p, found by search (0 if there is none) -/
def modInv (p a : Nat) : Nat := ((List.range p).find? (fun b => a * b % p == 1)).getD 0

/-- row i of A replaced by A_i - a * A_r (mod p) -/
def subRow (p a : Nat) (x y : Array Nat) : Array Nat := Array.zipWith (fun u v => (u + (p - a) * v) % p) x y

/-- Gaussian elimination of the rows R (N columns) modulo p; returns the certificate (F, ms, ls) -/
def elimCert (p N : Nat) (R : List (List Nat)) : List Nat × List (List Nat) × List (List Nat) := Id.run do
  let nr := R.length
  let mut A : Array (Array Nat) := R.toArray.map fun r =>
    let ra := r.toArray
    (Array.range N).map fun c => ra.getD c 0 % p
  let mut L : Array (Array Nat) := (Array.range nr).map fun i => (Array.range nr).map fun k => if k = i then 1 else 0
  let mut piv : Array (Nat × Nat) := #[]
  let mut r := 0
  for c in [0:N] do
    if r < nr then
      let mut f := nr
      for i in [r:nr] do
        if f == nr && (A.getD i #[]).getD c 0 != 0 then f := i
      if f < nr then
        let Af := A.getD f #[]
        let Ar := A.getD r #[]
        A := (A.set! f Ar).set! r Af
        let Lf := L.getD f #[]
        let Lr := L.getD r #[]
        L := (L.set! f Lr).set! r Lf
        let iv := modInv p ((A.getD r #[]).getD c 0)
        A := A.set! r ((A.getD r #[]).map (fun x => x * iv % p))
        L := L.set! r ((L.getD r #[]).map (fun x => x * iv % p))
        let Ar := A.getD r #[]
        let Lr := L.getD r #[]
        for i in [0:nr] do
          if i != r then
            let a := (A.getD i #[]).getD c 0
            if a != 0 then
              A := A.set! i (subRow p a (A.getD i #[]) Ar)
              L := L.set! i (subRow p a (L.getD i #[]) Lr)
        piv := piv.push (c, r)
        r := r + 1
  let rowOf : Nat → Option Nat := fun j => (piv.find? (·.1 == j)).map (·.2)
  let F := (List.range N).filter fun c => (rowOf c).isNone
  let ms := F.map fun f => (List.range N).map fun j =>
    if j = f then 1 else match rowOf j with
      | some row => negM p ((A.getD row #[]).getD f 0)
      | none => 0
  let ls := (List.range N).map fun j => match rowOf j with
    | some row => (L.getD row #[]).toList
    | none => []
  return (F, ms, ls)

/-- the number of colourings of the diagram cs by q, if the certificate found by elimination is correct -/
def countCert (q : LQ) (cs : List Crossing) : Option Nat :=
  let R := qRows q cs
  let N := q.k * cs.length
  let e := elimCert q.p N R
  if certOk q.p N R e.1 e.2.1 e.2.2 then some (q.p ^ e.1.length) else none

theorem countCert_sound (q : LQ) (cs : List Crossing) (v : Nat) (hp : 0 < q.p)
    (h : countCert q cs = some v) : colCount q cs = v := by
  unfold countCert at h
  simp only at h
  split at h
  · rename_i hc
    injection h with h
    rw [← h]
    exact count_cert hc hp
  · simp at h

/-- the projection directions tried by the test (those of the 5_2 proof) -/
def colDirs : List V3 :=
  [⟨7, 13, 31⟩, ⟨-28, -45, 32⟩, ⟨1, -19, 40⟩, ⟨11, -37, 12⟩, ⟨5, 17, 23⟩, ⟨-3, 29, 19⟩]

/-- along D, the diagram of w is regular and its count is not in `allowed` -/
def sepCheckD (q : LQ) (allowed : List Nat) (D : V3) (w : List Nat) : Bool :=
  match diagram D w with
  | none => false
  | some cs =>
    match countCert q cs with
    | none => false
    | some v => !(allowed.contains v)

/-- along one of the fixed directions, the diagram of w is regular and its count is not in `allowed` -/
def sepCheck (q : LQ) (allowed : List Nat) (w : List Nat) : Bool :=
  colDirs.any fun D => sepCheckD q allowed D w

theorem sepCheck_sound (q : LQ) (allowed : List Nat) (w : List Nat) (hp : 0 < q.p)
    (h : sepCheck q allowed w = true) :
    ∃ D cs, diagram D w = some cs ∧ colCount q cs ∉ allowed := by
  obtain ⟨D, _, hD⟩ := List.any_eq_true.1 h
  unfold sepCheckD at hD
  split at hD
  · simp at hD
  · rename_i cs hcs
    split at hD
    · simp at hD
    · rename_i v hv
      refine ⟨D, cs, hcs, ?_⟩
      rw [countCert_sound q cs v hp hv]
      simpa using hD

end L42.Col
