# lean44: the Lean search of paper 2 with the plane test (DMON9)

A copy of `research/exact/lean42` (frozen: its run logs are tied to its binary) with two changes. The
files PLAN.md, PHASE3_PLAN.md, N42_PLAN.md, STATUS.md are copies of the lean42 notes; the current notes
for this directory are this README and RESUME.md.

1. **Unboxed coordinates (C3).** GW3 stores end points as `structure C3 {x y z : UInt32}` instead of
   triples.  Proved; same output.
2. **DMON9, the plane-crossing debt (Lemma 3 of the paper, as a hypothesis).**
   * Spec (`L42/Spec2.lean`): `crossCount w A p` counts the edges whose end points lie at the levels
     p and p + 1 of axis A.  `PlaneOK w` says that this count is at least 4 when some vertex lies
     below level p and some vertex lies above level p + 1.  `PlaneHyp T` says that every word of
     least length in the knot class T has `PlaneOK`.
   * Search (`L42/Search.lean`, `Cfg.plane`): the travel test of each step (`aotStep`) also needs,
     on each axis, as many gap letters as the plane debt of the placed chain (`planeDebt`).
     Its repeated per-plane crossing count uses a tail-recursive loop; `planeDebtC_eq_spec` proves
     that it computes the same debt as the original `crossL` specification.
   * Proof (`L42/SP/Plane.lean`): the debt is at most the gap's letters on the axis, under `PlaneOK`.
     A closed polygon crosses each mid-plane an even number of times, and at least twice if it has
     vertices on both sides.  Each letter on the axis crosses exactly one mid-plane.
   * Theorems: `shortest_found` takes `plane` and `plane = true → PlaneHyp T`; `no_short3` takes
     `∀ n < t.L, rc.plane n = true → PlaneHyp T`.  `no_short2` is the case of a configuration without
     the test (`∀ n, rc.plane n = false`, e.g. `rcMain`).  All three depend only on propext,
     Classical.choice, Quot.sound (`lake env lean ci/Axioms.lean`).

`check42 N R` runs `rcMain` (same output as lean42), `check42 N R 1` runs `rcPlane` (the test at every
length).  Measured on 29 Nov 2026 (one core, machine busy with other runs):

| part | rcMain nodes | rcPlane nodes | rcMain s | rcPlane s | words (same set) |
|---|---|---|---|---|---|
| n = 28, 0 of 1 | 1 038 988 | 456 905 | 30.4 | 19.5 | 467 |
| n = 30, 1 of 4 | 781 166 | 376 333 | 27.5 | 17.9 | 435 |

Build: `lake build L42 search42 check42` (Lean 4.25.2).
