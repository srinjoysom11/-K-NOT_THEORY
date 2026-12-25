# Plan: `34 alpha(K) <= 9 Len(K)` in Lean

## Target (`Lattice/Target.lean`)

```
theorem lattice_bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm)
    (hQ : OpenCurve)
    (K : Link) (nontrivial : ¬IsUnknot K) {n : ℕ} [NeZero n] (C : Closed n) (type : K.Equiv C.link) :
    34 * K.arcIndex ≤ 9 * n
```

`IsotopyExtensionThm` (Edwards, Kirby) and `DynnikovPrasolovThm` are published. `Link`, `Link.Equiv` and `arcIndex` are
those of `Ropelength`. `Closed n` is a closed self-avoiding lattice polygon with `n` edges, `C.link` is its link, and
`IsUnknot K` says that `K` is isotopic to the boundary of a unit square (`Lattice/Knot.lean`). `hQ` is our own lemma,
still open; the goal is to remove it. It now follows from one smaller statement, `Cut.Doubles` (see "The cut curve"):
`Cut.lattice_bound_of_doubles` is the target with `Doubles` in place of `hQ`.

Without it, `three_bound` gives `3 alpha(K) <= n` from the published theorems alone.

## Done

| Statement | Where |
|---|---|
| finite computations (both rules), arithmetic | `Cells*.lean`, `Corners*.lean`, `Arithmetic.lean` |
| Lemmas 3, 4, 5' of the model of two strands | `Heights.lean`, `ChainThm.lean` |
| chains of a polygon, no payment twice (`word_chains`) | `Polygon.lean` to `PolygonBound.lean` |
| the polygon as a `Link` | `Knot.lean` |
| a shortest polygon of the type exists and has neither word | `Target.lean` |
| isotopy of a moving lattice polyline (`Poly.iso`, `Closed.arc`) | `Poly.lean`, `Moves.lean` |
| corner flip across a free square (`face_flip`) | `Shorten.lean` |
| three sides of a square by one, and back (`face_cut`, `face_grow`); box word by one edge (`box_cut`) | `Cuts.lean` |
| unit squares are unknotted; `open_moves` (`lem:uturn`, Empty-Box); `flip_shortens` | `Shorter.lean` |
| all joints cost at most `n/2 + turning4/4` (`sum_jointCost_le`) | `Joints.lean` |
| the builder with all corners sharp: `6 alpha <= n + corners` (`six_alpha_le`) | `Sharp*.lean` |
| a front bound with points repaired by lifting (`front_bound_lift`) | `Lift.lean` |
| the cut curve as a `Front`; its joints cost at most `jointCost` (`open_curve_of`) | `CutCurve.lean` to `CutEnd.lean` |
| the cut curve has the knot type of the polygon, file 10 Lemma 1 (`Cut.shape`) | `CutPoly.lean` to `CutDone.lean` |

## The cut curve: what is left (`Cut.Doubles`, `CutEnd.lean`)

`Doubles P` is our own statement, NOT proved and not tested numerically. It asks for offsets `o` of the joints (one per
joint, `|o| <= 1/100`, of period `N`), a size `δ <= 1/100`, and for each `i < 4` two finite sets `WR i`, `WL i` of
double points to lift, such that every other double point of `front P o δ .. i` has the right order in both structures,
the lifted ones are isolated, and `sum_i (|WR i| + |WL i|) <= 4 * sum of the costs of the full chains`. If it fails for
a polygon, this says nothing against `OpenCurve` itself: it may be the drawing or the choice that is wrong.

How this drawing differs from Sections 2 to 4 of file 10:
- piece `j` is the straight segment between its two face points, with a turn of size `δ` at each end; it leaves the face
  in the direction of the joint: across the face, or along it when both pieces are in one cube;
- at a U-turn the sense is fixed by the drawing (`sense`: the arms must not cross at the face), so a joint turns by at
  most a half-turn (`turn_joint`);
- the curve is not moved between the two structures: one shadow serves both, so there is no writhe term.

Proof intended for `Doubles` (on paper, not in Lean): (1) offsets ordered face by face by the levels of the joints (the
sign is forced by the chains; then a small perturbation removes triple points); (2) along a chain the side from which
the next piece enters each shared face is switched at one cell, which gives the only crossing of the chain;
(3) away from chains the order is right by `below_of_perp`, `below_of_sense` and the margins; (4) where all cells of
a chain are wrong for a constant, one point is lifted. `Chain.Crosses` was compared with the planar picture in all
end-cell configurations by a script (not in the repository).

## Where `six_alpha_le` differs from Section 3 of `arc_index/arc_index_bound.tex`

(The section of the proof of `6 alpha <= L + C`: "Sticks, joints and heights" to "Proof of the first theorem".)
- The tex changes the heights of the curve to admissible `H` in `Z/2` and proves that the type is kept
  (`lem:type`). Lean leaves the curve at the lattice levels (its type is Lemma 1, by scaling the offsets to 0) and
  rounds only the two lift heights: `kR = ceil(c + z - a)` with `c = (2i+1)/8`. The four constants `c` take the place
  of the four pairs `(p, g)`.
- The tex computes framings (`lem:twist`, `cor:fr`) with the writhe, which cancels. Lean never mentions the writhe: it
  goes through `Ropelength.arcIndex_le`, and the bound is half the total of the jumps of `kR` and `kL`.
- The check of admissibility (`lem:adm`) becomes: at every double point of the drawing the order of the levels is the
  order of both lifts (`Sharp.meet`, `SharpFront.lean`). The drawing has rounded corners, and a reversal is two quarter
  turns and a short connector at the middle level `(zin + zout)/2`, not a jog at a chosen height.
- The average (`lem:avg`) is an identity of ceilings (`quarter_sum`).
- The statement is for `Polygon n`, which excludes spurs (`lem:uturn`) and also Empty-Box words; the tex needs only
  the first. A shortest polygon has neither, so `three_bound` is for every closed polygon.

The all-sharp builder: cells and data (`Sharp.lean`, `SharpMeet.lean`, `SharpPieces.lean`), all double points
(`SharpCross.lean`, `SharpArc.lean`, theorem `meet`), heights (`SharpFront.lean`), Lemma 1 (`SharpIso.lean`,
`SharpReg.lean`), the sum over the three axes (`SharpEnd.lean`). It does not have the `sharp : Cell' -> Bool`
parameter: corners are sharp in this construction. For Lemma 1 the line offsets, connectors and corner radius are scaled
from 0 to 1; at 0 the curve is the polygon itself, run through by a monotone function.
## The tool for the open lemma: `arcIndex_le` (`ArcBound.lean`)

It is `lem:general` in abstract form. Given `R : Cells n M q 1` and `L : Cells n M q (-1)` with the same `P`, `c`
(shadow), `z` (height) and `b`, both `Smooth`, a `Frame`, and `HasType K R.P (R.fam 0)`:
`arcIndex K <= 1/2 * sum over cells of (|R.X| + |L.X|)`. So a proof only has to supply data: per unit cell a moving
piece, a vertical piece or a rest. No writhe appears. Nothing from `Track.lean` can be reused directly (it straightens a
smooth thick link), but `Track.cells` in `Assemble.lean` is the model for how to fill in the fields. A frame may have
any axis as `v`, so the three views need no rotation of the link.

## Same sense (done, `Sense.lean`)

`below_of_sense`: pieces with levels at least 1 apart are in the right order in one structure for every `c`, namely the
one opposite to the sign of the angle between them. `below_of_perp`: perpendicular pieces, in both structures.
`Chain.same_sense`: if the two end cells of a chain turn the same way (`Chain.Crosses`), one structure sees neither end
cell wrong, hence is never `WrongAll`. Inner cells: separate the equal directions in the same sense (`height_perturb`,
margin 1/8 for `c = (2j+1)/8`, then `below_of_sense`). So one shadow serves both structures and no writhe is needed.
This is for the cut drawing only, see "Mixtures".

## Design of the builder (part A written, part B not)

### A. `front_bound` (done, `Front.lean`): no lattice, no crossings, no cut or sharp

Data: a closed cyclic list of pieces `j < N`. Each piece is a smooth planar arc `g_j : [0,1] -> C` with
`g_j' = r_j dir(a_j)`, `r_j > 0` (a turn is a piece, or part of one), a smooth height `z_j` of the straight link, and two
integers `kR_j, kL_j`. The lifts are `hR = a_j + kR_j`, `hL = -(a_j + kL_j)`. Between pieces there is a joint: a
vertical segment over `g_j(1) = g_{j+1}(0)`, with `z, hR, hL` affine, and `a_j(1) = a_{j+1}(0)` (mod 2).

Hypotheses: `HasType K` for the curve `(g, z)`; and for both lifts: two points with the same shadow are on one joint, or
are the same point, or `(z x - z y)(h x - h y) > 0`.

Conclusion: `alpha(K) <= 1/2 * sum_j (|kR_{j+1} - kR_j| + |kL_{j+1} - kL_j|)`.

Proof: two `Cells` instances with `P = 2N` (even cells move, odd cells are `Vert` or `Rest`), `b = a`, `q = 0`, then
`arcIndex_le`. `X` is 0 on moving cells and the jump of `k` on a joint. A lift at a wrong crossing is not a special case:
it is two more joints with jumps `+1, -1`.

### B. The lattice drawing, per view and per `c_j = (2j+1)/8` (all sharp: done; cut: not written)

The only free data: an offset `o(e)` for each horizontal edge (where the curve goes through its face),
`sharp : Cell' -> Bool`, and the crossings to lift. Pieces of a cell:

| cell | pieces | level | direction |
|---|---|---|---|
| reversal | none | | |
| cut (and every straight cell, every cell with `len >= 2`) | side point to side point | `k + d/2` | `qdir` |
| sharp (turning, `len <= 1`) | two legs, joint at the corner | `k`, then `k + d` | incoming, outgoing edge |

A sharp leg is the line through the side point along its edge, so the offsets determine it; no further data.
Turns are short arcs, at the sides and at corners. `kR, kL` are read from `height`.

Cost: all sharp gives `6 alpha <= n + corners` (`six_alpha_le`): a sharp `T` cell costs 1/2, which is its vertical edge;
a sharp `H` cell costs 1/2 for one corner; other joints cost `|D|/2`. All cut gives `OpenCurve`.

Work: (i) which pieces meet, as a function of the offsets; (ii) the order at each meeting: perpendicular
(`below_of_perp`), one chain (`same_sense`, `below_of_sense`), or levels 2 apart (`lemma4a`); (iii) Lemma 1
(`HasType` for `(g, z)`). This is the long part, probably a few thousand lines. Do all cut first. All sharp adds little,
since all its legs are parallel to the axes.

### Mixtures

The builder allows any `sharp`; the count does not. Take a turning cell where both strands turn the same way, one sharp,
one cut. The sharp one runs through the site, so it is outside the diagonal there. If it enters or leaves on the inner
side, it meets the diagonal near that side at angle 1/4, which can be wrong (levels 1 apart). If it does both, there are
two crossings of opposite sense, one for each structure. So the order at the sides is no longer free: in a mixed cell the
sharp strand has to be the outer one, or it pays. A mixed rule needs its own strand model and finite computation.

Two sharp strands cross only at right angles, since parallel legs have different offsets: confirmed.

## Numerical test of `Cut.Doubles`: the statement is false as written (tests/)

`Doubles` asks for one offset vector `o` for all four phases `i`. That is false: on the word
`dnnwwwwsseeenuuwwdddennuusssee` (n = 30, vertical axis z) `sum cost = 0`, but a chain of two cells needs its one
crossing in one of the two cells, and one cell is wrong at phase i = 2, the other at i = 3 (`tests/common_offset.py`).
File 10, Section 4, lets the offsets depend on `c`. With `o` chosen per phase every clause passes
(`tests/doubles_test.py`). So the statement to prove is `∀ i < 4, ∃ o δ WR WL ...` with the same total count.
`bound` then also needs: the joint term `|ΔkR| + |ΔkL|` of one phase does not depend on `o` (the turn at a reversal
joint can flip between +1 and -1 with `o`; the term stays the same). Tested numerically, not yet proved.
`OpenCurve` and files 10, 11 are not affected.
