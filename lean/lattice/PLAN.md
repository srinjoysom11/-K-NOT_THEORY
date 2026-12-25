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
still open; the goal is to remove it.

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
