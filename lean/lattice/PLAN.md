# Plan: `34 alpha(K) <= 9 Len(K)` in Lean

## Target (`Lattice/Target.lean`)

```
theorem lattice_bound (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm)
    (h1 : OpenMoves) (h6 : OpenCorners) (hQ : OpenCurve)
    (K : Link) (nontrivial : ¬IsUnknot K) {n : ℕ} [NeZero n] (C : Closed n) (type : K.Equiv C.link) :
    34 * K.arcIndex ≤ 9 * n
```

`IsotopyExtensionThm` (Edwards, Kirby) and `DynnikovPrasolovThm` are published. `Link`, `Link.Equiv` and `arcIndex` are
those of `Ropelength`. `Closed n` is a closed self-avoiding lattice polygon with `n` edges, `C.link` is its link, and
`IsUnknot K` says that `K` is isotopic to the boundary of a unit square (`Lattice/Knot.lean`). `h1`, `h6`, `hQ` are
our own lemmas, still open. The goal is to remove all three.

## Done

| Statement | Where |
|---|---|
| finite computations (both rules), arithmetic | `Cells*.lean`, `Corners*.lean`, `Arithmetic.lean` |
| Lemmas 3, 4, 5' of the model of two strands | `Heights.lean`, `ChainThm.lean` |
| chains of a polygon, no payment twice (`word_chains`) | `Polygon.lean` to `PolygonBound.lean` |
| the polygon as a `Link` | `Knot.lean` |
| a shortest polygon of the type exists and has neither word (from `OpenMoves`) | `Target.lean` |
| all joints cost at most `n/2 + turning4/4` (`sum_jointCost_le`) | `Joints.lean` |

## Open (1): `OpenMoves` (`lem:uturn`, Empty-Box). Independent, medium.

1. `a,b,-a` in a polygon that is not the unit square: the fourth side is not an edge; the walk with `b` in place of
   the three edges is `Closed (n-2)`.
2. Box word: if `n = 6` the polygon is a hexagon on a cube, isotopic to the square. Otherwise the walk with the sixth
   edge is `Closed (n-4)`.
3. Same type: the straight-line family from the three (five) edges to the one edge is embedded at all times.
   Uses `RegularFamily`, `pieceReg_of_cells`, `isotopyExtension_of_thm` (as `View.bound` in `Final.lean` does).
   New: the family and the check of `RegularFamily.loc` at the parameter interval that shrinks.

## The tool for (2) and (3): `arcIndex_le` (`ArcBound.lean`)

It is `lem:general` in abstract form. Given `R : Cells n M q 1` and `L : Cells n M q (-1)` with the same `P`, `c`
(shadow), `z` (height) and `b`, both `Smooth`, a `Frame`, and `HasType K R.P (R.fam 0)`:
`arcIndex K <= 1/2 * sum over cells of (|R.X| + |L.X|)`. So a proof only has to supply data: per unit cell a moving
piece, a vertical piece or a rest. No writhe appears. Nothing from `Track.lean` can be reused directly (it straightens a
smooth thick link), but `Track.cells` in `Assemble.lean` is the model for how to fill in the fields. A frame may have
any axis as `v`, so the three views need no rotation of the link.

## Open (2): `OpenCorners` (`thm:main`, `6 alpha <= L + C`). Medium to large.

Sticks, joints, the heights `H^{p,g}` of `arc_index_bound.tex`, Section 3, with the jogs of `fig:shift`; one `Cells`
pair; average over the four choices. No crossing has to be repaired. It can reuse the cell builder of (3), so write it
after the builder. The alternative is to cite nothing and prove it: it is our own theorem.

## Open (3): `OpenCurve` (the curve `Q`). Large.

```
alpha <= sum_c jointCost (P.rot A) c + sum_{x in fulls} cost x      (for each axis A)
```

No `c` in the statement. Proof:

1. Take `c_j = (2j+1)/8`, `j = 0..3`, and bound `alpha` by the mean over `j`. All nominal heights are multiples of 1/8
   away from ties, so for perturbed directions (error < 1/8) the integers `h - phi` do not change and each `X` is an
   exact integer. No limit is needed.
2. Four-point form of Lemma 3 (easy), and `Chain.cost` = number of bad `(j, structure)` over 4 (`volume_badSet`, done).
3. Shadow: move `p(e)` along its face by `delta * o(e)`. A reversal becomes a short piece along the face, at a level
   between, with two turns of about 1/2. So no turn comes near 1.
4. For each `j`, choose the offsets: each chain swaps sides in one cell that is not wrong, if there is one.
5. **Claim to check** (on paper so far): in a chain that must cross, all crossings have the same sense (at both ends and
   inside), so one of the two structures is never wrong. Then the choice in step 4 does not depend on the structure,
   one shadow serves `R` and `L`, and the writhe argument of file 10, Section 4, is not needed.
6. Which pieces in one square meet, as a function of the offsets (planar geometry of segments).
7. A chain that is wrong in every cell: lift the upper strand by 1 on a short part (`X = +1, -1`, cost 1).
8. Lemma 1: `HasType P.closed.link` for the curve `(c, z)` (`RegularFamily`, as in (1)).
9. The `Cells` instance. `Cells.simple`: at a common shadow point the order of `(1-t) z + t h` does not depend on `t`
   (uses `lemma4a`, `lemma2`, step 4). Note `Cells.vert`: where the shadow turns at rest, `z` must not be constant.
10. Count `X` and apply `arcIndex_le`.

**Riskiest:** steps 4 to 6 with 9: that one choice of offsets gives exactly the predicted crossings at all sides at
once, including free ends, reversals and several strands in one square.
