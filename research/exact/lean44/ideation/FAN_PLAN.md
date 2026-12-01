# Fan construction: Lean plan (1 Dec 2026)

Replaces the global fan of DELTA_TO_R.md 2.8 by a recursion with one triangle per step, so that
no sorted list of fan points and no list of intermediate polygons is needed.

## Chart
`ch x = (lb x, lc x)` in the frame of the Delta-triangle `T = abc` (Chart.lean).  `a, b, c` have
charts `(0,0), (1,0), (0,1)`.  Pivot `b* = lerp3 a b s` has chart `(s, 0)` with `s_max < s < 1`.
For a chart point `Y` with `Y.2 > 0` its *slope* is `tau Y = (s - Y.1) / Y.2`: points of open `T` on
one ray from `b*` have the same slope; `tau` decreases from `+inf` (near `a`) to `-inf` (near `b`);
`tau c = s`.

Fan point of slope `θ`: `fz θ = lerp3 a c (s/θ)` if `θ ≥ s` (on `ac`), else
`lerp3 c b ((s-θ)/(1-θ))` (on `cb`).

## Critical points K
Chart points with `Y.2 > 0`: the drawn vertices of `E` in open `T`, the drawn crossing points of
non-adjacent pairs of `E` in open `T`, the crossings of `E` with `ac`, `cb` (in `P'`), and `c`.
Choice of `s`: two different critical points have the same slope only for one value of `s`
(affine condition); take `s` above `s_max` and above all these bad values below 1.

## States
* ac-state `θ` (`θ ≥ s`, or `θ = ∞` with `z = a`): `(z,b*) :: (b*,b) :: Ebody ++ [(r,a), (a,z)]`.
* cb-state `θ` (`θ < s`): `(z,b*) :: (b*,b) :: Ebody ++ [(r,a), (a,c), (c,z)]`.
Step `θ → θ'`: case lemma on the triangle `(z, b*, z')` (it contains at most one critical point),
rotate by one, merge `(a,z),(z,z')` (or `(c,z),(z,z')`) by the inverse bisection.
Choice of `θ'` from the critical slopes below `θ`: `κ` the largest; if `κ = s` then `θ' = s`;
else the midpoint of `κ` and the next one, or `κ - 1` if none.  From `∞`: `max K + 1`.
Measure: the number of critical slopes below `θ`.
End: C-last on `(z, b*, b)`, then merge `(c,z),(z,b)`.  Start: bisection of `(a,b)` at `b*`.

## Local layer
One lemma per case kind with natural hypotheses (every edge of `post` is inert or a free edge of
`E`; the critical point in the triangle, if any), deriving the `Cfg` of the case by the
classification CL (SideCount.lean).
