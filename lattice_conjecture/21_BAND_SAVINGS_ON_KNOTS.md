# 21. Band savings on knotted polygons: test of statement (T)

**Status: plan only. Nothing is proved or measured yet.**

## Statement under test

For a closed lattice polygon P (L edges, C corners) let S(P) = sum over the three views of MEAN4.

- (T) S(P) <= 3L/4 - 2, for every polygon P of a nontrivial knot with no pattern `a,b,-a`
  and no pattern `a,b,c,-a,-b` (three different axes) in its cyclic word.
- One-view form (T1): min over views of BEST4 <= L/4 - 1.

Labels used: PROVED, EXACT COMPUTATION, SEARCH.

## Plan (tasks in order)

1. **Exact fast evaluator in C++** (`corridors/band_knots/band_eval.cpp`). The band LP has
   integer data after doubling heights, so each (view, p, g, sign) value is a min-cut.
   Check against the Python reference copy on all 498 stored polygons. No exact agreement, no search.
2. **Annealing search for violations of (T)** from the stored polygons of the 249 knots,
   with square moves only (they keep the knot type; the new polygon must stay simple).
   Lengths up to L0 + 30. Record the largest excess per knot and per length.
3. **Near-shortest runs** (L <= L0 + 2, and L = L0).
4. **One-view statement (T1)** in the same runs.
5. **If violations appear:** minimise (shortest, fewest corners), check with Python.
   If none: list the 30 closest cases and the places with no savings.

## Plan: rules I follow

- At most 4 processes. Each long job at most about one hour, with partial results saved.
- Seeds, commands and run times are written below as they are run.
