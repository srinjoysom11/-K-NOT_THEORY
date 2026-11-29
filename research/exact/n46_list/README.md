# Which knots do the searches n <= 46 settle?

Built by annealing (BFACF, research/code/bfacf_batch), not by the exhaustive search.

* `upper_bounds_le11.csv`: best certified polygon length for all 249 prime knots with at most 10 crossings
  (all 165 ten-crossing knots included) and all 552 prime knots with 11 crossings (367 alternating,
  185 non-alternating). Source: research/out/calib_le10.csv (240 runs per knot, 245 of 249 equal to
  the published value, none shorter) and research/out/c11.csv (24 runs per knot: values may be 2 too long;
  the first SC table for 11 crossings). Every row has word, check (SnapPy + Alexander, torus knots
  Alexander + knot Floer homology) and the annealing chain (round:seed).
* `primes_le50_verified.tsv`: independent re-check (run_search.verify) of all 39 prime knots with a polygon of at most 50 edges.
* `composites_le9_annealed.csv` (seeds: `composite_seeds.py`, check: `verify_composites.py`): all 20 connected sums of two
  primes with at most 9 crossings in total (A#B and A#mirror(B), 3_1..6_3), 240 runs each, same schedule as the primes.
  Polygon and Alexander polynomial = product of the summands' polynomials: 20 of 20. Best lengths: 3_1#3_1 and 3_1#-3_1
  (granny, square) 40; 3_1#4_1 and 3_1#-4_1 46; 3_1#5_1, 3_1#-5_1, 3_1#5_2 50; 3_1#-5_2, 4_1#4_1, 4_1#-4_1 52;
  every other sum 56. No composite has a polygon of 48 edges. These are upper bounds (certificate: seed + chain).

Prime knots with a certified polygon of at most 48 edges (21 knots), which is what n <= 46 can settle (composites to 46: 3_1#3_1, 3_1#-3_1 at 40, 3_1#4_1, 3_1#-4_1 at 46):
24: 3_1; 30: 4_1; 34: 5_1; 36: 5_2; 40: 6_1, 6_2, 6_3; 42: 8_19; 44: 7_1, 7_3, 7_4, 7_7, 8_20;
46: 7_2, 7_5, 7_6, 8_21; 48: 8_3, 8_7, 9_42, 10_124.
The smallest 11-crossing value is 54. A found polygon is an upper bound only (SKILL rule 2): an exhaustive
search up to 46 makes it exact for the knots at 24..46 and, for the four at 48, because nothing shorter exists.
