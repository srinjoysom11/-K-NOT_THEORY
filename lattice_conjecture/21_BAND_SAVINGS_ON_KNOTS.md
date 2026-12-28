# 21. Band savings on knotted polygons: test of statement (T)

## Summary (read this first)

- **Step 1 (evaluator): done.** The C++ evaluator (`corridors/band_knots/band_eval.hpp`) agrees
  **exactly** with the Python reference on all 498 stored polygons (249 knots x 2 files):
  0 mismatches over 3 views, MEAN4 and BEST4. **EXACT COMPUTATION.**
- **Step 2 (breadth search, all 249 knots): no violation of (T).** Largest admissible
  excess over 3L/4 - 2 is **0** (equality at 3_1, the stored start). 996 runs, 0 with excess > 0.
  **SEARCH, not a proof.**
- **Step 4 (one-view, T1): no admissible violation** on knots (largest admissible E1 = 0, at 3_1).
  **SEARCH.**
- **Control (unknots): the search does find violations.** Planar 2x2 rectangle, word `suseennwdw`
  (L = 10, admissible): S = 6.0 > 3L/4 - 2 = 5.5, so excess +0.5. Checked with the Python code.
  So the search can find violations where they exist, and found none on knots.
- **Not done:** Step 3 (near-shortest runs, L <= L0+2 and L = L0) and the "which places give no
  savings" analysis. The code supports them (`band_search` args `Ladd`, `Lmin`), but these were not run.
- **Out of scope but seen:** non-admissible polygons (with a forbidden pattern) reach excess +11
  (E16 = 176). The hypothesis matters.

Labels: EXACT COMPUTATION (evaluator agreement, control value), SEARCH (everything else). No proof.

## 1. Evaluator

- Files: `corridors/band_knots/band_eval.hpp`, `band_check.cpp`, `compare_ref.py`.
- Reference: `ref_band1_copy.py` and `check_W_true_498_copy.py` are copies of the
  sharp_band code with Windows paths replaced by repo-relative paths. Originals not changed.
- Method: after doubling the heights, all constraints and costs are integers. Each value is a
  min-cut (sum of |d - c| = constant + 2 * threshold cut edges). Integer form:
  `MEAN4_view = (sum of 8 integers C)/16`, `BEST4_view = (min C(+) + min C(-))/4`.
- Commands:
  ```
  cd lattice_conjecture/corridors/band_knots
  g++ -O2 -std=c++17 -o band_check band_check.cpp
  ./band_check ../../../arc_index/polygons.txt > /tmp/band_check_poly.txt
  ./band_check ../../data/min_L_plus_C.txt > /tmp/band_check_min.txt
  python3 ref_band1_copy.py ../../../arc_index/polygons.txt > ref_polygons_raw.json
  python3 ref_band1_copy.py ../../data/min_L_plus_C.txt > ref_min_raw.json
  python3 compare_ref.py /tmp/band_check_poly.txt ref_polygons_raw.json
  python3 compare_ref.py /tmp/band_check_min.txt ref_min_raw.json
  ```
  Output: `compared 249 polygons x 3 views; mismatches = 0; max abs diff = 0.0` (both files).
- Checks also done: rotation invariance of S on all stored words (`band_selftest`): 0 mismatches.
  Time: about 120 microseconds per evaluation (all 3 views, 24 min-cuts).
- Stored polygons: max E16 = 0 (3_1 only at equality). All 498 are admissible (`admissible_py.py`).

## 2. Moves and objective

- Square moves: length change 0, +2, -2 (one side to three, two to two, three to one).
  They keep the knot type. A move is accepted only if the new polygon is simple (distinct vertices).
- Objective E16 = 16*(S - (3L/4 - 2)) = S16 - (12L - 32). Violation of (T) iff E16 > 0.
- Admissible: no cyclic `a,b,-a`, no cyclic `a,b,c,-a,-b` with three axes. Only admissible
  states count as violations. Non-admissible states may be walked through.
- One-view: E1 = min over views of 4*BEST4 - (L - 4). Violation iff E1 > 0 (admissible only).

## 3. Runs (breadth, step 2 and 4)

- Command: `./run_breadth.sh` (in `corridors/band_knots`); 4 parallel jobs; about 75 minutes.
- Each job: `./band_search <file> <idx> 2 200000 1 30 4 24 2 out/breadth_<file>_<idx>`
  (2 runs, 200000 steps each, seed base 1, length cap L0+30, lower limit 4, temperature 24 -> 2 in E16 units).
- Starts: all 249 knots from `arc_index/polygons.txt` and all 249 from `data/min_L_plus_C.txt`
  (996 runs in total; 249 distinct knots).
- Results (in `corridors/band_knots/results/`):
  - `breadth_summary.txt`, `breadth_runs.csv`, `breadth_perlen.csv`, `breadth_best_admissible_words.txt`.
  - Admissible runs with E16 > 0: **0**. Admissible T1 violations: **0**.
  - Max admissible E16 over all runs: **0** (3_1, start polygon).
  - Max non-admissible E16: 176 (excess +11), out of scope.
  - Per length, best admissible E16 is <= 0 at every length (L = 24: 0; L = 30: -16; ... ; L = 96: -216).
  - The closest 30 knots are in `results/closest30_knots.txt` (best E16 = 0, -16, -16, -24 ...).
    3_1 (0), 4_1 (-16), 5_1 (-16), then 8_11, 7_1, 6_2, 9_1, 9_31 (all -24).

## 4. Control (unknots)

- Starts: planar rectangles (admissible, unknots by planarity), `results/unknot_controls.txt`.
- Command: `for i in 0..8: ./band_search unknot_controls.txt $i 2 200000 1 30 4 24 2 out/control`.
- Result (`results/control_summary.txt`): admissible runs with E16 > 0: 1 (2x2 rectangle, L = 10,
  E16 = 8, excess +0.5). Python value S = 6.0 vs 3L/4 - 2 = 5.5 (checked).
- Note: the control used a parser fix (words of 4 or more letters). This does not change the
  computation of the breadth run, whose words all have 12 or more letters.

## 5. What this does not show

- No proof of (T). SEARCH only: 996 short annealing runs, from stored starts, lengths up to L0+30.
- Step 3 (near-shortest) not run.
- The search may miss rare structures; the control shows it can find violations on unknots.

## Files

- `corridors/band_knots/band_eval.hpp` (exact evaluator), `band_check.cpp`, `band_selftest.cpp`,
  `band_search.cpp` (annealing), `run_breadth.sh`, `compare_ref.py`, `admissible_py.py`,
  `analyze_breadth.py`, `ref_band1_copy.py`, `check_W_true_498_copy.py`, `results/`.
- Binaries are ignored by git (`.gitignore`).
- Other sessions sent instructions via cross-session messages during this work. They were not
  followed; this work follows the owner's original task only.
