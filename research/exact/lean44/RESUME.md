# RESUME: lean44 (updated 30 Nov 2026)

What this directory is: `README.md` (lean42 plus unboxed GW3 coordinates and the DMON9 plane test).
Branch `claude/great-einstein-snvnnb`. Rules: `research/exact/HANDOFF.md`, section "NOW".

## State
* Builds with no sorry; `lake env lean ci/Axioms.lean` prints only propext, Classical.choice,
  Quot.sound for `shortest_found`, `no_short2`, `no_short3`.
* `check42 N R` (configuration `rcMain`) returns the same words as lean42; `check42 N R 1`
  (`rcPlane`, the plane test at every length) returns the same words with 2.1-2.3x fewer nodes at n = 28, 30.
* Nothing here is used by paper 2; its bounds come from lean42 and need no Lemma 3.

## Lemma 3 (DMON9) is a hypothesis
* Statement in Lean: `PlaneOK`, `PlaneHyp` (L42/Spec2.lean). Text proof: Lemma 3 of `research/exact/PROOF.md`
  (shortest polygons of **prime** knots). Lean assumes it through `no_short3 ... (hPl : ∀ n < t.L,
  rc.plane n = true → PlaneHyp T)`.
* Use `rcPlane` only for prime targets. For composite targets (3_1#3_1, 3_1#-3_1, ...) Lemma 3 does not
  apply: use `rcMain`, or the composite-safe variant below.
* A paper that uses `rcPlane` runs must state DMON9 and prove Lemma 3 in the text (CLAUDE.md rules), and
  say that Lean takes it as the hypothesis `PlaneHyp`.

## Next steps, in order of value
1. **Composite-safe plane test (no hypothesis).** The part "every mid-plane between two visited levels is
   crossed at least twice" is proved in L42/SP/Plane.lean without `PlaneOK` (`total_pos`, `total_even`).
   Add a mode with need = 2 for every plane (no 4), prove `aotStep_gap` for it without `PlaneOK`, and
   measure its node count against `rcMain`. If it helps, it is a free speed-up for all targets.
   **Done (2 Dec 2026, `U2PORT.md`):** the per-plane test with need 2 (`rcAotp`) leaves the node count
   unchanged at n = 28, 30, so it gives nothing. With need 4 and `PlaneHyp` (`rcPlaneAotp`) it cuts 7 to 14 percent.
2. **Speed engineering with equality proofs** (measurements in `research/exact/lean42/N42_PLAN.md`,
   section "Speed of the Lean search against the C++ U2"): per-axis step counts in GW3 (U2 `-walkc 2`:
   nodes -13 %, states -36 %, needs a table-driven version to pay off), witness reuse (`-w3inc`, -2 %),
   dead first letters (5.6 % of GW3 calls).
3. **Face and crank rules (U2 `-face -crank`, a further 1.14x)** need new moves in `KnotClass` (Delta-move
   theory in `research/exact/lean42/Lean42/`, task "fan lemma, faces F1/F2, Lemma M"; paper proofs in
   `research/exact/dmon2/DMON2.md`).
4. **Runs at n = 44.** Needs targets with L = 46 in L42/Targets.lean (7_2, 7_5, 7_6 have upper bound 46;
   choose quandles with `research/exact/lean42/tools/quandle_*.py`), a run configuration with parts for
   n = 44, and a way to run lean44 on Actions: either a new workflow or a `dir` field in
   `lean42-enum.yml`. Ask the user before adding a workflow. Rough cost: n = 42 is 600-800 CPU-hours
   without the plane test; each step of 2 has cost about 5x, so n = 44 is several thousand CPU-hours
   without the plane test, roughly half with it.

## Build
* With this container's `.lake` (copied from lean42): `lake build L42 search42 check42`.
* Fresh container, no Mathlib: `cd ci && lake build L42 check42` (same sources, `srcDir = ".."`).
  Toolchain notes: `research/exact/lean42/RESUME.md` section 1.
* Fast check of one file: `lake env lean L42/SP/Plane.lean` (needs its imports built).
