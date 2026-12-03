# Proof plan: the Rust search outputs every word of the Lean search L42

Status on 2026-12-03. M0, M1 and M2 are done. M3 (refinement proof) and M4 are not started.

## Target

For a Lean configuration `cfg` (`N`, `split`, `M`, `r`, `lo`, `hi`, `lim`, `plane`, `aotp`; `face` off) and the
Rust run `rustOut cfg` with the options below:

    w ∈ (searchPart cfg).out  →  w ∈ rustOut cfg      (taken over all parts r, see "Parts")

With `L42.SP.Main.shortest_found` this gives: every minimal polygon of the knot class is in the Rust output.
A Rust run whose every output word passes `sepW` gives the lower bound of `check42`. The corollary in the style of
`no_short2` will be stated for the Rust output, and `#print axioms` must show only `propext`, `Classical.choice`,
`Quot.sound`.

## The in-scope Rust option set (decided in M2)

    u2rs N -mstonly -noreduce -notour -tau 0 -threads 1 -aot -aotm -split S [-prime [-aotp]]
           [-walk LO HI -gwv 1 -walkc 2 -w3ent 2 -w3nb 4 -w3inc 2 -gwlim L] -part R M

| L42 field | Rust option | remark |
|---|---|---|
| `N` | positional `N` | even, 4..48 |
| `split` | `-split S` | Rust clamps to `[1, N-2]` |
| `M`, `r` | `-part R M` | the partitions differ (see Parts) |
| `gwLo`, `gwHi` | `-walk LO HI` (needs `-gwv 1 -walkc 2 -w3ent 2 -w3nb 4 -w3inc 2`) | off in L42 = `lo > hi`; off in Rust = no `-walk` |
| `gwLim` | `-gwlim L` | the budgets count different things (L42 `cnt` per call, Rust `w_states`); to be proved |
| `plane` | `-prime` | the Lemma 3 rule; NOT `-plane4`, NOT `-aotc` |
| `aotp` | `-aotp` (needs `-prime`) | L42 `(plane=0, aotp=1)` has no Rust counterpart |
| `face` | none | out of scope (E1) |
| (always on in L42) `aotOk`, `multiNeed` | `-aot -aotm` | |

Why each fixed option:

* `-mstonly`: `main.rs` refuses to run without it. It selects the spanning-tree branch of the tour test.
* `-tau 0`: switches off both mirror cuts of Rust (`upd_tau` on prefixes and `tau_leaf_cut` on finished words).
  Rust then keeps both words of a mirror pair, as L42 does. L42's tau ray obligations are not used by Rust
  (a weaker prune, which is fine for containment). `-notauleaf` (new, default unchanged) switches off the leaf cut only;
  it alone is not enough (the prefix cut `upd_tau` drops the same words).
* `-noreduce`: the leaf reducer drops words that have a shorter polygon of the same type. L42 has no reducer.
* `-notour` (new, default unchanged): skips `tour_ok`, the spanning-tree / Held-Karp bound, which L42 does not have.
* `-w3ent 2 -w3nb 4 -w3inc 2 -gwv 1 -walkc 2`: mandatory with `-walk` (main.rs). They are the production walk
  settings; L42's `gwDfs` was written to mirror them. `-w3inc 2` (walk witnesses) has no separate L42 counterpart:
  to be checked in M3 (it can only skip a walk search whose result is known).

## Empirical gate (M2): result

`scaffold/l42diff.sh all` compares the word sets, union over parts (M = 2, split 8), n = 20, 22, 24, 26, 28, with the walk
off and on, for `(plane, aotp)` in `(0,0) (1,0) (1,1)`. Result: Rust ⊇ L42 everywhere; no L42 word is missing.
n = 20, 22: both sets are empty. n = 24: L42 37, Rust 56. n = 26: 108 and 168. n = 28: 467 and 712. Plane and aotp do not
change the counts at these lengths, so the plane/aotp rows test little. `scaffold/l42diff_result.txt` has the lines.

Re-run with `-notour` (n = 26 plane 1 aotp 1, n = 28 plane 0, walk on): same counts, still a superset.
n = 30 (split 8, M = 4, walk 8..17, lim 100000, all parts, one thread, in-scope options): L42 1715 words, Rust 2782, none
missing. Time: `search42` 61 s (part 0) + 120 s (parts 1 to 3) = 181 s; Rust 17.5 s (all four parts). The in-scope Rust run is
about 10 times faster than `search42` (single thread each), though it prunes less than the production Rust run.

Walk OFF (same options, no `-walk`), n = 30, all 4 parts, one thread: 397 s, the same 2782 words. That is 2.2 times
SLOWER than `search42` with its walk on (181 s). So the walk-off Rust run is not worth proving: the walk search
(`gw3.rs`, extension "E4: walk off" does not pay) must be in the first target, and the walk proof is needed
for the fast binary to replace `check42`.

## Parts

L42 part `r` is `{ w : key(w) mod M = r }` (key of the node at depth `split`). Rust part `r` is the set of prefixes
with index `t mod M = r` in the order of `collect_prefixes`. The partitions differ. The theorem is stated for the union
over all parts; the corollary needs only "there is a part r such that ...", which the union gives.

## Extensions (not in the target)

**E1. The face test (`-face`).** At n = 26 with `face = 1`: L42 108 words, Rust (otherwise in-scope options) 139,
19 L42 words missing. All 19 have a face in the cyclic polygon at the lowest level z = 0: a run of vertices at z = 0 whose arc
is at least 4 longer than the Manhattan distance of its end points. Rust `face_check` scans through the origin into the
other end; L42 `faceFail` scans on one side only. So the Rust test is stronger and valid by lemma F1 (cyclic polygon);
L42 is just weaker. The right statement: every L42 word with no cyclic lowest-level face is in the Rust output; minimal
polygons have no such face (F1). `scaffold/facefilter.py` implements the filter; `l42diff.sh` uses it for `face = 1` and then
finds no missing word.

**E2. The mirror reduction (`-tau 1`).** Rust keeps one word of each x-mirror pair. At n = 24 with `-tau 1` it
misses 7 of the 37 L42 words (for each, the mirror word `tauWord(w) < w` is in the Rust output). Sound for a lower bound if the
knot class is mirror closed and `sepW` is mirror invariant; the length is preserved. A proof needs `tauWord` facts from
`L42/Spec2.lean`.

**E3. `-plane4`, `-aotc`, `tour_ok`.** All three prune more than L42. `-plane4` (the widening of the level
range `nlo`/`nhi` of the plane debt by 1 on each face run, and the z = 0 face reject that it forces) removes 4 L42 words at n = 26
with the face test off:

    eeenunwwsseeednnwwsuuswwdd   eenuneesswwwndneesuuswwwdd
    eenuuneedsswwwnneesuswwwdd   nneesuuseeddwwwnuneesswwwd

None of them has a face. `-prime` alone (the L42 plane test) removes none. So `-plane4` assumes more than Lemma 3: it
assumes that the polygon reaches the levels `c - 1` and `c + 1` around each face run, an assumption of the C++
production runs (`-plane4`) that no Lean lemma covers yet. The counts of the old C++ runs that used `-plane4` therefore
rest on an unproved lemma. `-aotc` adds the plane debt `cdef` to the travel bound (no L42 counterpart). `tour_ok` is a
spanning-tree bound; it removed no L42 word at n <= 26 (checked before `-notour` existed).

## M1: the axioms are gone

All ten opaque functions are translated. `lean/axioms.txt`: `dfs`, `run_prefix`, `collect_prefixes`, `update2`,
`gwalk3`, `reducible`, `tour_ok` depend only on `propext`, `Classical.choice`, `Quot.sound`.
`FunsExternal.lean` has definitions (no axiom) for `abs`, `count_ones`, `trailing_zeros`, `Vec::clear`,
`panic_bounds_check`; `Proofs/StdSpecs.lean` proves they agree with Rust (abs overflows exactly on MIN; trailing_zeros is the
lowest set bit, 64 for 0; count_ones counts; clear gives the empty vector).
New Rust functions: `step_prune` (with `step_nf_ok`, `step_geom_ok`, `step_start_ok`, `child_count_ok`), `step_prime_in/out`,
`step_push`, `step_pop`, `step_face`, `step_w3inc`, `step_tests`, `collect_word`, `dfs_from` (tail recursion in place of the child
loop), `child_ok` family, `full_*`, `cyc_*`, `need3_*`, `ax1d_*`, `multi_need`, `wc_box`/`wc_entry`, `wg_*`, `wp_step`, the `prep_*`
functions. Aeneas patterns found: a Bool result must be built by assignments (`ok = false`), not by `if .. { a == b }` in
a `let` (Lean elaborates it as `Prop`); nested array writes with `&&` in the value need a helper; `u64::MAX`, `!0u64`
and shifts by `i32` are not accepted (use `shl1`, `shr64`, `win_mask`); a loop that calls a function which calls back
(`dfs` / `step_body`) must be a tail recursion. Speed: n = 30, one thread, production flags, part 0/1: 4.6 to 4.9 s
now against 5.7 to 6.2 s at commit e4bab208. No slowdown. `difftest.sh`: ALL IDENTICAL.

## M3: what comes next

Bottom up, as in `scaffold/FUNCMAP.md` (the map of each L42 function to the Rust one, with a grade). Order:
geometry and `allowed`; occupancy and undo; obligations; `aotOk`; `aotpOk`; the step functions above; `gwDfs`;
`leaf` tests and output; `dfs`; `run_prefix`. The first lemma to write is the abstraction relation between `search.Search`
and L42's `St`, and the invariants (array lengths, no overflow for N <= 46, `occ` restored after every step: `step_pop`
undoes `step_push`).

Remaining work, honest estimate: M3 is several thousand lines of Lean (the generated `Funs.lean` has 25,000
lines). Roughly 4 to 8 weeks of full-time work for one person who knows Aeneas; the walk search (`gw3.rs`, 1,300
lines with the Held-Karp tables) is about half of it.
