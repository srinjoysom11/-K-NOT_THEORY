# OPTIONS: L42 `Cfg` versus the u2rs command line

> **Update (end of M2).** The decisions are in `PROOF_PLAN.md`. The in-scope Rust option set is
> `-mstonly -noreduce -notour -tau 0 -threads 1 -aot -aotm -split S` (plus `-prime` for plane = 1 and `-aotp` with it,
> plus `-walk LO HI -gwv 1 -walkc 2 -w3ent 2 -w3nb 4 -w3inc 2 -gwlim L` when the walk window is on).
> `-tau 0` switches off both mirror cuts. `-notour` and `-notauleaf` are new options (default unchanged).
> Not in scope: `-face` (E1), `-plane4`, `-aotc` (E3), `-tau 1` (E2). Sections 4 and 5 below are the
> state of the investigation before this decision; the table in section 4 is superseded.


Status: M2 groundwork. Written from the code. Line numbers are for `u2rs/src/search.rs` as it stood at 13:25 (the file changed during this work; re-check before citing).
`gw3.rs` and `reducer.rs` were not changed.

Empirical status: see `l42diff_result.txt`. Summary: for the current code, the comparison with
the production-like Rust flags is NOT SAME. The Rust mirror cut (DMON8 tau) drops 7 L42 words at
N=24. See section 5.

## 1. Correspondence table

L42 side: `structure Cfg` (lean44/L42/Search.lean:459-472), `cfgOf` (lean44/L42/SP/Main.lean:14-16),
`main` (lean44/L42Main.lean:6-9, the argument order is `N split M r gwLo gwHi gwLim plane aotp face`).
Rust side: `parse` in u2rs/src/main.rs, `Cfg::new` in u2rs/src/cfg.rs.

| L42 field | L42 meaning | Rust option(s) | Rust code | Notes |
|---|---|---|---|---|
| `N` | word length | positional `N` | main.rs `c.n = args[1]` | Rust rejects N < 4, N > 48, odd N (main.rs:107). |
| `split` | split depth: node is a task when `H+T = split` | `-split D` | main.rs:74; clamp main.rs:128-133 | Rust clamps split to `[1, N-2]`. L42 does not clamp. Same value needed. |
| `M` | number of parts | `-part R M` (second value) | main.rs:75-78; driver.rs:21 | PARTITIONS DIFFER. L42: `key s % M = r` (Search.lean:804, 829-848). Rust: prefix index `t % part_m = r` (driver.rs:21). Single parts are not comparable; compare the union over all parts. |
| `r` | part index | `-part R M` (first value) | as above | same caveat. |
| `gwLo`, `gwHi` | GW3 window on letters left after the step (`fuel`) | `-walk LO HI` | main.rs:91-95; test search.rs update2 (`r1 >= walk_lo && r1 <= walk_hi`) | Rust `-walk` requires `-gwv 1 -walkc 2 -w3ent 2 -w3nb 4 -w3inc 2` and `-aot` (main.rs:~130). L42 has no such knobs. Off in L42 = `gwLo > gwHi`; Rust off = no `-walk`. |
| `gwLim` | state budget of gwDfs | `-gwlim L` | main.rs:102; used gw3.rs:526 (`w_states > gwlim`) | Budget semantics differ: L42 counts `cnt` per gwDfs call (`cnt > lim` returns "found"), Rust counts `w_states` and `w_cins`. Not identical. Only matters with `-walk`. |
| `plane` | DMON9 plane debt (prime knots) | `-prime` (with `-aot`, `-aotc`) | main.rs:49; step_prime_in search.rs:1984; owed_plane search.rs:705-712 | `-prime` always uses the Lemma 3 rule (`req = 4` when `p > mn && p < mx-1`), matching planeDebtC (Search.lean:311-316). `-plane4` is NOT the plane flag (see section 3). |
| `aotp` | per-plane travel bound (routeNeed) | `-aotp` | main.rs:67; used search.rs:772 inside aot_ok and pre1_ok, only when `prime` is also on | Rust `-aotp` does nothing without `-prime`. L42 `aotp` works without `plane`. Pairing needs `-prime`, so L42 `aotp=1, plane=0` has no clean Rust counterpart (UNKNOWN). |
| `face` | face test F1 (z = 0 runs) | `-face` | main.rs:60; step_face search.rs:2080-2104 | Rust `face_check` (search.rs:419) runs when `face || plane4`. The z = 0 reject inside it is not gated by `face` alone. |
| (always on) | travel bound aotOk | `-aot` | main.rs:44; gate search.rs update2 (`if self.c.aot && !self.aot_ok`) | L42 always runs aotStep (Search.lean:268, 330). Rust needs `-aot`. |
| (always on) | multi-site obligations in the travel bound (multiNeed) | `-aotm` | main.rs:45-48; gate search.rs:653 (`aotm && multi`) | Needed to match L42 multiNeed (Search.lean:248-258). |
| (always on) | DMON8 mirror rule tau | `-tau 1` | main.rs:64; gates search.rs upd_tau (~1455), leaf cut (~1769), tau_leaf_cut (~1202) | Rust default is `tau = 0` (cfg.rs `tau: 0`). L42 always runs tauStep (Search.lean:447, 507, 530). Must be `-tau 1`. BUT see section 5: the Rust tau also prunes mirror words. |
| (always on) | leaf tests DMON3-7 | none | leaf/full_ok/cyc_ok search.rs:1735, 1570, 1645 | `-cycleaf` adds an extra cyclic check (OFF). |
| (always on) | closing letter and DMON4/DMON5 | none | closing search.rs:1800 | |

Nothing in L42 corresponds to the following Rust-only settings. They must be OFF for the comparison:

| Rust option | Default | Effect in Rust | Where | Required setting |
|---|---|---|---|---|
| `-noreduce` | reduce ON (cfg.rs `reduce: true`) | leaf reducer drops words that have a shorter same-type polygon (`reducible` = 1) | search.rs leaf 1773-1785; reducer.rs:166-202 | OFF (`-noreduce`). L42 has no reducer. Reduce-ON Rust output is a subset. |
| `-notauleaf` | tauleaf ON (cfg.rs:142) | leaf cut `tau_leaf_cut` drops finished words with w > tauWord(w) | search.rs:1768-1769, 1196 | OFF (`-notauleaf`). Added by another agent in the working tree (main.rs:59). Not enough alone (section 5). |
| `-tauz`, `-tauax` | both default true | tauz: stair-only (search.rs:1493); tauax: ray obligation index in pre1 and need3 (search.rs:545, 794) | | Leave at defaults. They do not change L42 semantics on their own, but this is UNKNOWN. |
| `-stair` | OFF (sets `prime` too) | extra stair debts (`stair_step`, search.rs:376; owed_plane stair branch ~713-731) | | OFF. |
| `-aotc` | OFF | adds `cdef` (prime debts) to the travel bound (search.rs:769, 827) | | L42 aotOk has no cdef term (Search.lean:268-275). OFF unless shown equivalent. See section 4. |
| `-ax1d` | OFF | one-axis travel variant (search.rs:584) | | OFF. |
| `-crank` | OFF | crank obligations (`upd_crank` search.rs:1393) | | OFF. |
| `-cycleaf` | OFF | `cyc_ok` (search.rs:1645, gate 1765) | | OFF. |
| `-adapt 1` | OFF (adapt 0) | side choice by counts and dead prune (dfs search.rs:2194-2201) | | OFF gives parity-based sides (see section 3). |
| `-alt K` | 12 | side parity threshold, only with adapt 0 (search.rs dfs) | | ignored when adapt is 0 except parity below alt. |
| `-hk K`, `-hkw` | OFF | Held-Karp / hkw in tour_ok (search.rs:1013, 1044-1049) | | OFF. |
| `-pre1` | OFF | pre1_ok pre-filter (search.rs:2136; pre1_ok 789) | | OFF unless `-aotp`. |
| `-w3inc N` | 0 | incremental witness for walk (step_w3inc search.rs:2105) | | OFF unless `-walk`. |
| `-bfs B`, `-threads T` | 2000, all cores | reducer limit, parallelism | | `-threads 1` to keep counters deterministic. `-bfs` irrelevant with `-noreduce`. |
| `-tourcap` | parsed, unused | nothing | main.rs:71 | ignore. |

## 2. Always-on Rust pruning with no L42 counterpart (DANGEROUS)

These run without any flag. They prune nodes that L42 does not prune. Each must be shown sound
(a necessary condition that every L42 word satisfies), or the claim "Rust outputs every L42 word"
fails.

1. `tour_ok` (search.rs:992-1063; called from update2 when `nn >= 2`). Spanning-tree / Held-Karp
   bound over the head end, tail end and single sites. `mst_ok` returns false when the tree is
   longer than the remaining letters. A spanning tree bounds any path through those points, so
   the test is a valid lower bound. No L42 counterpart. Needs its own soundness lemma.
2. The walk (`-walk`) is a second bound. L42 has `gwOk` with the same window idea. Equivalence is
   not established (different Held-Karp and memo structures, see FUNCMAP).
3. `face_check` z = 0 reject, forced by `-plane4` even when `-face` is off (search.rs:419-460,
   2083-2087). L42 with `plane=1, face=0` has no such test.
4. The mirror cut (section 5). It drops words that L42 keeps. This is not a sound prune for the
   claim "Rust outputs every L42 word".
5. Leaf reducer (`reduce`, default ON). Drops words. Must be `-noreduce` for the comparison.

## 3. Options that are not what their name suggests

- `-plane4` is not the plane test. In Rust it (a) forces `face_check` to run (search.rs:2083,
  1649), and (b) widens `nlo`/`nhi` (search.rs:444-456) by `c-1` and `c+1` for each face run
  (search.rs:444, 1684). `nlo`/`nhi` are the lowest and highest levels of the polygon used as the
  range `[mn, mx]` of the plane debt (search.rs:735-760, plane_route_need). L42 has no such widening. On the
  test cases run so far, `-plane4` gave identical output with `-face` (see l42diff_result.txt, N=24).
- `-tau 1` is also needed by `tau_leaf_cut` only when `tauleaf` is on. With `-notauleaf` the leaf
  cut is off, but upd_tau still cuts (section 5).
- `alt` and `adapt`: L42 chooses the side by counts for `t >= 4` (Search.lean:819-827). Rust with
  `-adapt 0` picks the side by parity for `t < alt` (search.rs dfs). Both sides are complete, so
  the side choice changes order and pruning, not the completeness of the output. But the pruning
  is not identical, so this is a difference to record.

## 4. Pairing of the plane / aotp / face flags (answer to the coordinator)

- L42 `aotOk` has NO cdef term (Search.lean:268-275). So `-aotc` (cdef added to the travel bound,
  search.rs:769) is a Rust-only prune unless shown equivalent. Empirical test at N=24: removing
  `-aotc` from a `-prime -plane4 -aotc -face` run gave the same count (see result file). N=26 pending.
- L42 `aotpOk`/`routeNeed` (Search.lean:388-404) corresponds to Rust `plane_route_need` (search.rs:735)
  used in aot_ok only when `aotp && prime` (search.rs:772).
- L42 `face` = `faceFail` (Search.lean:483-488), Rust = `face_check` (search.rs:419).

Candidate Rust sets for the 4 mapped L42 triples (plane, aotp, face):

| L42 (plane, aotp, face) | Rust set (all with `-mstonly -noreduce -notauleaf -threads 1 -aot -aotm -tau 1 -split N -part R M`) | status |
|---|---|---|
| (0,0,0) | none | run |
| (0,0,1) | `-face` | run |
| (1,0,1) | `-prime -plane4 -aotc -face` | run (`-plane4` and `-aotc` UNKNOWN) |
| (1,1,1) | `-prime -plane4 -aotc -face -aotp -pre1` | run |
| (1,0,0) | none: Rust `-plane4` forces face | SKIP |
| (0,1,*) | none: Rust `-aotp` needs `-prime` | SKIP |

## 5. Result of the flag test: the Rust mirror cut is not an L42 prune

At N = 24 (split 9, M = 1, all three flags off) L42 gives 37 words.
With the current code, `-tau 1` gives 30 words, missing 7 L42 words. The 7 missing words are:

    eeeuunwwdsseeennwwsuwwdd
    eeeuuswwdnneeesswwnuwwdd
    eeuunwdsseennwnuusswdwdd
    eeuunwdsseennwnwuussdwdd
    eeuuunnddswsseennuwwswdd
    eeuuunnddwssseennwuwswdd
    eeuuuwnnddssseennwuwswdd

For each one, `tauWord(w)` (lean44/L42/Spec2.lean:24-38, tauWord at 34-36) is among Rust's 30 words, and `w > tauWord(w)`
(lexicographic, e=0 < w=1 < n=2 < s=3 < u=4 < d=5). So Rust keeps one word of each x-mirror pair and
L42 keeps both. The Rust tests that do this:

- `upd_tau` / `tau_dec` (search.rs:1454-1510 and 1130-1195). These run on prefixes.
- `tau_leaf_cut` (search.rs:1196-1250, leaf at 1768-1769). This runs on finished words.

Test results (scratch builds, outside the repo):
- current repo source, production-like flags: 30 words, 7 missing.
- same, with `-notauleaf`: 30 words, 7 missing. The leaf cut alone is not the cause.
- scratch copy with `upd_tau` disabled (the tau block at search.rs:1455 set to `if false`), with `-notauleaf`: 56 words, 0 missing, 19 extra. Superset as expected.
- older snapshot, leaf cut disabled only: 30 words, 7 missing. Old snapshot, `upd_tau` disabled only: 30 words, 7 missing.

So both mirror cuts independently drop the same 7 words. The coordinator's expectation that
`tau_leaf_cut` alone explains the gap is NOT confirmed. The `upd_tau` block also disables the ray obligation, so the
scratch "no mirror" build is weaker than L42 in the tau part. Expect SUPERSET, not SAME, for the tau cases.

Consequence: L42 keeps mirror pairs and Rust keeps one of each pair. Under the current design, the
claim "Rust outputs every word of L42" is false. This needs a decision from main (see the report).

## 6. Open questions

1. Is the intended Rust output the mirror-reduced set (one per pair)? If yes, the target claim should
   be "Rust = L42 modulo x-mirror" and the proof must show that the mirror reduction is sound.
2. `plane4` widening (`nlo`/`nhi`): what L42 quantity does it correspond to? UNKNOWN.
3. `-aotc` equivalence to L42 (no cdef term in aotOk): UNKNOWN, N=26 test pending.
4. Are `-tauz` and `-tauax` required for L42 equivalence? UNKNOWN (defaults used).
