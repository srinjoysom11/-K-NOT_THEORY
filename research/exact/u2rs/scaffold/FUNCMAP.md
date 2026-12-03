# FUNCMAP: L42 `searchPart` against the Rust u2rs kernel

Status: M3 groundwork, written from the code. Rust line numbers: `search.rs` as it stood at 13:25
(it changed during this work; re-check). `gw3.rs` and `reducer.rs` are unchanged since 12:59.
L42 line numbers: `lean44/L42/Search.lean`. A line marked "not reached" is not called from
`searchPart`. The options that switch Rust code on are in `OPTIONS.md`. Read that file first.

Important: the Rust kernel is NOT equal to L42 on the current code. It also drops mirror words
(OPTIONS.md section 5). The mapping below describes the code paths, not an equality of outputs.

## 0. Entry, the search loop, and the split

| L42 | L42 line | Purpose | Rust | Rust line | Grade |
|---|---|---|---|---|---|
| `searchPart` | 859 | start with occ = {ORG}, one-vertex state; run `dfs` with fuel N; return Acc | `Search::new` (search.rs:224), `start` 2214, `run_prefix` 2253 | | easy |
| `dfs` | 829-857 | extend head or tail by letters 0..5 in that order; undo occ; split test; gw test; recurse with fuel-1 | `dfs` 2186, `step_body` 2158, `step_prune` 1918, `step_push` 2019, `step_pop` 2054, `step_tests` 2131 | | hard (undo + invariant) |
| `chooseSide` | 819-827 | side with fewer cheap letters; 2 = dead; parity for t < 4 | `dfs` side rule 2194-2201 (parity for t < alt, counts only with adapt 1), `count_children` 1841 | | medium |
| `Acc` | 796-801 | nodes, out, gwCalls, gwDead, gwStates | `Stats` search.rs:71-89 | | easy |
| `key` | 804-805 | base-7 key of the word of a node; split part = key mod M | driver.rs:21 uses prefix index instead | | easy (but partitions differ) |

Order of children: L42 tries d = 0,1,...,5 in `foldl` (829-857). Rust `dfs` loop `while d < 6` (2194-2210). Same order.

Split: L42 closes a node at `H + T = split` and keeps it only when `key % M = r` (837-838). Rust
`collect_prefixes(depth)` (2266) collects the prefixes at depth `split`; the worker keeps task t when
`t % part_m = part_r` (driver.rs:21). Different partitions.

## 1. Geometry and encoding

| L42 | line | Purpose | Rust | line | Grade |
|---|---|---|---|---|---|
| `NS`, `ORG` | 44-45 | table size 64*64*32; origin code 32+64*32+4096*3 | `NS`, `ORG` cfg.rs:4-5 | | easy (same numbers) |
| `cx`,`cy`,`cz` | 47-49 | coordinate of packed p | `cx`,`cy`,`cz` cfg.rs:21-35 (int32) | | easy |
| `rv` | 52 | opposite letter | inline in `step_body` (`au = d>>1`), `rv` as `d ^ 1` | | easy |
| `mv` | 56-65 | step by letter d | `DELTA` cfg.rs:6 = [1,-1,64,-64,4096,-4096] (same as L42) | | easy |
| `back` | 68 | step against d | `pp`/`lt` arithmetic | | easy |
| `mdist` | 73 | Manhattan distance | `mdist` cfg.rs:44 | | easy |
| `allowedB`, `allowedTab`, `allowed` | 79-86 | the cell set: z>0 or (z=0,y>0) or (z=0,y=0,x>0); |x|,|y|,z <= 24 | `is_allowed` search.rs:311, `allowed` array | | medium (the table is checked by the box) |
| `occAt`, `occ'` | 88-91 | occupancy with the new vertex | `occupied` search.rs:307 | | easy |
| `Cnt`, `Cnt.inc`, `cntOk` | 96-105 | letter counts per axis; the bound x >= y >= z and N | `cnt[q]` in Search; `cntOk` inlined in `step_prune` (1918) | | medium |

Encoding: L42 `p : Nat`, moves +1, -1, +64, -64, +4096, -4096 (mv). Rust `i32`, same constants
(cfg.rs:6). Rust occ: `occ[p] : u8/bool` (`occupied` search.rs:307-309); L42 `occ : Array Bool`.

## 2. State

| L42 field | Rust | Notes |
|---|---|---|
| `St.H`, `St.T` | `nh`, `nt` | head and tail letter counts |
| `hp = v_H..v_0`, `tp` | `pp(k)` for k in [-nt, nh] (search.rs:299-301, pb with OFS) | L42 lists newest first; Rust indexed by k |
| `hd = w_{H-1}..w_0`, `td` | `lt(k)` (search.rs:303-305, lb with OFS) | letters, positive k head, negative k tail |
| `St.c` (Cnt) | `cnt[0..2]` | |
| `St.pend : List Ob` | `pend[t][k]` (index into `obs` table) and `npend[t]` | Rust stores obligations as indices; `obs[oi]` holds sites (`ob_cnt` 1251, `ob_site` 1256, `ob_c1` 1261) |
| `St.tau` | `tst[t]` (update2 / upd_tau 1454) | tau state per depth |
| `Ob := List Nat` | `Ob` struct search.rs:20-30 (`ob_masks` 29) with count and site masks | L42 list is the set of sites; Rust keeps coordinate bitmasks `nxb/nyb/nzb` (update2 1511) |
| `Cfg` | `Cfg` cfg.rs:60-125 | see OPTIONS.md |

## 3. Obligations

| L42 | line | Purpose | Rust | line | Grade |
|---|---|---|---|---|---|
| `curtainOb` | 146-153 | curtain sites of an axis window; none = satisfied, some [] = dead | `curtain2` | 463 | medium |
| `firstOnAxis`, `addCurtain` | 156-177 | find the letter on the same axis; add the curtain obligation | `upd_curtain` | 1328 | medium |
| `cornerSite`, `addCorner` | 179-190 | DMON7 corner site and its obligation | `upd_psi` | 1364 | medium |
| `usable`, `avail` | 192-199 | free allowed neighbours of a site | `free_nbrs` | 1296 | easy |
| `fine` | 201-205 | an obligation has a site within reach and with two usable neighbours | `ob_fine` | 1310 | medium |
| `spanNeed` | 207-221 | span-based walk bound per axis | no direct twin; `need3` 533 gives per-axis lo/hi | | medium (different form) |
| `oblOk` | 223-227 | all pending obligations fine and span test with >= 2 obligations | `obs_fine_from` | 1266 | medium |

Structural difference: L42 `oblOk` checks `fine` for each obligation and the span test
`spanNeed`. Rust `obs_fine_from` (1266) checks `ob_fine` per obligation. The Rust span-type test
is inside `need3`/`aot_ok` instead. A proof must show these are equivalent on the obligations
that survive, or that the Rust test is at least as strong.

## 4. Travel bounds (DMON5)

| L42 | line | Purpose | Rust | line | Grade |
|---|---|---|---|---|---|
| `trav` | 237 | least travel on one axis | `trav` in need3 / `trav` helper | 533+ | easy |
| `sglRange`, `minTrav`, `multiNeed`, `axNeed` | 240-263 | axis range over single sites; min over one site per multi-site obligation | `need3` 533 with `aotm` path at 653 | | hard (per-axis loops) |
| `evenUp` | 265 | round up to even | `& !1` in aot_ok (`(cnt + t + 1) & !1`, 774ish) | | easy |
| `aotOk` | 268-275 | total travel test: x + y + z <= N | `aot_ok` 761 | | medium |
| `aotStep` | 330 | aotOk or aotOkP by pln | `aot_ok` with `cdef` term under `aotc` (769, 827) | | medium (see OPTIONS 4) |

## 5. Plane debt (DMON9, `plane`)

| L42 | line | Purpose | Rust | line | Grade |
|---|---|---|---|---|---|
| `crossL` | 288-291 | count consecutive pairs crossing mid-plane p+1/2 | `owed` 318 (crossing counts `crs`) | | medium |
| `lmin`, `lmax` | 293-300 | extremes of a list | `nlo`/`nhi`/`cmn`/`cmx` | | easy |
| `owe` | 303 | crossings still owed | `owed` / `owed_plane` 705 | | easy |
| `sumI` | 306-309 | sum over planes | loop in `owed_plane` caller | | easy |
| `planeDebtC`, `planeDebt` | 311-319 | debt per axis from the placed chain; 4 if lo < p and p+1 < hi | `owed_plane` 705-712 (req 4 if p > mn && p < mx-1) | | medium |
| `aotOkP` | 321-328 | travel test with debts dx,dy,dz | `aot_ok` with cdef (`aotc`) | 769 | medium (Rust-only under -aotc) |

## 6. Per-plane travel bound (`aotp`)

| L42 | line | Purpose | Rust | line | Grade |
|---|---|---|---|---|---|
| `swc`, `routeCr` | 353-358 | crossings forced by route c0 -> x -> y -> ct | `plane_route_need` 735-759 (`r0`, `r1` terms) | | medium |
| `owedP` | 360-363 | owed crossings with the n4 flag | `owed_plane` 705 | | easy |
| `routeTot` | 365-368 | not reached (defined, used only in comments) | | | |
| `routeSum` | 370-379 | the two route sums (l,h) and (h,l) in one pass | `plane_route_need` loop | 735 | hard (pair of sums) |
| `routeNeedC`, `routeNeed` | 381-391 | min of the two route sums | `plane_route_need` return `min(tot0, tot1)` | 757-758 | medium |
| `aotpOk` | 393-401 | travel test with the route bound | `aot_ok` with `aotp && prime` (772) and `pre1_ok` (789) | | hard |
| `aotStepP` | 403-406 | dispatch on `ap` | the gate `if self.c.aotp && self.c.prime` | 772 | easy |

## 7. DMON8 mirror rule (`tau`)

| L42 | line | Purpose | Rust | line | Grade |
|---|---|---|---|---|---|
| `letAt` | 418-420 | letter i of the word from placed parts | `lt`/`pp` | 299-305 | easy |
| `cmp0` | 422-427 | k = 0 comparison (first x-letter) | `tau_dec` k == 0 branch | 1130-1195 | medium |
| `cmpK` | 429-436 | k >= 1 comparison | `tau_dec` else branch | 1130-1195 | medium |
| `tauCmp` | 438-442 | the decision 0/1/2 | `tau_dec` returns -1/0/1 | 1130 | medium |
| `raySites` | 444-445 | the ray obligation sites y=z=0, x > k | `upd_tau` ray loop | 1454+ | easy |
| `tauStep` | 447-457 | new tau state, ray obligation if 2 | `upd_tau` | 1454 | medium |

Difference that matters: L42 `tauStep` only adds obligations. Rust `upd_tau` (via `-tau 1`)
also cuts prefixes (`tau_dec`), and `tau_leaf_cut` (1196) cuts finished words. Both drop
non-canonical mirror words that L42 keeps. See OPTIONS.md section 5. Any proof must treat this as a
separate, explicit step.

## 8. Local tests of a step

| L42 | line | Purpose | Rust | line | Grade |
|---|---|---|---|---|---|
| `Cfg` | 459-472 | parameters | `Cfg` cfg.rs | | easy |
| `faceBad`, `faceFail` | 483-489 | z = 0 run test (F1) | `face_check` | 419 (gate 2083) | medium |
| `headCheap`, `tailCheap` | 491-505 | cheap filters before a step (DMON4 partial, cntOk, distance) | `step_prune` | 1918 | medium |
| `headStep` | 507-528 | one head step: filters, curtain, corner, tau, oblOk, aotStepP | `step_body` + `step_face` 2080 + `update2` 1511 (curtain, psi, crank, tau, obs_fine, aot_ok, tour_ok, walk) | | hard |
| `tailStep` | 530-555 | same on the tail side | same as headStep | | hard |

Ordering of tests: L42 `headStep` runs cheap filters, then face, then DMON4, then curtain, corner,
tau, then `oblOk` and `aotStepP`. Rust runs `step_prune`, `step_prime_in`, then `step_face`,
`step_w3inc`, `pre1`, then `update2` in this order: curtain, psi, crank, tau, obs_fine, `aot_ok`,
`tour_ok` (Rust only), walk. The Rust order has `tour_ok` and the walk test that L42 lacks. Every
rejection must be sound, so the order does not change the set of accepted words.

## 9. GW3 walk (`gwOk`, `gwDfs`)

| L42 | line | Purpose | Rust | line | Grade |
|---|---|---|---|---|---|
| `bit` | 557-559 | 2^i table | inline | | easy |
| `px`,`py`,`pz` | 562-564 | coordinates shifted to naturals | `ux`-style | gw3.rs:~100 | easy |
| `Site`, `C3`, `Obl`, `GW` | 568-602 | records for the walk | `Gw` gw3.rs:75, `Obl` in `gw_sites` 1097 | | medium |
| `ad`, `d3`, `ux`,`uy`,`uz` | 604-609 | UInt32 distance | `ad`, `d3` in gw3.rs | | easy |
| `endD` | 614-616 | lower bound to the end b from an entry cell | `ent_dist` gw3.rs:277, `w_hc` 398 | | medium |
| `GW.hits` | 621-625 | obligations met by a step | `w_brow`/`wc_pass` | gw3.rs:261/494 | medium |
| `GW.hObl` | 627-639 | Held-Karp style bound from q | `w_hv` gw3.rs:309, `w_h` 356 | | hard |
| `GW.prune` | 641-644 | prune by hObl or end distance | `w3_dfsc` 524 (prune test) | | medium |
| `gwDfs` | 648-676 | DFS with memo (least k of dead), budget, early found | `w3_dfsc` gw3.rs:524 with `w3c_memo` 422 | | hard |
| `freeC`, `fmask`, `tw`, `legD` | 678-699 | free-neighbour masks, direction masks, leg bound | `wc_prep` 444, `w_prep_bv` 149 | | medium |
| `addU` | 701 | add to a list | gw3 list add | | easy |
| `gwOk` | 704-755 | builds the GW record, sorts obligations, keeps 6 smallest, runs hk table and gwDfs | `gwalk3` 795, `gwalk3_body` 1208, `gw_collect` 871, `gw_sites` 1097, `gw_finish` 1144, `gw_dominate` 976 | | hard |

Semantics. L42 `gwOk` returns true when some walk may exist (keep). Rust `gwalk3` returns true when
the walk is dead (`update2` returns false, search.rs:1559). The sense is inverted; the proof must
say so. L42 window: `gwLo <= fuel <= gwHi` (`fuel` = letters left after the step). Rust window:
`walk_lo <= r1 <= walk_hi` (search.rs:1558), `r1` = letters left after the step. Same.

Budget: L42 `cnt > lim` returns "found" (keep). Rust `w_states > gwlim` (gw3.rs:526) returns the
limit case. Check the sense before reuse.

Obligation cap: L42 keeps 6 obligations (`take 6`, line 719ish). Rust `GWKU = 6` (cfg.rs:20).

## 10. Leaf (finished word)

| L42 | line | Purpose | Rust | line | Grade |
|---|---|---|---|---|---|
| `firstFrom` | 758-762 | least u >= t with predicate, bounded | `find_cell` gw3.rs:822 | | easy |
| `leafOk` | 765-795 | DMON4, DMON5 (counts), DMON3 (vertices in allowed), DMON6 (cyclic curtain), DMON7 (corners) | `full_ok` 1570 (DMON checks), `cyc_ok` 1645 (-cycleaf only) | | hard (cyclic indices) |
| `countAxis` | in `Lean42.Spec` | letter count per axis | `cnt` at leaf | | easy |
| `closeLeaf` | 807-817 | close the walk with letter c; `leafOk`; add to out | `leaf` 1735, `closing` 1800, `full_ok` 1570, `tau_leaf_cut` 1196 (-tau), `reducible` reducer.rs:166 (-reduce) | | hard |

Structural: L42 `closeLeaf` checks the closing letter by `find?` over 0..5 (808-809). Rust
`closing` (1800) checks `mdist == 1`, then the letter (1800-1818). Equivalent in intent; not yet
checked case by case.

## 11. Rust-only code (no L42 counterpart)

| Rust | line | Kind | Must show |
|---|---|---|---|
| `tour_ok`, `mst_ok`, `prim_pick`, `prim_relax` | 992, 1064, 1091, 1104 | pruning (ALWAYS ON) | sound lower bound (MST <= any path) |
| `hk_len`, `hkw_*` | 841-990 | pruning (`-hk`, `-hkw`; OFF) | not reached when OFF |
| `reducible` (reducer.rs:166-202) | leaf 1773 | word filter (default ON) | off with `-noreduce` |
| `tau_leaf_cut` | 1196 | word filter (`-tau` and not `-notauleaf`) | off only with `-notauleaf`, and NOT sufficient (OPTIONS 5) |
| `upd_tau` / `tau_dec` | 1130, 1454 | prefix cut (`-tau 1`) | not in L42; needs its own argument or removal |
| `face_check` forced by `-plane4` | 419, 2083 | extra face reject | OFF unless `-face` |
| `plane_step`, `plane_undo`, `stair_*` | 349-410 | bookkeeping under `-prime`/`-stair` | `-stair` OFF; `-prime` = L42 plane |
| `upd_crank`, `crank_row`, `curtain` extras | 393-515, 1393 | `-crank` | OFF |
| `cyc_ok` | 1645 | `-cycleaf` | OFF |
| `pre1_ok` | 789 | `-pre1` pre-filter | OFF unless `-aotp` (then needed) |
| `step_w3inc`, `gw3.rs:1215` | 2105, gw3 1215 | `-w3inc` incremental witness | OFF unless `-walk` |
| `count_children` + adapt side rule | 1841, 2194 | `-adapt 1` | OFF; default parity side |
| `ray_full_check` | gw3.rs:836 | walk ray check | with walk only |

## 12. Suggested proof order (leaves first)

1. Encoding lemmas: `mv` vs `DELTA`, `cx/cy/cz` vs coordinates, `rv`, `mdist` (section 0-1).
2. Counts: `Cnt.inc`, `cntOk`, the Rust `cnt` arrays (section 2).
3. Pure arithmetic: `evenUp`, `owe`, `swc`, `routeCr`, `sumI`, `lmin`/`lmax`, `trav`, `sglRange`.
4. Obligation primitives: `curtainOb`, `addCurtain`/`upd_curtain`, `cornerSite`/`upd_psi`, `avail`, `usable`, `fine`/`ob_fine`.
5. Travel bounds: `spanNeed` / `need3`, `axNeed` / `multiNeed` / `minTrav` (aotm), `aotOk` / `aot_ok`.
6. Plane debt: `planeDebtC` / `owed_plane`, `aotOkP` (plane, with the cdef question open).
7. Route bound: `routeNeed`/`routeSum`/`aotpOk` / `plane_route_need`, `pre1_ok` (aotp).
8. Mirror rule: `cmp0`, `cmpK`, `tauCmp` / `tau_dec`, `tauStep` / `upd_tau`. Start here with the mirror-cut question.
9. Face: `faceFail` / `face_check`.
10. Local step: `headCheap`/`tailCheap` / `step_prune`, then `headStep` / `tailStep` / `step_body` with undo (`step_push`, `step_pop`).
11. Walk: `gwOk` / `gwalk3`, `gwDfs` / `w3_dfsc`, with memo and budget.
12. Leaf: `leafOk` / `full_ok`, `closeLeaf` / `closing`, then the reducer if reduce is on.
13. Driver: `dfs` / `step_body` recursion invariant, `searchPart` / `run_prefix` and the part split.

## 13. Global invariants the Rust state must satisfy

- `NS = 64*64*32`; every position p used is in `[0, NS)`; the Rust accesses `occ[p]`, `allowed[p]`
  must stay in range. `pp`/`lt` index `OFS + k` with `k` in `[-nt, nh]`.
- `nh + nt <= n`. Leaf runs at `r == 1` (dfs 2186).
- `cnt` counts: `cnt[0] + cnt[1] + cnt[2] = nh + nt` (letters placed).
- `pend[t][k]` and `npend[t]` have `npend[t] <= PW` (`PW = 4*MAXN`, cfg.rs:10) and index `obs` in range.
- `obs[oi]` site lists have length `<= 4` or the chosen bound (`ob_cnt`, 1251).
- No overflow: coordinates in `[-32, 31]` for x,y and `[-3, 60]` for z (cx/cy/cz), so `i32` is safe.
- `aot_ok` returns the same bound as L42 `aotOk` on the same obligation list (modulo the open cdef term).
- Undo: after `step_body` returns, `occ`, `nh`, `nt`, `pend`, `npend`, `tst`, `cnt`, `gw` scratch are
  restored. `step_pop` must invert `step_push` exactly. `plane_undo` and `stair_undo` invert their steps.
- The walk scratch (`gw.ghh`, `gw.gct`, `w_cl`) is cleared before the next call (`gwalk3` 795-805
  resets `w_ncl`).
- The Rust counters (`st.nodes`, `ntest`, ...) are NOT compared. L42 counts nodes differently.

## 14. Rust-only paths to show unreachable when the extra options are off

Listed in section 11. In short, with `-aot -aotm -tau 1 -noreduce -notauleaf -threads 1` and no
`-walk`, `-prime`, `-aotc`, `-aotp`, `-pre1`, `-face`, `-plane4`, `-stair`, `-crank`, `-cycleaf`,
`-adapt`, `-ax1d`, `-hk`, `-hkw`, `-w3inc`:

- `tour_ok` / `mst_ok` / `hk_len` are still reached (always on). They must be proven sound, not
  unreachable.
- `upd_tau` / `tau_dec` are reached with `-tau 1`. They drop mirror words (not sound for "every L42
  word"). This is the blocking item.
- `gw3.rs` (all of it) is unreachable without `-walk`.
- `reducer.rs` is unreachable with `-noreduce`.

## 15. Difficulty grade summary

- Hard: `dfs`/`step_body` (undo invariant), `headStep`/`tailStep` (order and many tests), `gwDfs`,
  `gwOk` (Held-Karp table, sort, cap), `routeSum`/`aotpOk`, `leafOk` (cyclic indexing), `closeLeaf`.
- Medium: most obligation functions, `aotOk`, `planeDebtC`, `tauCmp`, `spanNeed`, `face`.
- Easy: arithmetic, encodings, `Cnt`, `key`, `trav`, the list helpers.
