# Sprint plan: finish the Aeneas proof (Rust output contains every L42 word)

Written 2026-12-04. Authority for details: `PROOF_PLAN.md` (target, in-scope options, findings 1-6,
proof pattern) and `scaffold/FUNCMAP.md` (L42 function -> Rust function). This file only splits the
remaining work into three surfaces that can be proved in parallel and says what each one must prove.

## The shape of the whole proof (read once)

The theorem is one-directional: **whenever L42 accepts, Rust accepts.** L42's search is a tree: at each
node it extends the walk at the head or the tail by a letter, runs tests, and recurses. Rust walks the
same tree, with the same side rule (`-alt 4 -adapt 1`), but its tests are weaker or equal, so it keeps
every node L42 keeps (and some more). We prove it node by node:

1. **Step lemma** (surfaces A and B): if L42's `headStep occ N s d R` returns `some s'`, and the Rust
   state is related to `(occ, s)` by `Rel`, then Rust's `step_body` for the same letter returns `ok` with
   a state related to `(occ', s')`. A step is: push the vertex, the cheap tests (done), then `update2`
   = obligation filter + curtain + corner + `obs_fine` + `aot_ok` + walk.
2. **Leaf lemma** (surface C): when the walk closes, L42's `closeLeaf` puts `w` in `out` only if
   `leafOk`; then Rust's `leaf` puts `w` in its output.
3. **Tree lemma** (surface C then the lead): by induction on fuel, `w ∈ (dfs L42).out` implies `w ∈ Rust
   out`, using the step and leaf lemmas, the side rule (`chooseSide` = Rust's counts, already proved as
   `count_children_L42`), and children as a *set* (Rust tries tail letters in the order 1,0,3,2,5,4).
4. The walk search (`gwalk3` against `gwDfs`) stays a hypothesis `WalkRel` until the owner chooses A
   (prove it) or B (check42 rechecks the cut subtrees). Nothing below depends on that choice.

## Rules for everyone (from PROOF_PLAN.md, non-negotiable)

- Work only in `research/exact/u2rs/lean/U2rs/Proofs/`, one new file per surface (named below), plus
  imports in `U2rs.lean`. Do not edit generated files (`Funs.lean`, `Types.lean`) or other agents' files.
- No `sorry`, `axiom`, `native_decide`, `bv_decide` in committed files. A lemma you cannot finish is
  stated as an explicit hypothesis of the theorem that needs it, never sorried.
- Build: `cd research/exact/u2rs/lean && export PATH=$HOME/.elan/bin:$PATH && lake build` (seconds once
  the base is built). One `lake build` at a time on this machine.
- Proof pattern that works (finding 6): unfold the generated function, `step*`, close goals with
  `simp only [..._post, alloc.vec.Vec.set_val_eq, Std.Array.set_val_eq]`, list lemmas, `omega` /
  `scalar_tac`. `clear` big structure equations before `simp`/`scalar_tac`. Split a function's
  postcondition into `PostA`, `PostB`, ... lemmas; one big conjunction times out.
- Look at goals with `lake env lean File.lean 2>&1 | grep -A3 '⊢'`.
- Commit your own files by path (`git add <your files>`), never `git add -A`. Report back after 45 minutes
  stuck on one lemma, with the goal state.

## Surface A: `update2` assembly (critical path) — file `Proofs/Update2.lean`

**Math.** `update2` (search.rs:1581) is a sequence of tests on the new vertex `nx`, each of which may
reject. L42's `headStep` (Search.lean:507) does the same tests in the same order except that Rust also
runs `tour_ok` (off: `-notour`), crank and tau (no-ops: crank off, `-tau 0`). For each test we already
have a one-directional lemma: filter loop `u2loop_spec`, curtain `upd_curtain_head/tail`, corner
`upd_psi_head/tail`, `obs_fine_from_spec`. What is missing is (1) the invariant the curtain lemmas need
and (2) chaining them.

**Do, in order.**
1. `LaOk s st` / `FaOk s st`: Rust arrays `la[axis]`, `fa[axis]` hold the last / first index on each
   axis at which the walk used a letter of that axis (the meaning of L42's `firstOnAxis` / `lastOnAxis`).
   Prove it is kept by `step_push` (new letter updates its own axis only) and restored by `step_pop`
   (use `push_pop_head/tail`). Then derive the hypothesis `hla` of `upd_curtain_head/tail` (via `foa_eq`).
2. `update2_head` / `update2_tail`: if `headStep occ N s d R = some s'` (resp. `tailStep`), `Rel s occ st`,
   `Inv`, `LaOk`, `FaOk`, and the two hypotheses `hAot : <aot_ok returns true>` (surface B supplies it)
   and `hWalk : WalkRel ...`, then `update2 ... = ok (true, s2)` and `PendRel s2 st'.pend`.
   Thread the state through the five calls; each call's `Post` gives the next call's precondition.
3. Frame part (finding 4 and 5): `update2` changes only `obs`, `nobs`, `npend`, `pend`, the masks,
   `cdef` (only if `fchg` or `zr4` changed). State it as `Update2Frame s s2`.

## Surface B: the travel bound `aot_ok` — file `Proofs/Aot.lean`

**Math.** The rest of the walk goes from the head `a` to the tail `b` and visits one site of every
pending obligation. On one axis, a walk from `ca` to `cb` that covers `[l, h]` makes at least
`trav ca cb l h = min((ca-l)+(h-l)+(h-cb), (h-ca)+(h-l)+(cb-l))` steps (go to one end, then the other).
L42 (Search.lean:226-275): `axNeed co a b pl` = start from `[min(ca,cb), max(ca,cb)]`, widen by every
single-site obligation (`sglRange`), take `trav` of that range, and raise it to `minTrav` of every
multi-site obligation (the best site of that obligation, widening the range by it). Then
`aotOk N c a b pl`: `L_q = evenUp(c_q + axNeed_q)` for q = x, y, z, and with DMON5 (final counts sorted
z <= y <= x) the test is `x + y + L_z <= N` where `y = max L_y L_z`, `x = max L_x y`.
Rust (search.rs:750 `need3`, 831 `aot_ok`): the same, from the per-obligation data `cnt` (number of
sites), `c1` (coordinates of the site when `cnt = 1`) and `cm[q]` (bitmask of the q-coordinates of the
sites, offset +32). Under the in-scope options `-ax1d` is off (so `need3_multi`, not `need3_ax1d`),
`-aotc` is off (no `cdef` term), and `l = (cnt + t + 1) & !1` is `evenUp(cnt + t)` for `cnt + t >= 0`.
`multi_need` returns `t0` when some site coordinate lies in `[l, h]`, else the better of the nearest site
below and the nearest above: that is exactly `minTrav`, because `trav` is monotone (it only grows when
`l` decreases or `h` increases), so among the sites below the window the nearest one is best.

**The one inequality to prove: Rust's need on each axis <= L42's `axNeed`.** Then Rust's `L_q <= ` L42's
`L_q`, and the sorted test is monotone, so L42 accepts => Rust accepts. Why the inequality holds:
`PendRel` gives, for every Rust obligation, an L42 obligation whose sites are a subset of the Rust
sites (Rust never has fewer sites). So (i) Rust's single-site range is contained in L42's (a Rust
single is an L42 single with the same site; an L42 single may be a Rust multi), hence Rust's base
`trav` <= L42's by monotonicity; (ii) for a Rust multi-site obligation, its `minTrav` over more sites and a
smaller range is <= the L42 counterpart's (monotonicity again); if the counterpart is an L42 single `{s}`,
then `s` is inside L42's range and the bound is <= L42's base `trav`. Prove `trav_mono`, `minTrav` over a
superset of sites, and `minTrav` with a smaller range as separate lemmas first (pure Int, no Rust).
Watch out: `tauax` defaults to true in Rust; `widen_from` treats `oi == rayidx` specially. Under `-tau 0`
no ray obligation is ever created, so show `rayidx` never equals a pending obligation index (or carry it
as an invariant in `Inv`).

**Do.**
1. Pure lemmas: `trav_mono`, `evenUp` = Rust rounding, `minTrav` monotone (sites superset, range subset),
   `sglRange` over related lists, the sorted test monotone in `L_x, L_y, L_z`.
2. `multi_need_spec`: Rust `multi_need m c0 ct l h t0` equals L42 `minTrav` of the sites whose q-coordinates
   are the bits of `m` (uses `MaskOk`), when `t0 = trav c0 ct l h`.
3. `need3_spec` (per axis `<=`), then `aot_ok_spec`: `Rel`, `PendRel`, `aotOk N c a b pl = true` ⟹
   `aot_ok s li nn = ok (true, s')`, `s'` = `s` except `aot_l`.
4. Only then `-prime` (`aotOkP`, with the plane debts `max (axNeed) d_q`) and `-aotp` (`aotpOk`).

## Surface C: leaves and the L42 side of the tree — file `Proofs/Leaf.lean` and `Proofs/TreeL42.lean`

**Math (pure L42 part, `TreeL42.lean`, needs no Rust).** These are statements about L42's `dfs`
(Search.lean:829) only:
1. **Children as a set.** The `foldl` over letters `0..5` collects outputs; the result's `out` is the
   union of the children's outputs, and `occ` is restored after each child. So `w ∈ out` iff `w` is in the
   output of some child. Prove: for any permutation of the six letters (in particular `1,0,3,2,5,4` for the
   tail), the union is the same set. Start with `w ∈ (foldl ...).out ↔ ∃ d < 6, w ∈ child d`.
2. **`t = 0, d = 4`.** Rust's `step_geom_ok` rejects `u` (letter 4) as the first letter; L42 does not
   reject it at once, so we need: no word in L42's output starts with `u`. Letters: e=0, w=1, n=2, s=3,
   u=4, d=5, `rv` swaps 0<->1, 2<->3, 4<->5. `leafOk` checks DMON4 `dir 0 < rv (dir (n-1))`: with `dir 0 = 4`
   this forces `rv(w_{n-1}) = 5`, i.e. `w_{n-1} = 4 = u`, so `v_{n-1} = v_0 - (0,0,1)` has z = -1, which is
   not `allowed` (DMON3, also checked in `leafOk`). Prove `w ∈ (searchPart cfg).out → w.head? ≠ some 4`,
   via a lemma that every word put in `out` by `closeLeaf` passed `leafOk`.
3. `chooseSide` returns 2 (dead) exactly when one side has no cheap letter; with `count_children_L42`
   this matches Rust's side rule. State the bridge lemma.

**Math (leaf part, `Leaf.lean`).** When one letter is missing, L42's `closeLeaf` (Search.lean:807)
finds the letter `c` with `mv a c = b` and adds `w = hd.reverse ++ c :: td` if `leafOk occ w pos`
(Search.lean:765): DMON4, DMON5, DMON3 on all vertices, the cyclic curtains (DMON6), the corners at
v_1..v_{n-1} (DMON7). Rust's `leaf c` (search.rs:1865) rebuilds `dirs`/`pos` from the state, then under the
in-scope options only `full_ok` (search.rs:1638) can reject: `-cycleaf` is off by default, `-tau 0`
skips `tau_leaf_cut`, `-noreduce` skips the reducer. Then it emits the word through the letter table `DC`.
Prove (1) `dirs` / `pos` built by `leaf` equal L42's `w` / `pos` under `Rel` (head part reversed, then
`c`, then the tail part); (2) `leafOk occ w pos = true → full_ok = true`, check by check (one direction:
`full_ok` may check less); (3) the emitted word is `w` read through `DC`. Also find where Rust computes
`c` (the closing letter) and show it is L42's `find?` result.

## Order and merge

A1 (LaOk/FaOk) first; B1 and C1 in parallel from the start. The lead (main session) writes the top
theorem `rust_contains_L42` once A2, B2, C (leaf + tree) are in, with `WalkRel` as a hypothesis, then
updates PROOF_PLAN.md "Resume at".
