# The Rust search through Charon and Aeneas

> **Update, end of M1.** The ten opaque functions are split and translated; there are no search axioms left and
> the std axioms are definitions. See `PROOF_PLAN.md` for the status, the option set and the next steps. The
> sections below describe the earlier state (10 opaque functions, 16 axioms) and the rewrite patterns; the plan
> of the proof is superseded by `PROOF_PLAN.md`.

Status on 2026-12-03. This note says what was translated, what had to change in the Rust, what stays
opaque, which axioms the Lean code uses, and how the equivalence proof would go. No proof has been started.

## What was done

The kernel of `u2rs` (`src/search.rs`, `gw3.rs`, `reducer.rs`, `cfg.rs`) is now a library crate
(`src/lib.rs`). The binary (`main.rs`, `driver.rs`) uses it. Threads and I/O are only in the binary.
`./aeneas.sh` runs Charon (`charon cargo --preset=aeneas --start-from crate -- --lib`) and then Aeneas
(`-backend lean -split-files`). It takes about 3 minutes.

Result: Aeneas translates the whole kernel with no error. The output is `lean/U2rs/Types.lean` (250 lines)
and `lean/U2rs/Funs.lean` (16,000 lines, 600 KB). The Lean project in `lean/` builds on Lean v4.36.0 with
the Aeneas Lean library (about 1 minute for `Funs.lean`, once Mathlib is built). The generated files are not
committed because of their size. They are deterministic; `./aeneas.sh` rebuilds them. See `lean/README.md`.

The Rust program is unchanged in what it computes. After all rewrites, `./difftest.sh` prints ALL IDENTICAL
(byte-identical output to the C++ `enum_u.cpp`, 24 cases). One quick timing at n=30, one thread, production
flags: 5.9 s before the rewrites (commit e4bab208), 6.2 to 6.6 s after. That is a slowdown of about 5 to 10
percent and needs a proper measurement. The likely causes are the tail recursions and the helper functions that
LLVM may not inline; see the list below.

## What Aeneas could not take, and what was done

Aeneas translates loops and recursion, but several constructs fail. Each was rewritten without changing
the computation.

| Construct | Aeneas error | Rewrite |
|---|---|---|
| `return`, `break`, `continue` inside a loop, especially nested | "Returns inside of nested loops", "Continue to outer loops", "Breaks to outer loops" | A flag (`ok`, `found`, `done`, `res`) in the loop condition. Functions: `w3_dfsc`, `wit_pass`, `wit_genuine`, `tau_dec`, `tau_leaf_cut`, `full_ok`, `cyc_ok`, `mst_ok`, `update2`, `gw_collect`, reducer. |
| A loop nested in a loop, both reading or writing `self.field[..]` (arrays in `Search`, `Vec<Ob>`, `Vec<[i32; N]>`) | "Unimplemented", "Not implemented yet", "Could not match the contexts", "Could not compute a loop fixed point" | The inner loop became a function of its own (`find_site`, `ob_fine`, `free_nbrs`, `prim_pick`, `prim_relax`, `hkw_take`, `hkw_insert`, `gw_dominated`, `gw_insert_keep`, ...). Reads through `self.obs[o]` or `self.ws[i][j]` in a loop go through small getters (`ob_cnt`, `ob_site`, `ws_get`, `ws_set`). |
| A loop that carries two values updated by `if c < best { best = c; pos = q }`, with a call in the body | "Could not compute a loop fixed point" | A tail recursion (`best_pos_from`). Other loops with early exit also became tail recursions (`find_site`, `obs_fine_from`, `keep_shift`, `pad_lanes`). |
| A recursive call inside a loop (`w3_dfsc` calls itself in a loop over its children) | Lean: "Could not prove ... to be monotone in its recursive calls" | The loop over the children became the recursions `w3_children` and `w3_root_children`. |
| A reference into a `Vec` held across a loop (`let ob = &self.obs[i]`) | "Could not match the contexts" | Copy the needed fields first. |
| One very large function (`gwalk3_body`, `update2`) | Aeneas ran out of memory or time | Split into phases: `gw_collect`, `gw_dominate`, `gw_entries`, `gw_sites`, `gw_finish`; `upd_curtain`, `upd_psi`, `upd_crank`, `upd_tau`. |
| A function with many independent branches (`step_body`) | Charon ran out of memory (exponential `translate_jump`) | Left opaque (below). |

`quick.sh f1 f2 ...` translates only the named functions (all others opaque, in a scratch copy). A check takes
10 to 60 seconds. This is how the rewrites were done one by one.

The marks `#[cfg_attr(charon, charon::opaque)]` only act when `aeneas.sh` sets `--cfg charon`. A normal
`cargo build` ignores them.

## What is opaque

Ten Rust functions are opaque. Aeneas gives each a type signature and an `axiom` in
`lean/U2rs/FunsExternal.lean`, and no body. The reason is the same for all: Aeneas takes more than 60 seconds
(or Charon runs out of memory) on the function as written. They have to be split into smaller functions in
the same way as the others.

| Function | Role | Remark |
|---|---|---|
| `Search::step_body` | one extension of the word, then the recursion | the main function; Charon runs out of memory on it (about 200 lines, 20 early returns). |
| `Search::leaf` | closed polygon: tests and output | |
| `Search::count_children` | child count for the ordering | |
| `Search::need3` | per-axis travel need | |
| `Search::full_ok`, `Search::cyc_ok` | cyclic tests of the finished word | translate alone in more than 60 s. |
| `Search::wit_genuine`, `Search::wit_pass` | walk witnesses (-w3inc) | |
| `Search::w_prep_bv`, `Search::wc_prep` | bit-vector set-up of the walk search | |

Because `dfs` calls `step_body`, the search tree itself is still opaque. `run_prefix` and `collect_prefixes`
are translated but depend on the axiom for `step_body`.

## Axioms in the generated code

`#print axioms` (file `lean/axioms.txt`) shows, besides `propext`, `Classical.choice` and `Quot.sound`:

- Rust standard library functions Aeneas has no model for: `core.num.I16.abs`, `core.num.I32.abs`,
  `core.num.U64.count_ones`, `core.num.U64.trailing_zeros`, `core.panicking.panic_bounds_check` (not used by
  the top-level functions), `alloc.vec.Vec.clear`.
- The ten opaque functions above.

Total: 16 axioms in `FunsExternal.lean`. `dfs`, `run_prefix` and `collect_prefixes` use `step_body`, `leaf`,
`count_children`, `I32.abs` (and `Vec.clear`). `update2` uses `need3`, `w_prep_bv`, `wc_prep`, `wit_genuine`,
`wit_pass`, `I16.abs`, `I32.abs`, `count_ones`, `trailing_zeros`. `gwalk3` uses the walk-search axioms and
`count_ones` and `trailing_zeros`. `reducer.Reducer.reducible` has only the three standard axioms.
The std axioms are easy to replace by definitions (`abs`, `count_ones`, `trailing_zeros`, `clear`); each
needs a short lemma that it agrees with the Rust meaning. The ten search axioms need the rewrites above.

## Plan for the equivalence proof

Be clear about the gap. `u2rs` is a port of the C++ program `enum_u.cpp`, not of the Lean search `L42`
(`research/exact/lean44/L42`). The two share the idea (enumerate normal-form words, prune with obligations)
but not the code: `u2rs` has the walk search (GW3), the leaf reducer and the Held-Karp bounds, which `L42`
does not. The goal is: if `u2rs` finds no word at length n (or only the words in a list), then `L42`
finds the same. This needs three parts.

**(a) A Lean model that mirrors the Rust structure.** Write by hand, in plain Lean, the search as a
function on a state record: head and tail letters, obligations, counters. Use the same case structure as
`step_body` and `update2` but with Lean lists and `Nat`/`Int`. No arrays, no overflow. About 1,500 lines
(the Rust kernel is 3,800 lines; the model drops the scratch arrays and the speed tricks).

**(b) The Aeneas output refines the model.** For each Rust function `f`, prove: `f s = ok s'` and
`s'` represents the model step of `s`. Needed invariants: array lengths (`MAXN`, `PW`, `NS`); indices in range;
no overflow of `i32` and `usize` on reachable states (a bound `n <= 56`, coordinates within 64); the epoch
stamps in the hash tables (`gh_ep`, `wg_epc`) never wrap in a run; `occ` and `cinf` are the occupancy of
the current word (restored on return from every step). The first four are routine and can be shown with
Aeneas' `progress`/`scalar_tac` tactics; the last needs a loop invariant for each undo. This part is the
largest by effort: about 6,000 to 10,000 lines, because `Funs.lean` has 16,000 lines and most functions
need a lemma. The ten opaque functions must be translated first, or their behaviour stated as hypotheses.

**(c) The model is complete with respect to `L42`.** Show that each prune of the model never removes a word
that `L42` accepts (the bounds are admissible): the aot bound, the tour bound (spanning tree, Held-Karp,
`hkw`), the walk relaxation (GW3), the tau rule, the crank and face tests, the PSI site. The paper
`research/exact/paper` argues these on paper (the DMON tests); the Lean proofs for `L42` cover only the
normal form and the obligation test. Each new bound needs a lemma of the form "if a closed polygon
extends this word, its length is at least B". About 3,000 lines for the bounds already in `L42`'s
language, more for GW3 and Held-Karp, which `L42` has no counterpart for. This is the part with real
mathematical content, and it should be done on the model, not on the Aeneas output.

**Alternative: certificates.** Instead of proving the Rust, let it emit a witness for each pruned subtree
(for example, the obligation set and the bound that cut it) and let `check42` recheck the witness cheaply. The
soundness proof is then only about the checker, which is small. This suits the tour and walk bounds
(a witness is a path or a spanning tree of known length) and the leaf tests. It does not suit the
enumeration order itself (completeness of the word enumeration), which would still need (b) or (c)
for the top level. A mixed plan is likely best: certificates for the bounds, a proof of the traversal.

## Next steps, in order

1. Split the ten opaque functions (`step_body` first; it can be cut into prune tests, state update, tests,
   recursion, undo).
2. Replace the six std axioms by definitions with lemmas.
3. Measure the speed of the rewritten kernel properly (one thread, n = 36), and, if the slowdown is real,
   find which helper does not inline.
4. Write the model (a), then (c) for the bounds `L42` already has.
