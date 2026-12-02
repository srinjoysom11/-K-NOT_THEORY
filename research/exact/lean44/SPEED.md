# Speed of the L42 search: profile and experiments

Machine: 4 shared cores, one process per part. Wall times from `check42` (the binary before any change,
copied to `/tmp/check42.old`). Timing noise between runs is about 5 percent.

## Baseline (`check42 N R`, rcMain)

| N R | wall s | nodes | gwCalls | gwStates |
|---|---|---|---|---|
| 30 0 | 49.1 | 1 843 940 | 1 657 152 | 45 046 868 |
| 32 0 | 108.1 | 3 449 682 | 3 180 566 | 106 951 800 |
| 36 5 | 27.0 | 712 340 | 627 968 | 25 572 702 |

## Where the time goes (callgrind, `check42 24 0`, 19.3 G instructions)

* `gwOk` (GW3 test) is 76 percent of all instructions (inclusive). Of that, `gwDfs` (walk search)
  is 43 percent and the set-up of `gwOk` (lists, `hk` table, `e2`, `cand`) is about 32 percent.
* `GW.hObl` is called 4.9 M times for 1.46 M `gwDfs` states (about 3.3 per state).
* Obligations per `gwOk` call (n = 24, 65 536 calls that reach the walk): about 3.2 obligations with
  about 5 sites in total; `ent` has about 4.7 cells and `e2` about 12.
* About 32 M `malloc` calls; most are in `gwDfs` and in the list set-up of `gwOk`.
* The memo `Std.HashMap` is used linearly: `Raw.insert` makes no copy. The copies that do occur
  (`lean_copy_expand_array`, 474 k calls) come from `lean_array_push` in the list-to-array
  conversions of `gwOk`'s set-up.

## Experiments in a scratch copy (not committed)

A copy of the tree with a benchmark driver `expbench` (calls `searchPart` with the rcMain parameters
for one part). Times in seconds for part `30 0`, same counters as `check42` unless noted:

| variant | s | counters |
|---|---|---|
| baseline | 47.3 | same |
| `prune` with early exit (`hObl > T`, `endD > T` as Boolean tests) | 47.5 | same |
| memo lookup before `prune` in `gwDfs` | 52.3 | same (slower: memo lookups cost more than `prune`) |
| explicit loop over the six directions instead of a fold with a tuple (partial) | 46.9 | same |
| `prune` without the `endD` term | 49.5 | same |
| `prune` without the `hObl` term | 50.3 | same |

None of these reaches the 5 percent threshold. The `endD` and `hObl` halves of `prune` are each cheap
when the other one is present, so `prune` is not the bottleneck even though callgrind attributes
a large inclusive share to it.

## Open

The per-state cost (about 1 microsecond, roughly 4 000 instructions) is spread over the neighbour loop,
the memo, and the list set-up of `gwOk`. The next candidate is the set-up of `gwOk`, which runs once
per call (about 1.66 M calls for `30 0`).
