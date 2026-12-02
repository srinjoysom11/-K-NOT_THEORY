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

## GW3 window sweep (PARTIAL, paused)

Parameters of the search: `lo` (GW3 window start), `hi` (window end), `lim` (state budget). `shortest_found`
(L42/SP/Main.lean) is stated for every `lo`, `hi` and `lim`, so every setting is complete for the shortest
word. The theorem gives existence only; the byte comparison of the words is the empirical check.

Runs: `search42` (ci), four parts in parallel on 4 cores, wall seconds per part, `n = 30`, split 8, M 4,
plane off, aotp off. Base is `lo = 8`, `hi = n/2 + 2 = 17`, `lim = 100000`.

| n | lo | hi | lim | part 0 s / nodes | part 1 s / nodes | part 2 s / nodes | part 3 s / nodes | sum nodes | words vs base |
|---|---|---|---|---|---|---|---|---|---|
| 30 | 8 | 17 (base) | 100000 | 48.7 / 1 843 940 | 23.2 / 781 166 | 47.5 / 1 763 644 | 27.5 / 853 107 | 5 241 857 | reference |
| 30 | 8 | 13 | 100000 | 352.4 / 21 938 429 | 200.6 / 11 117 167 | 338.0 / 21 042 261 | 209.9 / 11 557 076 | 65 654 933 | identical, 4 parts |

The base row reproduces `check42 30 0` byte for byte (stdout) and the node total of the earlier notes.
`hi = 13` is about 7 times slower in nodes and wall time than the base, so a smaller window is not useful.

Not measured yet (the sweep was paused): `hi` in {15, 19, 21}; `lo` in {6, 10, 12} at the best `hi`;
`lim` in {10000, 30000}; `n = 32` (parts 0-3); `n = 36` part 5; `n = 34`. No rule for `hi` in terms of `n`
has been fitted. `rcMain` in L42/Targets.lean is not changed.
