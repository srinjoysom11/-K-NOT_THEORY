# u2rs: the search U2 in safe Rust

`u2rs` is a port of the C++ lattice-knot search U2 (`dmon2/enum_u.cpp` on branch
`claude/dmon-experiments`, 2385 lines) to safe Rust. The goal is a sequential, safe-Rust kernel that
Aeneas can later translate to Lean. A copy of the C++ source is in `ref/enum_u.cpp` (unchanged), so the
two can be compared side by side. The Rust gives the same words and the same counters as the C++ for the
production flags.

## Build and run

    cargo build --release                      # binary: target/release/u2rs
    RUSTFLAGS="-C target-cpu=x86-64-v2" cargo build --release --target-dir target/v2   # portable build
    RUSTFLAGS="-C target-cpu=native"    cargo build --release --target-dir target/native
    g++ -O3 -march=native -std=c++17 -pthread -o ref/enum_u ref/enum_u.cpp             # the C++

The release profile is `opt-level = 3`, `lto = "fat"`, `codegen-units = 1`, `panic = "abort"`.
`main.rs` has `#![forbid(unsafe_code)]`; there is no `unsafe` anywhere, and no external crate.

Run (same words on stdout, same counters on stderr as `enum_u`; this is the production line of the
n = 42 run, U2, where the second `-walk` overrides the first, as in the C++):

    u2rs 34 -alt 4 -stair -tourcap 3 -aotc -aotm -face -plane4 -aotp -crank -adapt 1 -tourcap 0 \
         -mstonly -ax1d -hk 5 -hkw -cycleaf -tau 1 -tauz 1 -tauax 1 -walk 8 17 -gwv 1 -walkc 2 \
         -pre1 -w3ent 2 -w3nb 4 -w3inc 2 -walk 8 19 -part 3 32 -threads 1

Source of the flag set: `.github/workflows/dmon2-validate.yml` on `claude/dmon-experiments` (common
options `-alt 4 -stair -tourcap 3 -aotc -aotm -threads 4`, then the run options, then `-part R M -out`),
the run options in `research/exact/RESUME_SONNET.md` (U2 = F plus `-gwv 1 -walkc 2 -pre1 -w3ent 2 -w3nb 4
-w3inc 2`, then `-walk 8 N/2+2`) and the log line of `out/dmon2/U2_n42/*.log` on that branch.

## Flags

Supported (as in the C++): `-alt K`, `-adapt 0|1`, `-aot`, `-aotm`, `-aotc`, `-aotp`, `-ax1d`, `-prime`,
`-stair`, `-face`, `-plane4`, `-crank`, `-cycleaf`, `-tau 0|1`, `-tauz 0|1`, `-tauax 0|1`, `-mstonly`
(required), `-hk K` (K <= 8), `-hkw`, `-walk LO HI`, `-gwv 1`, `-walkc 2`, `-w3ent 2`, `-w3nb 4`,
`-w3inc 2` (the last four, and `-gwv`, are required with `-walk`), `-pre1`, `-gwlim S`, `-split D`,
`-part R M`, `-threads T`, `-out FILE`, `-bfs L`, `-noreduce`. `-tourcap C` and `-nomst` are accepted and
ignored (they only matter without `-mstonly`).

Left out (error "unknown option" or "requires ..."): `-slab`, `-noaxes`, `-nopsi`, `-aflags`, `-adaptr`,
`-adaptmaxr`, `-qb`, `-balz`, `-stiffx`, `-adapt 3..8`, `-tau 2`, `-tauord`, `-oracle`, `-tstat`, `-joint`,
`-jcap`, `-jmin`, `-jonly`, non-`-mstonly` tour search, `-walkx`, `-gwk`, `-w3fast`, `-w3turn`,
`-w3m2`, `-w3sched`, `-w3nb 0..3`, `-w3ent 0,1,3+`, `-w3inc 1,3`, `-walkc 0,1`, `-gwv 0,2`, `-gwgap`,
`-gw3let`, `-gw3h`, `-noaotm`, `-rejstats` (so the per-depth tables are not printed). Several of these are
marked EXPERIMENT (unsound) in the C++. They are not used by the production runs.

`-threads T` mirrors the C++ driver (see "The driver"). The default is the number of cores, as in the C++.

## Differential test

`difftest.sh` runs `ref/enum_u` and `u2rs` with the production flags (`-walk 8 N/2` first, `-walk 8 N/2+2`
last) and compares stdout and stderr byte for byte. Result (this machine, final version):

| n | part | threads | nodes | words | stdout | stderr |
|---|---|---|---|---|---|---|
| 24 | 0/1 | 1 | 39004 | 21 | identical | identical |
| 26 | 0/1 | 1 | 106819 | 26 | identical | identical |
| 28 | 0/1 | 1 | 395112 | 12 | identical | identical |
| 30 | 0/4 | 1 | 473369 | 15 | identical | identical |
| 30 | 1/4 | 1 | 485981 | 10 | identical | identical |
| 30 | 2/4 | 1 | 458264 | 13 | identical | identical |
| 30 | 3/4 | 1 | 444179 | 14 | identical | identical |
| 32 | 0/8 .. 7/8 | 1 | 827698, 964337, 832971, 763309, 861121, 894073, 924265, 893701 | 20, 44, 23, 25, 25, 34, 28, 49 | identical | identical |
| 28 | 0/1 | 4 | 395112 | 12 | identical | identical |
| 30 | 0/1 | 4 | 1836461 | 52 | identical | identical |

Rust `-threads 1` against Rust `-threads 4` (n = 30, all parts): identical words and counters. The node
totals agree with the numbers in `DMON_RESULTS.md` (39004 at n = 24, 395112 at n = 28, 1836461 at n = 30).
The stderr lines compared include `fulltests`, `nodes`, `closed`, `candidates`, `survivors`,
`tour_giveups`, `tau_*`, all `walk`, `w3 R1=...` and `w3inc` lines. I also ran three flag sets without
the production walk (n = 22, no `-ax1d`, `-adapt 0`, `-prime`, `-noreduce`, `-threads 2`): identical.
The port was identical at the first run; no difference was ever found, so there was no bug to fix.

## Benchmark

Machine: 4 cores, Intel Xeon @ 2.30 GHz (cloud VM), g++ 13.3, rustc 1.97. One process per core, four
parts at the same time, `-threads 1`, median of 3 runs (2 for n = 36), wall time; peak memory 13 MB for
both programs (18 MB for the C++ with 4 threads). The times in the first table were taken while the
machine was otherwise idle. Ratio = Rust time / C++ time. The three Rust builds are x86-64 (generic),
x86-64-v2 (the portable build that runs on GitHub runners) and native.

| n | parts | C++ sum of parts | Rust generic | Rust x86-64-v2 | Rust native |
|---|---|---|---|---|---|
| 30 | 0..3 of 4 | 3.87 s | 4.62 s (1.20) | 4.51 s (1.17) | 4.13 s (1.07) |
| 32 | 0..3 of 4 | 15.44 s | 18.37 s (1.19) | 18.44 s (1.19) | 17.25 s (1.12) |
| 34 | 0..3 of 4 | 64.87 s | 77.34 s (1.19) | 76.05 s (1.17) | 73.36 s (1.13) |

Per part, n = 34 (C++ / generic / v2 / native, seconds, ratio of v2 in brackets): part 0 16.72 / 19.83 /
19.36 / 18.65 (1.16); part 1 15.03 / 18.09 / 17.64 / 17.33 (1.17); part 2 16.18 / 19.41 / 19.35 / 18.65
(1.20); part 3 16.94 / 20.01 / 19.69 / 18.74 (1.16). Overall ratio at n = 30..34: 1.17 to 1.19
(portable build), 1.07 to 1.13 (native). That is inside the 1.3 limit.

Second run, while another process (a Lean build) used the CPUs (load average 4 to 7): n = 30 x1.09 / x1.12
(generic / v2), n = 32 x1.175 / x1.17, n = 34 x1.17 / x1.17, n = 36 (parts 0..3 of 4, C++ 127 to 145 s per
part) CPU-time ratio x1.15 to x1.22 for all builds. The wall times of that run (and the "native" n = 36
row) are not reliable because of the load. A last single n = 32 check after the final optimisation, still
under load 7: Rust 5.4 s against C++ 4.5 s for one part (x1.2); the instruction count of a small case fell
from 2.50e9 to 2.36e9 with the scratch-array change below.

Mode "one process, `-threads 4`" (n = 34, whole search) was measured once before the second run: C++ 31.0 s,
Rust 21.2 s (generic), 19.4 s (v2), 18.3 s (native). I do not trust this comparison (the C++ was slow in
this run, probably from competing load, because four C++ processes with one thread each take 16 s per
quarter). The mode was stopped on request and not repeated.

`bench.sh` rebuilds the three Rust builds and runs `bench.py` (jobs: n = 30, 32, 34, 36 with M = 4, and the
`-threads 4` mode).

What was optimised (the first version was x1.5 slower than the C++):

1. GW3 vector code. The C++ uses AVX2 int16 vectors (`w_prepBv`, `w_hv`, `ent_dist`). The Rust uses
   arrays of 4 x 16 `i16` lanes with fixed-count inner loops, branch-free `min`, and no `&&` in reduction
   loops, so that LLVM can vectorise them (SSE2 on the generic build). x1.52 to x1.20.
2. Scratch arrays (`Scr`, `Gw::msk/keep/ksz`) are fields of `Search`, not stack arrays that are zeroed on
   each call (the Held-Karp table alone was 8 KB per call). About 6 % fewer instructions.
3. Index masks (`& 63`) on the per-axis tables of `wc_pass`.

Not done: the remaining 15 to 19 % come from the walk search `w3_dfsc` and `w_hv` (bounds checks on `Vec`
accesses to `cinf`, `occ`, the hash tables, and 16-bit SSE2 code instead of AVX2 in the portable build). Removing
them needs fixed-size boxed arrays or `unsafe`; both would make the Aeneas translation harder.

## Where the Rust differs in structure from the C++, and why

* Globals (`N`, flags, `CX/CY/CZ`) are the struct `Cfg` and the functions `cx/cy/cz` (cell index to
  coordinate by shifts and masks). Reason: no global state; no 3 x 128 KB lookup tables. `ALLOWED` is a table
  in `Search`.
* Obligation lists are passed as an index `li` into `Search::pend` (the depth), not as `const int *`.
  Reason: a slice of `self.pend` cannot be held while `self` is borrowed mutably.
* `need3` returns `(tq, lo, hi)` instead of writing through optional pointers.
* `plane_step` returns the saved values; `face_check` returns `(ok, changed)`; `stair_step` returns a
  `StairSave`. No reference out-parameters.
* `step_body` and `dfs` have no `probe`/`trust` arguments (they belong to `-adapt 3..8`).
* `Stats` only has the counters that are printed without `-rejstats`.
* `std::unordered_set<uint64_t>` in the reducer is a hand-written open-addressing table with epoch stamps
  (`reducer.rs`). The hash function is the same, so the set of visited states is the same.
* `v16s` AVX2 vectors are `[[i16; 16]; 4]`; `hmin16` is a loop. No value ever leaves the range of
  `i16` (largest value about 16200).
* The `CinfClear` destructor is the wrapper `gwalk3` around `gwalk3_body`.
* The GW3 candidate walk pointer `w_cand` is the triple `(cand_row, cand_off, cand_len)` into `wi_c`.
* Stamp array `wg_ep` is no longer used to remove duplicates of the cells two steps before `Tl`; a linear
  search over at most 30 cells does the same (`w_f2`).
* Scratch arrays are fields (see optimisation 2); `thread_local` arrays do not exist.
* All loops are `while` loops over `usize`/`i32` counters. No iterator chains, no closures, no trait objects,
  no `HashMap`.
* The words are `Vec<Vec<u8>>`, sorted in the driver.

## The driver (outside the verified kernel)

`driver.rs` mirrors `main()` of the C++: `collect_prefixes(SPLIT)` fills the task list; each of `T`
workers owns its own `Search`, takes the next task index from an `AtomicUsize`, skips the indices
with `t % M != R`, runs `run_prefix`, and at the end merges its `Stats` and words into a `Mutex`
under which the totals are kept; at the end the words are sorted and printed. It uses `std::thread::scope`,
`AtomicUsize` and `Mutex` from `std` only. The kernel (`search.rs`, `gw3.rs`, `reducer.rs`, `cfg.rs`)
contains no thread, atomic, lock or `thread_local`, and no I/O; `main.rs` and `driver.rs` hold the command line,
the files and the printing. Why outside: Aeneas takes safe sequential Rust. What the driver's correctness rests
on: (1) every task index below `tasks.len()` is returned by `fetch_add` exactly once, so it is run by exactly
one worker; (2) a task depends only on its prefix (each worker starts a task with `start()` and the
per-call tables are keyed by epochs), so the result of a task does not depend on the worker; (3) the
statistics are sums and the output is the sorted multiset union of the words, both independent of the
order of the merge. `difftest.sh` checks this: Rust with 4 threads is identical to Rust with 1 thread and to
the C++ with 4 threads. The Lean statement should be about `run_prefix` for each task, plus a
list-level lemma that the union over all task indices (with `t % M = R`) is the output.

## Constructs that may still be hard for Aeneas

* Mutual recursion `dfs`/`step_body`, and the recursion `w3_dfsc` (termination needs a fuel or measure:
  depth is bounded by `N` and by the walk length `w_r`).
* Early `return` inside nested `while` loops (`update2`, `face_check`, `wit_genuine`, `gwalk3_body`): Aeneas
  handles it but the Lean output is large; restructuring with flags is possible.
* `Box<Search>` (one `Box::new` of a large struct), `Vec<[i32; 224]>`, `Vec<[[i16; 16]; 4]>`, arrays of arrays
  and whole-array copies (`self.cdef = svcd`, `self.gw.w_f = fl`), `Vec::fill`, `Vec::clear`, `Vec::push`,
  `Vec::with_capacity`. Fixed arrays in place of `Vec` would be simpler.
* Bit and arithmetic intrinsics: `count_ones`, `leading_zeros`, `trailing_zeros` (may need a loop or a
  small Lean lemma), `wrapping_mul` and `wrapping_add` in the hash functions (`reducer.rs`, `w_hc`,
  `w3c_memo`), `i16::abs`, `min`, `max`.
* Shifts with a variable amount (`1u64 << (cx + 32)`, `m >> (hb + 1)`), casts between `i32`, `u32`, `u64`,
  `usize`, `i16` (negative to unsigned wraps in `r as usize` only if there is a bug, but Aeneas will ask for
  a proof of range).
* Many `i32` additions with no overflow check in the source (release build): Aeneas inserts a proof
  obligation for every `+`, `-`, `*`; bounds such as "coordinates in -32..31" must be invariants.
* `Cfg` is copied into every `Search` (`c.clone()`); `Cfg` is plain data and has no `String`.
* `Stats` has a `[[u64; 5]; 57]` array.
* The reducer keeps `Vec<i32>` as a queue that grows by `push` (capacity is set once).
* Integer `%` and `/` on `i32` with possibly negative operands (`reducer.rs`, `full_ok`): Aeneas needs a
  proof that the divisor is not zero and that no overflow occurs.
* `std::mem::take`, `Option<String>` for the output path: only in `main.rs`/`driver.rs`, outside the kernel.
