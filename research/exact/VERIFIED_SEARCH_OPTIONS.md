# Options for a verified fast search (C++ to Lean, Rust + Aeneas, certificates)

Written 3 Dec 2026. This is a research note, not a decision. Nothing in the repository was changed.

## 0. Summary

* **Proving the actual U2 C++ code correct: not possible today.** No tool turns C++ into Lean 4 with a
  trustworthy proof story. Tools exist for C (Coq/VST, Isabelle/AutoCorres, Frama-C), but U2 uses
  `std::vector`, `std::unordered_set`, `std::thread`, `<immintrin.h>` and `__builtin_*`. Those are exactly
  the parts these tools do not handle. (Section 1.)
* **Rust + Aeneas is real and in production use.** It extracts safe Rust to Lean 4. It was used by
  Microsoft for the Rust ML-KEM and SHA-3 code in SymCrypt (about 16.7 KLOC Rust, 237 KLOC Lean). It has
  no `unsafe`, no threads, and no model of `std::HashMap` that I could find. The current Aeneas main
  needs **Lean v4.36.0 and Mathlib v4.36.0**. Our toolchain is v4.25.2. (Section 2.)
* **The trust story of Aeneas is acceptable for this project.** We already trust compiled code: the
  hypothesis `CompCert3` says that the finite computation was run correctly. Aeneas replaces the Lean
  compiler by rustc and adds the Charon and Aeneas translators to the trusted base. (Section 2.4.)
* **Certificates are not a quick win here.** In SAT the checker is much cheaper than the solver. In our
  search the cost is in the pruning tests (GW3, Held-Karp), and a checker would have to redo them. No
  precedent for this exact shape was found. (Section 3.3.)
* **My ranking and first steps are in Section 4.** In short: run a two-week Aeneas pilot on the hot
  kernel (`gwOk`), and in parallel keep the Lean-side speed work of PLAN_LEN50 Phase 1. Decide at a gate.

What I could not do: three hosts were blocked in this session (`arxiv.org`, `aeneasverif.github.io`,
`lean-lang.org`). I read the Aeneas repository by a shallow clone instead, and used search snippets for
papers. Every such place is marked "(snippet)". Effort numbers for our project are my estimates, not
measurements.

## 1. C++ to Lean (or another prover)

### 1.1 Facts about U2 that matter

Read from `research/exact/dmon2/enum_u.cpp` on branch `claude/dmon-experiments` (2385 lines):

* includes `<thread>`, `<mutex>`, `<atomic>`, `<unordered_set>`, `<vector>`, `<string>`, `<immintrin.h>`;
* many `std::vector<unsigned long long>` tables with epoch counters;
* bit tricks: `__builtin_clzll`, `__builtin_ctzll`, `__builtin_popcountll`;
* about 60 command-line switches (`-hk`, `-face`, `-crank`, `-w3fast`, and more), some marked
  "EXPERIMENT (unsound)".

The Lean search is 5181 lines (`lean44/L42/*.lean` and `L42/SP/*.lean`).

### 1.2 Tool by tool

| Tool | Source language | Prover | Maturity | Fit for U2 |
|---|---|---|---|---|
| Aeneas + Charon | safe Rust only | Lean 4, Coq, F*, HOL4 | production use (SymCrypt) | not C++. See Section 2. |
| CompCert + VST | C (the Clight subset of C99) | Coq | mature, used for large C programs | no C++. No templates, no STL. CompCert's `clightgen` is license-restricted. |
| Frama-C / WP | C (ACSL) | SMT, Coq, Why3 | mature for C | C++ only through the plugin Frama-Clang, described by its authors as early-stage and incomplete. |
| AutoCorres + C parser | a C subset, sequential | Isabelle/HOL | mature (used for seL4). Public release 1.7 needs Isabelle 2020. | no C++. Output is Isabelle, not Lean. |
| Low* / KaRaMeL | you write F*, it emits C | F* | mature (HACL*, EverParse) | wrong direction. It extracts verified C from F*. It does not read existing C. |
| Scylla (C to safe Rust) | regular C | via KaRaMeL | "very experimental" by its own README | not usable on 2400 lines of C++. |
| CBMC, ESBMC | C and C++ | model checkers, no proof assistant | mature | They check bounded properties. They cannot prove our completeness theorem. ESBMC replaces the STL by hand-written models. |
| Cerberus (C semantics), cn | C | Coq / SMT | research | not searched in depth. I have no evidence that either handles C++. |
| C to Lean 4 translators from papers | C | Lean 4 | research prototypes (2026) | see below |

Details on the Lean-specific efforts found:

* A code-property-graph translator from C to a small Lean 4 core. On SQLite about 61 percent of functions
  translate without holes and about 25 percent are call-closed. It checks translations by execution, not
  by proof. (snippet of arXiv 2609.38237)
* `oss-proof` hand-translates C libraries into Lean and proves absence of undefined behaviour. The
  translation is trusted. Functional correctness is out of scope.
* LLM "skills" that convert C/C++ to Lean: they test by comparing outputs. That is testing, not proof.

### 1.3 Verdict

* There is **no** working C++ to Lean 4 tool whose output you can prove things about and trust.
* Even for C, the working chains go to Coq (VST) or Isabelle (AutoCorres), not to Lean. Our final theorem
  `shortest_found` lives in Lean 4 with Mathlib. We would have to restate the spec in a second prover.
* U2 uses templates and the STL implicitly (vector, unordered_set) and threads and AVX headers. All of
  these would have to be removed first. That is a rewrite, and then a C-subset proof is still not Lean.
* **Honest answer: proving the actual U2 code is not feasible.** A rewrite is needed in every case.

Sources:
* Frama-C and Frama-Clang: https://frama-c.com/fc-plugins/frama-clang.html and https://pub.frama-c.com/
* CompCert and VST: https://vst.cs.princeton.edu , https://en.wikipedia.org/wiki/CompCert
* AutoCorres: https://trustworthy.systems/projects/TS/autocorres
* KaRaMeL and Scylla: https://github.com/FStarLang/karamel , https://github.com/AeneasVerif/scylla
* ESBMC C++ and STL models: https://arxiv.org/pdf/2406.17862
* C to Lean 4 efforts: https://arxiv.org/pdf/2609.38237 , https://github.com/cla7aye15I4nd/oss-proof

## 2. Rust + Aeneas

### 2.1 State of the tool (read from the repository, commit dated 2 Dec 2026)

Repository: https://github.com/AeneasVerif/aeneas (clone of `main`, `README.md`, `backends/lean/`,
`tests/lean/`, `documentation/`).

* **What it does.** Charon (a rustc plugin) turns a crate into LLBC. Aeneas turns LLBC into a pure
  functional program. Mutable borrows become values plus backward functions, so there is no heap model.
  Each function is translated alone. (`documentation/aeneas-overview.md`)
* **Lean backend.** Called the most mature one, with partial functions, extrinsic termination proofs and
  tactics for monadic programs (README, "Backend Support").
* **Versions.** `backends/lean/lean-toolchain` is `leanprover/lean4:v4.36.0`. The lakefile requires
  Mathlib at tag `v4.36.0`. Charon is pinned by commit (`charon-pin`). Aeneas needs OCaml 5.
  A 2026 experience report notes that Aeneas, Hax, ArkLib and Mathlib move on independent Lean release
  tracks, which makes version drift a real cost. (snippet of https://arxiv.org/abs/2605.30106)
* **Stated limits of the safe subset** (README, "Targeted Subset And Current Limitations"):
  * `return` inside nested loops, and `break`/`continue` to an outer loop: not supported.
  * Instantiating a generic type with a `&mut` reference: not supported.
  * `unsafe` code: not supported. Concurrency: not supported. Both wait for separation-logic work.
* **Integer semantics.** Arithmetic is checked. Overflow, division by zero and out-of-bounds indexing
  give `fail` in a `Result` monad (`aeneas-overview.md`, section 2.1). A proof of the function therefore
  includes a proof that none of these happens. Wrapping, checked, saturating and overflowing operations
  have models (`backends/lean/Aeneas/Std/Scalar/*`). Leading zeros, rotate, bitwise and `pow` have files.
* **Library models** in `backends/lean/Aeneas/Std/`: `Array`, `Slice`, `Alloc/Vec` (with `IntoIter`),
  `Alloc/Boxed`, `Alloc/String`, `Core/*` (Option, Result, Cmp, Convert, Hash trait, Iter, Ptr, Atomic),
  `Range`, `RangeIter`, `RawPtr`. Tests in `tests/lean/` include Closures, Iterators, Traits, Loops,
  LoopsNested, Slices, Vec, VecIter, Bitwise, Hashmap, Avl, Bst.
* **HashMap.** I found **no** model of `std::collections::HashMap` in the standard-library directory.
  `tests/lean/Hashmap` is a hash map written by hand in Rust and verified. If a model is missing, Aeneas
  lists the missing items and the user writes the model (`-split-files`, README). For us the plan would be
  to avoid `HashMap`: use arrays with epoch stamps, as U2 mostly does already.
* **Closures and traits.** Test files exist for both. The Aeneas newsletter of March 2025 said closures
  and function pointers were under development then. I could not open it (host blocked), so I cannot say
  what is complete now. Check `tests/lean/Closures.lean` before relying on them. The hot loops of U2
  do not need closures.

### 2.2 Case studies and size

* **SymCrypt (Microsoft).** Complete Lean proofs for the Rust ML-KEM and SHA-3 code, which is in Windows
  insider builds. Specs follow the NIST standards. Agents write proofs, and Lean checks them. The
  blog gives no sizes and no effort numbers.
  https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/
* **Scaling paper (snippet).** "237 KLOC Lean development establishes safety, panic-freedom and functional
  correctness of 16.7 KLOC of Rust" for post-quantum suites, on x86-64 and ARM. That is a ratio of about
  14 lines of Lean per line of Rust. No person-months were reported in what I saw.
  https://arxiv.org/abs/2609.15648 (not fetched; figures from the search snippet only)
* **Runtime Verification experience report (May 2026).** Rust to Lean with Charon/Aeneas or Hax, plus AI
  provers, on Plonky3 and RISC Zero field arithmetic and FRI folding. Findings: AI provers help on
  some obligation classes, but specification design and invariant finding stay the bottleneck. It also
  documents Lean toolchain drift between tools. https://arxiv.org/abs/2605.30106 (snippet)
* **Other.** The Aeneas repository ships Curve25519, Avl, Bst, Hashmap proofs in `tests/lean/`.
  The libcrux ML-KEM C code is produced by a Charon, Eurydice, KaRaMeL chain
  (https://docs.rs/crate/libcrux-ml-kem/0.0.3/source/C-CODE.md). I did not check libcrux proof sizes.
* **Papers on the core translation.** ICFP 2022 (https://dl.acm.org/doi/abs/10.1145/3547647) and the
  borrow-checker soundness paper, ICFP 2024 (https://dl.acm.org/doi/10.1145/3674640).

Our search is different from these case studies. It is combinatorial and it has a deep mathematical
specification. The code is small (about 2400 lines in U2) but the correctness argument is long.
The SymCrypt ratio (14 to 1) is therefore only a rough guide for the refinement part, and says nothing
about the new normal-form lemmas.

### 2.3 How a Rust proof would connect to `shortest_found`

The existing Lean theorem says, for Lean functions `searchPart` and friends, that the returned set of
words contains a shortest polygon of every knot type. Aeneas gives, for each Rust function `f`, a Lean
function `f : args -> Result ret`. The link is a refinement lemma per function:

    theorem gw_ok_spec (args ...) (h : preconditions) :
        gw_ok args = .ok (GW.gwOk' args)        -- the existing pure Lean function

`gwOk'` is the existing definition in `L42/...`. Then the Rust `search_part` is shown to return the same
word list as `searchPart`, and `shortest_found` transfers. Two requirements:

1. The Rust code must follow the **Lean algorithm** (same tests, same order, same words). Then the
   refinement proof is structural: loop invariants, no overflow, array bounds. If instead the Rust
   code is a port of U2 with extra rules (face, crank, plane4, aotp, Held-Karp), then each extra rule
   needs its own mathematical lemma in `KnotClass` first. That work is needed on **every** path, since
   PLAN_LEN50 Phase 1 already lists it. Aeneas does not remove it.
2. The Lean version must match. Aeneas generated files import `Aeneas` and Mathlib at v4.36.0. Our
   `lean44` is at v4.25.2. The theorem `shortest_found` must be built in the same Lake package, or the Rust
   refinement lemmas must be stated in a package that imports `L42`. Both need a **toolchain bump of L42 to
   v4.36** (or a pinned older Aeneas commit that used v4.25 or nearby; I did not look for one). The bump
   cost is unknown. It is a first, cheap experiment (Section 4).

### 2.4 Is the compiled Rust the verified code? Trusted computing base

The chain is: `rustc` MIR (via Charon) -> LLBC -> Aeneas -> Lean. The Rust that Charon reads is the
same source `cargo build` compiles. That is the trust story: same source, two compilers.

What is trusted, from smallest to largest surprise:

* The Lean kernel (already trusted).
* **Charon and Aeneas** (OCaml code). They are not verified in Lean. The core translation is proved on
  paper (ICFP 2022) and the borrow-checking step is proved on paper (ICFP 2024). The tool as built is
  tested, not proved. A bug here could make the Lean model differ from the Rust semantics.
* **Hand-written models** of standard-library functions (Vec, slices, scalar ops). These are Lean
  definitions with specification theorems, but they are axioms about what real `Vec` does.
  Microsoft says it keeps small reviewed models for intrinsics (blog above).
* **rustc and LLVM** compile the binary that actually runs. Same kind of trust as the Lean compiler now.
  Practical point: Rust release builds wrap on overflow unless `overflow-checks` is on. A proof that no
  overflow occurs makes both agree, but one should build with `-C overflow-checks=on` for the
  certified runs, or accept the proof as the guarantee. (My reasoning, not a quoted claim.)
* The run itself: GitHub Actions and the logs. Same as now (`CompCert3`).

Compared with today. Today the TCB for the computation is the Lean compiler and runtime
(`CompCert3`, like `native_decide`). Lean's own tactic `bv_decide` and `native_decide` rely on the same
axiom that compiled code agrees with kernel evaluation. See Zulip thread
https://leanprover-community.github.io/archive/stream/270676-lean4/topic/Heads.20up.3A.20changes.20to.20native_decide.20(and.20bv_decide).html
(snippet). With Aeneas the TCB changes to: rustc/LLVM + Charon + Aeneas + std models. It is **larger**
but of the same kind. It is far smaller than "unverified C++".

## 3. Alternatives

### 3.1 Other Rust verifiers

* **Verus** (SMT, Z3). Specs and proofs are written inside the Rust source. Supports unsafe code through
  ghost permissions. OOPSLA 2023: https://arxiv.org/pdf/2303.05491 .
* **Creusot** (Why3, prophecy variables) and **Prusti** (Viper). Safe Rust only. A usability study found
  neither handles `unsafe` (https://mojeanmac.github.io/ufcert-preprint.pdf, snippet).
* **For this project all three fail the same test:** the proof would live in Z3/Why3/Viper, not in Lean.
  Our `shortest_found` is in Lean with Mathlib. The link between the two would be a hand-copied
  statement. The final theorem would not be one formal object. SMT proofs also give no proof term for
  the Lean kernel. Not recommended, except for quick bug-hunting in a Rust port.

### 3.2 Lean-side speed-ups (no new tool)

Evidence from our own repository (`lean44/SPEED.md`, callgrind at n = 24):

* `gwOk` is 76 percent of instructions. `gwDfs` is 43 percent and its set-up is about 32 percent.
* About 32 M `malloc` calls. One state costs about 1 microsecond, about 4000 instructions.
* Six micro-experiments gave under 5 percent each.

So the gap is structural (lists, boxed values, allocation). It is not one slow line. What the Lean
toolchain offers for a structural fix:

* **`@[csimp]`**: replace a nice definition by a fast one, **with a proof** that they are equal. Lean docs
  say it needs the proof. `@[implemented_by]` needs no proof and is an unchecked trust point. Only
  constant replacements `f = g` are supported (Zulip, 2023, may be outdated).
  https://lean-lang.org/doc/api/Lean/Compiler/ImplementedByAttr.html and
  https://leanprover-community.github.io/archive/stream/217875-Is-there-code-for-X%3F/topic/Hybrid.20of.20.60csimp.60.20and.20.60implemented_by.60.html
* Data layout: `UInt64` bitmasks, `Array UInt64` and `ByteArray` used linearly (no copies), `IO.Ref`,
  `@[specialize]`, no `List` in the hot loop. These are standard Lean 4 performance practice. I did not
  find a published benchmark that tells how close to C++ this gets for a DFS like ours. I would expect
  a gap of several times to remain, but this is an expectation, not a measurement.
* **Lean FFI to C** with a proved Lean reference: the C code is again unverified, so this is a
  certificate or testing story, not a proof. Same trust level as today's U2, with a worse build.

### 3.3 Certificates (fast unverified search, small verified checker)

**Precedents, where it worked:**

| Result | Certificate | Checker | Size / cost |
|---|---|---|---|
| Boolean Pythagorean triples (2016) | DRAT proof | verified checker | over 200 TB; about 4 CPU years to check (one survey, snippet: https://arxiv.org/pdf/1907.04408) |
| Schur number five (2017) | DRAT proof | checker verified in ACL2 | over 2 PB (https://cs.utexas.edu/~marijn/Schur) |
| Keller's conjecture, dimension 7 (2020) | optimized SAT proofs | verified checker | https://www.cs.cmu.edu/~mheule/Keller , https://arxiv.org/abs/1910.03740 |
| Empty hexagon, 30 points (2024) | SAT proof of the encoding | Lean 4 verifies the *encoding and reduction*. The UNSAT run is checked separately. About 17,000 CPU hours for the solver. | https://arxiv.org/abs/2403.17370 , https://github.com/bsubercaseaux/EmptyHexagonLean |
| Kepler conjecture (Flyspeck, 2014) | formal proof in HOL Light and Isabelle. Nonlinear inequalities verified by computation on Azure. | the prover | https://arxiv.org/abs/1501.02155 |
| SAT competition 2020 | LRAT/LPR proofs | `cake_lpr`, verified in HOL4 down to x64 machine code (TACAS 2021) | https://link.springer.com/chapter/10.1007/978-3-030-72013-1_12 |

Lean already ships a verified LRAT checker inside `bv_decide`, and a pseudo-Boolean checker exists in
PBLean (https://arxiv.org/abs/2602.08692, snippet). I did not verify the current axiom behaviour of
`bv_decide`. Lean PR 12217 was reported to change it (Zulip, snippet), so check your release.

**Why it does not transfer cheaply to our search** (my analysis):

* In SAT, finding a proof is hard and checking it is easy, because the proof lists the learned clauses.
* In our search the claim is "every node of the tree is pruned or leads to a returned word". A trace
  lists the nodes. To check a node, the checker must decide that the pruning test fires. That test is
  GW3, Held-Karp, or a face rule, and it is **the expensive part of the search** (76 percent of time in
  Lean). A checker that reruns it is as slow as the Lean search that we are trying to avoid.
* It would work only if each prune comes with a short witness that is cheap to verify, for example a
  dual solution for a bound, or an explicit set of forced steps. That is a research project: redesign
  every test to emit witnesses. I found no precedent for lattice-polygon or similar geometric
  enumerations done this way.
* Cheap parts do exist: the **split** (top of the tree into 2048 parts) and the **list of returned words**.
  `L42/Split.lean` already proves the split. Checking that each part's output list is what U2 says does
  not need the pruning rules, but it also proves nothing about the unreturned nodes.
* A verified checker needs one more thing: the checker's own correctness proof. That is cheap for a
  short checker, but the trace for n = 48 would be at least as many nodes as the search visits
  (billions). Storage and I/O would be a problem. I did not size it.

Verdict: certificates are possible in principle, only for a redesigned search with witnesses. Not a
short-term route.

## 4. Recommendation

### 4.1 Ranking

Speed is "runner-hours for the full n = 48 run". Baselines: U2 about 2.8 k; Lean lean44 about 43 k
(PLAN_LEN50 section 3). Other numbers are my estimates.

| Rank | Option | Speed at n = 48 | Proof effort (one agent-assisted maintainer) | Final theorem | Risk |
|---|---|---|---|---|---|
| 1 | **Rust port of the Lean algorithm, refinement proved with Aeneas.** Pilot on `gwOk` first. | about 1x to 1.5x U2, so 3 k to 4 k, if the port is not slower than C++ (bounds checks cost a little; no unsafe, no SIMD) | pilot (one kernel): 2 to 3 weeks. Full refinement of the lean44 algorithm: 8 to 20 weeks (rough, from SymCrypt's 14:1 ratio and the size of L42 at 5 k lines). Extra rules (face, crank, HK): proof work needed on any path. | Full: `shortest_found` applies to the **Rust binary's** extracted function. TCB adds rustc/LLVM, Charon, Aeneas, Vec/slice models. | Medium. Lean version bump from v4.25.2 to v4.36. Aeneas moves fast. No `HashMap` or `unsafe` or threads. Loop `break` limits. |
| 2 | **Lean-side rewrite** (arrays and bitmasks, `@[csimp]`, plus the Phase 1 bounds). | unknown. A guess is 8 to 15x slower than U2 after a good rewrite, so 20 k to 40 k. I cannot support this with a source. | 3 to 6 weeks. The csimp proofs are easy. The bounds are the Phase 1 work. | Same as today. Strongest and simplest (Lean compiler only). | Low technical risk. Schedule risk: the speed may not be enough. |
| 3 | **Certificates** (fast search plus verified checker). | checker cost is the search cost unless pruning tests emit cheap witnesses | large (redesign of every test). Not estimated. | strong if done (checker small) | High. No precedent for this shape. |
| 4 | **Verus / Creusot / Prusti** on a Rust port. | like option 1 | similar to option 1, with SMT tuning | **weaker**: proof outside Lean, glued by hand | Medium. Breaks the single-theorem story. |
| 5 | **Verify the C++ directly** (any tool) | U2 speed | not feasible without a rewrite to a C subset, and then in Coq or Isabelle | would need a second prover and a hand-written bridge | Very high. |

Option 1 and option 2 are not exclusive. Option 2's bound ports (Held-Karp, per-axis GW3 steps) feed
option 1, because the Rust code has to implement the same algorithm.

### 4.2 What I would pick

**Option 1 as a pilot, with option 2 kept as the fallback.** Reasons:

* It is the only option that can bring n = 48 to a few thousand runner-hours **and** keep one Lean
  theorem. The owner's guess that Rust is worth trying is supported by evidence (SymCrypt, Aeneas tests).
* It is also the one with the most unknowns for us: Lean v4.36 bump, loop shapes in our DFS, the cost of
  the proof of `gwDfs` (memo table, recursion with a budget `lim`).
* A pilot answers the unknowns in two to three weeks, before committing months.

Rejected: option 5, because no tool works for C++. Option 4, because it splits the proof across two
systems.

### 4.3 First three concrete steps

1. **Toolchain check (about 2 days).** In a scratch branch, bump `lean44` from Lean v4.25.2 and its
   Mathlib to the v4.36.0 pair that `AeneasVerif/aeneas` `backends/lean` requires. Build `L42` and
   `shortest_found`. Record the breakages. If the bump is large, look for an older Aeneas commit that
   matches a Lean version near ours. Also build Charon and Aeneas (needs OCaml 5.3 and a rust nightly
   that Charon pins) and run the shipped Tutorial (`tests/lean/Tutorial`).
2. **Pilot kernel (about 2 weeks).** Write the GW3 test (`gwOk`, `gwDfs`: 76 percent of Lean time) in
   safe Rust: `u64` bitmasks, fixed arrays, epoch-stamped tables, no `HashMap`, no closures, no
   `return` out of nested loops, one process per part. Translate with `charon cargo --preset=aeneas`
   and `aeneas -backend lean`. Then:
   * measure Rust against `check42` and U2 on parts of n = 30, 32, 34 (same node counts and same words);
   * prove one refinement lemma, `gw_ok_spec`, against the existing Lean `gwOk`.
3. **Gate (end of week 3).** Continue with the full port only if both hold:
   * the Rust kernel is at least about 15 times faster than lean44 and within about 1.5 times of U2;
   * the `gw_ok_spec` proof took no more than about 3 person-weeks with agents.

   If the gate fails, do option 2: the same data layout in Lean, with `@[csimp]` equalities, and the
   Phase 1 bounds. Do this in any case for the bound ports, since they are needed by both.

Independent of all this: save the n = 40 and 42 Actions artifacts before 30 Dec 2026 (PLAN_LEN50 Phase 0).

## 5. What I could not verify

* Aeneas docs site, arXiv, and lean-lang.org could not be fetched (network policy). Paper figures
  (237 KLOC and 16.7 KLOC, 61 percent of SQLite functions, 200 TB, 2 PB) come from search snippets. Check
  them before quoting.
* The current state of closures and trait objects in Aeneas: only test file names seen, not their content.
* Whether an Aeneas commit exists that targets Lean v4.25.x. Not searched.
* How well Lean reaches C++ speed after a data-layout rewrite. No benchmark found. My 8 to 15x guess
  is not sourced.
* Rust port speed: unmeasured. The claim "about U2 speed" assumes bounds checks and loss of AVX cost
  under 50 percent. U2 includes `<immintrin.h>`; I did not check which intrinsics it actually calls.
* Person-week figures are my estimates. SymCrypt published no effort numbers in what I saw.
* Cerberus, `cn`, Creusot and Prusti were not examined beyond one search each.
