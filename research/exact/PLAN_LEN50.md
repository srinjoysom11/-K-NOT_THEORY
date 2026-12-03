# Plan: all knots of lattice length at most 48, and the knots at 50 (paper 3)

Written 2 Dec 2026. Branches referred to: `claude/great-einstein-snvnnb` (paper 2, lean42, lean44),
`claude/dmon-experiments` (C++ search U2, annealing tables), `ccr-753264fb-ah5g5m` (TopHyp in Lean).

## 1. What the paper will prove

Write Len(K) for the minimal lattice length. Knots are counted up to mirror image, except that the two
composites with a chiral pair of summands (granny and square, 3_1#5_1 and 3_1#-5_1) are distinct knots.

**Theorem A (exact values).** These 45 knot types have these lengths.

| Len | knots | already proved |
|---|---|---|
| 24 to 44 | 3_1, 4_1, 5_1, 5_2, 6_1, 6_2, 6_3, granny, square, 8_19, 7_1, 7_3, 7_4, 7_7, 8_20 | yes, paper 2 (`no_short2`) |
| 46 | 7_2, 7_5, 7_6, 8_21, 3_1#4_1 | no: needs the runs n <= 44 |
| 48 | 8_3, 8_7, 9_42, 10_124 | no: needs the runs n <= 46 |
| 50 | 8_1, 8_2, 8_4, 8_5, 8_6, 8_8, 8_9, 8_10, 8_11, 8_13, 8_14, 8_16, 9_43, 9_44, 9_46, 9_47, 10_139, 10_161, 3_1#5_1, 3_1#-5_1, 3_1#5_2 | no: needs the runs n <= 48 |

Upper bounds: every knot in the table has a polygon of exactly that length, checked by SnapPy and the
Alexander polynomial, or by knot Floer homology for the non-hyperbolic ones
(`n46_list/primes_le50_verified.tsv` and `n46_list/composites_le9_annealed.csv` on the experiments branch).
3_1#4_1 and 3_1#-4_1 are the same knot, because 4_1 is amphichiral.

**Theorem B (classification to 48).** The 24 knot types of Theorem A with Len <= 48 are all the knots with
Len <= 48. Every other knot has Len >= 50.

**What the runs to n = 48 cannot prove.** They cannot prove that the 21 knots at 50 are *all* the knots with
Len = 50. A knot whose best known polygon has 52 edges could still have one with 50: for example 8_12, 8_15,
8_17, 8_18, 3_1#-5_2 or 4_1#4_1. Ruling that out needs the search at n = 50, about 6 times the cost of
n = 48. The paper should state Theorem B with "48" and Theorem A for the 21 knots at 50, and say this
plainly.

## 2. How the proof is put together (same structure as paper 2)

* **Lower bound for a target K with bound L.** No polygon with fewer than L edges has the type of K.
  * In Lean this is `no_short` for the new targets.
  * Completeness of the search (the PanDMONium theorem) is proved in Lean. For every knot type with
    Len = n, the search at length n returns some shortest polygon of that type.
  * Every returned word at a length n < L is ruled out for K by a quandle colouring count.
* **Theorem B.** Every word returned at n <= 48 is identified, and its type is one of the 24.
  * Lean cannot do this with quandles: they prove "not K", never "is K".
  * The default is a Lean hypothesis `IdentHyp`, backed by a rigorous identification outside Lean (section 6).
  * The stretch goal is to check certificates in Lean (section 9).
* **Composites.** The fast search rules that use Lemma 3 (the plane test) are valid only for prime knots, so
  composites need their own route (section 7).

**The hypotheses the final theorems may keep** (results of other authors, or software, quoted precisely in
the text):

| hypothesis | what it says | source to quote |
|---|---|---|
| `TopHypQ` | the number of colourings by a linear quandle is a knot invariant | Joyce 1982; proved in the text of paper 2 |
| `SplitHyp` | a 2-sphere meeting a prime knot in 2 points cuts off a trivial ball-arc pair, and two trivial arcs in a ball with the same ends are isotopic rel boundary | Lickorish, *An Introduction to Knot Theory*, ch. 2; Schubert 1949 |
| `IdentHyp` | each returned word and each witness polygon has the knot type the identification gives it | SnapPy (verified isometry signature), knot Floer homology (Ozsvath-Szabo), and the Rolfsen / KnotInfo table |
| `CompCert3` | the finite computation | discharged by the GitHub Actions runs |

Lemma 3 (the plane test) becomes a Lean theorem *from* `SplitHyp`. Only the topological core stays a
hypothesis; the length counting and the staircase argument are proved in Lean. That replaces today's
`PlaneHyp`, which assumes all of Lemma 3.

## 3. Where we are (2 Dec 2026)

* **Lean search, paper 2 (lean42).** All parts n <= 42 are done, every target ok.
  * Logs for n = 40 and 42 exist only as Actions artifacts, which expire **30 Dec 2026**.
  * Cost, runner-hours:

    | n | 40 | 42 |
    |---|---|---|
    | runner-hours | about 60 | 377.5 (256 jobs) |

    Growth is about 6x per step of 2.
* **lean44.** Adds the plane test, with Lemma 3 as `PlaneHyp`. It needs 2.2x fewer nodes. No workflow yet.
* **C++ search U2.** U2 uses rules that are proved in the text but not in Lean: face, crank, plane4 and aotp,
  and Held-Karp.

  | n | state | runner-hours | words | identified |
  |---|---|---|---|---|
  | 42 | complete | 6.9 | 59,072 | yes |
  | 44 | complete | 41.5 | 193,041 | yes: new types 7_1, 7_3, 7_4, 7_7, 8_20 |
  | 46 | complete, 512 parts | 290 | 693,866 | **not yet** |
  | 48 | wave 1 only: 127 of the first 128 parts (of 2048) | 175 | | |

  * At n = 48, part 43 was cancelled at the 6-hour job limit, and the longest finished part took 5.4 h.
  * The extrapolated full n = 48 run is about 2,800 runner-hours.
* **Lean and C++ compared.** At n = 42 the Lean search used about 55x the runner time of U2, and returned
  48x as many words (2.84 M against 59 k).
* **Projected Lean cost at the current speed:**

  | n | 44 | 46 | 48 |
  |---|---|---|---|
  | lean42, runner-hours | 2.4 k | 15 k | 95 k |
  | lean44 (plane test), runner-hours | | | 43 k |

  The account runs about 20 jobs at a time, about 480 runner-hours a day. At this speed n = 48 would take
  3 months or more, so **making the Lean search faster is the critical path.**
* **Quandles (checked 2 Dec).** All 31 targets with L >= 46 are separated from every shorter knot type in
  the table, using 1-dimensional linear (Alexander) quandles Z/n with n < 48. This covers 9_46 against 6_1,
  which have the same Alexander polynomial, and needs no matrix quandles.

  The check computed colouring counts on the witness polygons with `lean42/tools/quandle_counts.py`; the
  script is `research/exact/plan50/sep50.py`, run from that directory; its inputs are copies of the two `n46_list` tables. Every pair (target, shorter type) has a quandle whose counts
  for t and 1/t are disjoint.

## 4. Phase 0: bookkeeping and measurements (about 2 days, no GitHub Actions)

1. **Save the paper 2 logs before 30 Dec.**
   * Download the 496 artifacts of runs 46279788652 and 46323443475.
   * Commit the per-part logs as a compressed tarball, or attach them to a GitHub release.
   * Also archive the GitHub job logs with `formal/gha_archive.py`; they are the provenance.
   * Fix `gha42.py status` so that it reads the archive.
2. **Finish paper 2.**
   * Run `make_tables.py` (all 18 bounds proved) and recompile.
   * Do the CLAUDE.md review and make an archive branch.
3. **Identify the U2 n = 46 words** (`identify6.py --chir`, four chunks, a few hours).
   * The expected new types are 7_2, 7_5, 7_6, 8_21, plus 3_1#4_1 only through composites.
   * Any other type would be a new record, to be checked twice.
4. **Measure, at n = 30, 32, 34 with `-part`:**
   * (a) Lean lean44 against U2: nodes, seconds and words.
   * (b) The gain of each U2 rule separately.
   * (c) The composite-safe plane test (every mid-plane crossed >= 2 times, no Lemma 3) against the
     Lemma 3 version.

   These numbers decide sections 5 and 7.

## 5. Phase 1: a Lean search near U2 speed (critical path, about 2 weeks of agent time)

**Goal.** A lean44 configuration whose n = 48 run fits in about 8,000 runner-hours or less (about 3 weeks of
Actions). That means Lean time at most about 3x U2 at n = 36 to 40, with the same knot types found.

Steps, in order of the gain measured in Phase 0:
1. **Port the U2 bounds that need no topology.**
   * Held-Karp bound (`-hk 5 -hkw`), `-mstonly`, `-ax1d`.
   * Per-axis step counts in GW3 (the table-driven version).
   * Each one is a pure lower bound on the rest of the walk. Its soundness proof is arithmetic, like the
     existing walk bounds.
2. **The face and crank rules** (U2 `-face -crank`, a further 1.14x).
   * These are normal-form rules, so they need new Delta-move lemmas in `KnotClass`. They are our own
     lemmas, with text proofs in `research/exact/dmon2/DMON2.md`, so they must be proved, not assumed.
   * Reuse the flip, U-turn and square machinery of `Lean42/Moves.lean` and `Lean42/Square.lean`.
3. **Lemma 3 from `SplitHyp`** (section 2). This replaces `PlaneHyp`.
4. **Implementation speed of the compiled Lean.** Profile against U2: arrays instead of lists in the hot
   loop, and witness reuse.

**Gates.**
* The words of the new configuration contain a polygon of every type that U2 finds at n = 36 to 44.
* Lean's own completeness theorem still has only the hypotheses of section 2.

If the gate fails after these steps, there are two choices, both decided with the user:
* (i) Accept a longer run.
* (ii) Fall back to "C++ search, rules proved sound in Lean" (the `lean_dmon` standard of 22 Nov), which is
  weaker than paper 2.

## 6. Phase 2: targets, certificates and identification (parallel to Phase 1)

1. **Targets.**
   * 31 new targets: L = 46 (6), L = 48 (4), L = 50 (21).
   * Pick quandles with `quandle_cover.py`, extended to the new knots. A greedy cover of at most about 10
     quandles is enough (section 3).
   * Add them to `L42/Targets.lean`.
2. **Run configuration.**
   * Part counts for n = 44, 46, 48, so that the longest job stays under 5 hours. At n = 48 parts are
     about 20x unequal.
   * **Logs per job, not per part**, as one compressed file. At n = 48 there will be about a million parts.
3. **Identification for Theorem B.**
   * Extend `identify6.py` from 8 to 11 crossings, because 9_42, 10_124 and 10_161 appear.
   * Hyperbolic knots: SnapPy verified isometry signature. Others: knot Floer homology.
   * Run it on every word Lean returns at n = 44, 46, 48.
   * Cross-check the type sets against U2 at n = 44 and 46.
   * Word counts: U2 returns about 2 to 3 M words at n = 48. The faster Lean search should be close to
     that. It is about a day on 4 cores, or on Actions.

## 7. Phase 3: composites (decided by measurement 4(c))

* **If the composite-safe plane test costs at most about 1.5x the prime one:**
  * Run only the composite-safe configuration. Composites are then ordinary targets, as in paper 2, and
    `SplitHyp` is not needed at all.
  * This is the cleaner paper.
* **Otherwise:**
  * Run the prime configuration, and glue knotted half-space arcs (D5) for the composites. That means arcs
    of 22, 23 and 24 edges for n = 44, 46, 48 (`arcknot` on the experiments branch).
  * The gluing lemma uses `SplitHyp`.
  * The arc enumeration and gluing must be a Lean program with a completeness proof, run on Actions like
    the main search.

## 8. Phase 4: the runs (GitHub Actions)

| run | estimate after Phase 1 (runner-hours) | wall time at about 480 runner-hours a day |
|---|---|---|
| Lean n <= 42, new targets (rerun) | about 100 | under a day |
| Lean n = 44 | about 100 to 200 | under a day |
| Lean n = 46 | about 700 to 1,500 | 2 to 3 days |
| Lean n = 48 | about 5,000 to 8,000 | 2 to 3 weeks, in waves |
| composites, if section 7 needs arcs | to be measured | |

**Rules for these runs.**
* No request may queue more than about 480 runner-hours of jobs, because GitHub cancels a job that waits
  24 hours. Use `gha42.py wave/missing`.
* The workflow must commit the logs or upload them to a release. Artifacts alone expire after 30 days.

**Decision for the user: the remaining C++ U2 run at n = 48** (1,921 parts, about 2,650 runner-hours).
* The Lean run returns its own words, so U2 is not needed for the proof.
* The proposal: run only a random sample of about 64 parts as an independent cross-check, and spend the rest
  of the Actions time on Lean.

**Volunteer computing.** `volunteer/spec/FORKS.md` describes how volunteers add GitHub Actions time: each
volunteer's fork runs parts of the search and signs the results. It adds to the Actions capacity above; it
does not replace it.

## 9. Phase 5: the paper (paper 3) and the archive

* Sections:
  * the new rules and their Delta-move proofs;
  * Lemma 3 from `SplitHyp`;
  * the composite route;
  * targets and quandles;
  * the runs;
  * the identification;
  * Theorems A and B;
  * a table of Lean names.
* Write it by the CLAUDE.md rules from the first draft.
* Add an interactive page like the one for paper 1, and an archive branch with a manifest.

## 10. Stretch goals (hypotheses to theorems)

1. **`TopHypQ` in Lean.** Generalise the Fox 7-colouring proof (`Lean42/TopHypProof.lean`, done) from R7 to
   every linear quandle.
   * Most steps (Gauss code, R-moves, Delta-move fan, openness) do not use the quandle.
   * The exception is reversal, `colP_reverse_R7`. It uses that R7 is involutory. For Z/n with parameter t,
     reversing the knot exchanges t and 1/t, so a target statement that uses the pair {t, 1/t}, as the
     separation already does, should go through.
   * This is the most valuable stretch goal, and the most likely to succeed.
2. **`IdentHyp` for the witnesses and the returned words, by certificates.**
   * A certificate is a sequence of lattice moves that are Delta-moves (BFACF-type moves), taking each word
     to the witness polygon of its type, checked by a compiled Lean program on Actions.
   * The witnesses themselves would still be named by the knot table.
3. **`SplitHyp`.** Prime decomposition needs PL topology in Lean, so this is out of reach for now.

## 11. Order and dependencies

```
Phase 0 (logs before 30 Dec, paper 2, n = 46 types, measurements)
   ├── Phase 1 (fast Lean search) ──┐
   ├── Phase 2 (targets, quandles, identification tools)
   └── Phase 3 decision (composites) ┴── Phase 4 runs: 44, 46, 48 ── identification ── Phase 5 paper 3
Stretch goals 10.1 and 10.2 can run alongside Phases 1 to 4.
```

## 12. Decisions for the user

1. Stop the C++ U2 n = 48 run after a sample (section 8), or finish it.
2. If the Phase 1 speed gate fails: a longer Lean run, or the weaker "C++ with Lean-proved rules" standard.
3. Theorem B at 48 now, or an n = 50 run later (about 6x n = 48) to classify the knots at 50 as well.
