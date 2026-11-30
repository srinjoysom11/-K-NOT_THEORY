# A critique of `len52.pdf` (Len(5_2) = 36), 30 Nov 2026

Version read: the PDF and `len52.tex` on `main` (commit 244e378), 1593 lines. The working branch
`claude/great-einstein-snvnnb` has a newer text (29 insertions, 15 deletions; mainly that `KnotClass` is now
a Lean theorem, `Lean42.knotClass`). Points that the newer text fixes are marked **(fixed there)**.

## 1. Verdict

I found **no mathematical error**. I re-derived every lemma by hand and tested the paper's claims by
independent computation (section 2). The shortcomings below are about what the proof rests on and how it is
explained, not about a wrong step. The most important one (A) is that all the topology sits outside the Lean
kernel.

## 2. What I checked, and how

| claim | check | result |
|---|---|---|
| E1 (a Delta-move preserves the knot type), proof via a bipyramid and a coned homeomorphism | read line by line: convexity of Q, the cone-angle estimate at a and b, the tiling by four affine pieces, the coning | correct |
| square fact, flip, U-turn removal, rigid motions | case analysis; the fact that a unit lattice segment meets a unit square in nothing, a corner or a side was rechecked for all axis cases | correct |
| curtain lemma (k-1 flips then a U-turn) | traced the walk `v_0, v_2-a, ..., v_{t+1}-a, v_{t+1}, ...` for all t; indices, allowedness of each flip, and the length condition | correct |
| corner lemma, four cases, potentials | recomputed z_min / y_min bookkeeping in each case | correct |
| PanDMONium (completeness of every test) | went through first step, no reversal, no U-turn, self-avoidance, axis counts, obligations (invariant), reach, span, closing (C1-C6), parts | correct |
| Fox invariance (Theorem fox), 49 colourings of the standard 5_2 diagram | redid the Wirtinger-to-D_7 argument; solved the 5 x 5 system mod 7 by hand | correct, 49 |
| PD code of the 36-step polygon and Proposition pd | my own port of the Lean `diagram` reproduces `[10,3,1,4],[6,1,7,2],[2,7,3,8],[4,9,5,10],[8,5,9,6]` along (1,-1,4) and (1,-19,40), and the trefoil code along (7,13,31) | identical |
| Lean `diagram` and `foxRows` model the geometry | 1,979 random polygons (BFACF moves from the unknot, trefoil, 5_2; lengths 4 to 60, up to 38 crossings), up to 4 directions each: 7,598 regular diagrams | 0 direction mismatches; counts are class-constant (unknot 7, trefoil 7, 5_2 49); 150 diagrams simplified by SnapPy give the same count |
| identification of the 36-step polygon | SnapPy: complement is the census manifold m015, isometric to the 5_2 complement, volume 2.828122; my own determinant 7 | agrees with the paper |
| trefoil census statement | of the 56 words at n = 24, 50 have 9 three-colourings and 6 have 3; none has a non-constant 7-colouring | agrees |
| table: "no word of length <= 22 passes DMON1-7" | brute-force enumeration, no obligations, validated against known polygon counts by a second method (3, 22, 207, 2412, 31754, 452640): zero words pass for n <= 20 (1,768,560,270 canonical polygons at n = 20) | agrees for n <= 20; 22 not run |
| normal-form theorem | 4 minimal classes (3_1, 4_1, 5_1, 5_2) and 81 further classes reached by descent from random polygons (min lengths 24 to 38): every (psiZ, psiY)-minimiser passes DMON1-7 | no counterexample |
| the Lean proof | `lake build Len52` with Lean 4.25.0 from source succeeds; `#print axioms no_short` gives `propext, Classical.choice, Quot.sound`; no `sorry`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` in the sources; 4,561 lines (paper: about 4,500) | agrees |
| the computation record | `formal/verify_comp.py` with full git history: CompCert HOLDS; 1,358 parts, all accepted from archived GitHub job logs; all 33,000 words have exactly 7 colourings (independent Python) and pass the independent DMON checker; the node sum 2.27e12 and the word sum 33,000 match the table | agrees |

## 3. Shortcomings, in order of importance

**A. The topology is outside the kernel.** `no_short` has the hypotheses `KnotClass T` and `TopHyp T`. In this PDF
both are proved only in the text. `TopHyp` (Fox invariance, using homeomorphism invariance of the knot
group and the Wirtinger presentation) is the one that decides whether `no_short` says anything: if
`TopHyp T_{5_2}` were false, `no_short` would be a true but empty statement. The introduction says "all three stages
are formalised in Lean"; the trust list that follows is honest, but stage three's key step, invariance of the
count, is not among the formalised parts. **(fixed there for `KnotClass` only; `TopHyp` is still text.)**
Suggested fix: say plainly in the introduction that the theorem is conditional on two textbook-based
statements, and give their exact Lean statements next to the theorem.

**B. The program's notion of a regular diagram is not tied to the geometric one.** Theorem fox is about a
geometric regular projection. The certificate program decides regularity by pair-by-pair integer tests and
builds arcs, over-arcs and signs from sorted under-passages. The paper says "these are exactly the
conditions for a regular projection" and gives no argument. I checked this by hand (every non-regular
configuration is rejected: touching or overlapping images, a vertex on a double point, a triple point, equal
heights, an edge sent to a point) and empirically (section 2), but a reader gets no proof. A short lemma
"if `diagram D w = some cs` then the projection is regular and `cs` lists its crossings and arcs" would close
the gap. This is the same gap that matters for the Lean statement of `TopHyp`.

**C. The name "5_2" depends on an unproved realisation step.** Lemma fiftytwo applies Theorem fox to a
polygonal knot obtained from the drawn standard diagram by "replacing the smooth arcs by fine polygonal arcs and
lifting them with heights that respect the crossings". That the result has the same crossings and arcs, and
that its type does not depend on the lifting, is the content of step 3 of E3, which comes later and is only
stated for diagrams on a sphere. The paper partly avoids the issue (define K_ft as the type of the 36-step
polygon, and both bounds need no name), which is the right design. But the headline statement is about the
tabulated knot, so the dependence should be stated, with a forward reference.

**D. The provenance wording is stronger than the facts.** "GitHub's own job log, which the repository
owner cannot edit" is true of editing after the run. It does not show that the workflow ran the Lean search
faithfully, since the owner writes the workflow. What actually protects the result is determinism (any
part can be re-run and its hash compared), the agreement of two implementations of the search (the C++ one and
the Lean port, written by the same authors), and the independent checkers. Only 8 parts were re-run locally,
and a full independent re-run of length 34 costs about 1,060 core-hours. Suggested fix: state this as the
limit of the evidence, and invite re-runs of named parts.

**E. The verifier fails misleadingly on a shallow clone.** In a clone made with `--depth 1` (or any shallow
clone), `formal/verify_comp.py` rejects every part with "GitHub run at a commit with other sources" and
reports "COMPCERT: NOT ESTABLISHED", because the run commits are not present. After `git fetch --unshallow`
it reports HOLDS. A reviewer who clones shallowly would conclude that the record fails. The script should say
"commit not found; is this a shallow clone?".

**F. E3 is long, and a short independent argument exists.** The identification of the 36-step polygon as 5_2
goes through rotation systems, a disc theorem and a fibrewise homeomorphism. The SnapPy identification
(m015, which I reproduced) plus Gordon-Luecke is shorter to state and easier to check, but the paper presents
it as an aside. The name matters only for the headline; the choice of which route leads is a presentation matter.

**G. Small points.**
* Cross-check (b), "an independent Python implementation", reimplements the Lean definitions. It checks the
  code against the specification, not the specification against the geometry. My test in section 2 does the
  second.
* The sentence "the pruning of the search is not trusted" is accurate, but the same text trusts the
  correspondence between the description of the tests in section 4.3 and the Lean code; a reader cannot see
  that correspondence without reading `Search.lean`.
* Literature: the introduction says the values 30 and 34 were "reported"; the discussion calls 36 the first exact
  value beyond "the three reported before". These are consistent, but the paper could say whether 30 and 34 are
  proved. Secondary sources I found disagree on the word ("shown", "proved").

## 4. What I did not check

* The 4,500 lines of Lean were built and their axioms listed, but I did not read the proofs of
  `search_complete` or `exists_survivor`, so I rely on the kernel for their correctness and on the definitions
  being the ones in the paper.
* No search output at n >= 22 was recomputed. At n = 24 only the 56 words (and not their completeness) were checked.
* E1, E3, Fox invariance and the Wirtinger presentation are not machine-checked by anyone; I read them.
* I could not open Diao (1993) or Scharein et al. (2009) themselves; I checked bibliographic data and secondary
  sources only.

## 5. Reproduction

`research/exact/check/critique/README.md`. Needs `pip install snappy`, g++, and for the Lean part Lean 4.25.0.

## 6. Follow-up (30 Nov, after the review of the author)

* Shortcoming A: the introduction no longer lists (E1), (E3), the 1358 terms and the job logs as things to
  take on trust. Theorem 2.4 and the identification in Section 6 are proved in the text; the computation is
  described in Section 7 with the places of its records; the one place where the kernel does not reach is
  stated: `TopHyp` is proved in Section 5, not in Lean, and the 1358 terms are evaluated by the compiled
  program, not by the kernel.
* Shortcoming D: Section 8 (provenance wording) is deleted; its facts are in Section 7.
* Shortcoming E: `formal/verify_comp.py` now warns on a shallow clone.
* New point, found while editing: the text of the newer branch said that the Lean class `KnotType P` "is
  `T_{5_2}`". Only the inclusion `KnotType P ⊆ T_{5_2}` follows from Theorem 2.4 (the converse needs that
  topologically equivalent polygonal knots are Delta-equivalent, which the paper does not prove). The text now
  says "contained in", and says that the main theorem uses `T_{5_2}` itself.
* Shortcoming G (the correspondence between the description and the code can only be seen by reading the
  sources): every Lean name, record, script and workflow that the paper quotes now has a "(view source)"
  link to a frozen commit (branch `archive/len52-v1`, first commit `3f1ccef`), which keeps only the cited files.
  `verify_comp.py` prints HOLDS and `lake build Len52 checkpart` succeeds in a checkout of that commit.
