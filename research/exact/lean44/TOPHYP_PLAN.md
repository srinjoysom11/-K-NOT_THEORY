# Plan: TopHypQ as a theorem (30 Nov 2026)

Goal. Remove the hypothesis `TopHypQ T t` (L42/Final.lean) from `no_short2`, so that paper 2 depends
only on Lean theorems and the computation. This file records the analysis; the sources are the
lean44 copy of lean42 (the lean42 directory is frozen). Read first: `PHASE3_PLAN.md` (the geometry),
`STATUS.md`, `RESUME.md`.

## 1. What has to be proved

`TopHypQ T t` says: for every quandle `(q, allowed)` of the target t, every direction D, every word w
of the class T, and every regular diagram `cs = diagram D w`: `colCount q cs ∈ allowed`.

`T = KnotType P` is the class of polygons joined to the target polygon P (or to one of its 48 lattice
images) by Delta-moves, rotation, reversal and translation (`Lean42/Delta.lean`, `Equiv`).

The paper's proof (paper2, "The number of colourings is an invariant") uses homeomorphisms of R^3 and
the Wirtinger presentation of the knot group. Lean has neither for knot complements, so that proof
cannot be ported. The route that works is combinatorial: a Delta-move changes a diagram by Reidemeister
moves and planar moves, and the Gauss-code count is invariant under those (`Lean42/Gauss.lean`, done).

## 2. A reduction that removes work

`sepW_sound` uses `TopHypQ` at one direction only: the D returned by `sepCheck_sound`, which is one of
the six fixed directions `colDirs` (L42/Col/Check.lean). So it is enough to prove

  `TopHypQ6 T t`: the statement of `TopHypQ` for `D ∈ colDirs`.

Then no statement about all directions is needed, and direction independence for a single polygon (the
wall-crossing analysis of PHASE3_PLAN.md, 800-1200 lines) is replaced by a finite computation:

* The allowed counts of a target are those of its reference polygon P_K. For each target, compute the
  count of P_K for every direction in the orbit of `colDirs` under the 48 lattice symmetries (6 x 24
  lines = 144 directions, up to sign), with the existing certified counter `countCert`. This is one more
  Boolean per target, run next to `CompCert2` (needs P_K regular for these directions; check first).
* For a word w of T, w is Equiv to some symmetric image sigma(P_K). Invariance at the fixed direction D
  then compares w with sigma(P_K) at the same D, which is P_K at sigma^-1 D, in the list above.

## 3. The invariance theorem to prove

(INV) Let D be one of the fixed directions. If P and P' are simple polygons, both regular for D, and
`Equiv P P'`, then the colouring counts of their diagrams at D agree, up to the exchange T <-> T^-1
(sign convention and orientation; every list of `allowed` is closed under it, see Targets.lean).

Intermediate polygons of an `Equiv` chain need not be regular for D. Chosen route (the one recommended
in PHASE3_PLAN.md, simplified by section 2):

1. For a chain P_0, ..., P_m take the rational direction d = D + eps * eta, with eta fixed. For each
   simple polygon the set of eps that make it non-regular for d is finite (every condition is a nonzero
   polynomial in eps). So an eps outside a finite set makes the whole chain regular for d, and a small
   eps keeps P_0 and P_m regular with the same Gauss code as at D (openness).
2. Every Delta-move of the chain is between d-regular polygons; subdivide its triangle into
   elementary triangles (PHASE3_PLAN C2b) and show that each elementary move is planar, R1, R2 or R3
   (C2c). Over Q with a concrete d there are no clusters of features.
3. Compose: count(P_0, d) = count(P_m, d), then use openness at both ends.

## 4. Milestones (lines are estimates from PHASE3_PLAN.md and the analysis above)

| # | Milestone | Lines | State |
|---|---|---|---|
| M1 | Gauss code of a polygon with intrinsic crossing names; rotation, translation (C0). Reversal is covered by `inv` (both orientations) | 300 | **done** (`Lean42/PolyGauss.lean`, 310 lines: `gevs_rotate`, `colP_rotate`, `colP_translate`, `parDistinct_translate`; axioms propext, Classical.choice, Quot.sound) |
| M2 | Bridge: Len52's `diagram` and `foxRows` to the Gauss-code count `colG` of M1 (arcs, signs; paper 1 first, `L42.Col` after) | 1500 | **M2a, M2b done** (1 Dec; M2c open): `ColSem.lean` (630 lines, done): `gtr` = fixed points of a run, `sumOver` = sum over functions, `colG_le_card`: the count of colourings of a code with an over event for every crossing is at most the number of solutions of its arc equations (injection). `SortedPos.lean` (done): `take_eq_filter_lt`, `mergeSort_congr`, `mergeSort_pairwise_lt`. `FoxBridge.lean` (in progress): passages sorted along the walk, `nUnd` of the code = number of smaller under-passages, F1/F2 (`idxOf_under`, `arc_of_over`), `row_data`, the dot product of `Len52.dotI`, `exists_nonconst_arcSol`; `foxNonconst_of_colG` (done): for `cs` with `PosDen` and `DistinctPos`, `7 < colG R7 (codeOf cs)` gives a non-constant solution of `Len52.foxRows` mod 7; axioms propext, Classical.choice, Quot.sound. M2c still to do: `Len52.diagram D w = some cs` gives `PosDen`, `DistinctPos` and the match with `PolyGauss.gevs` (unfolding the `Id.run do` loops, `examine` against `xing`) |
| M3 | Finiteness of bad eps; openness at the ends; the chain-wide direction (section 3, step 1) | 1100 | not started |
| M4 | Lemma H (heights over a free triangle) and the subdivision into elementary triangles (C2a, C2b) | 1000 | not started |
| M5 | The elementary moves: case analysis 2.1-2.4, 3.1-3.3, 4, 6 of PHASE3_PLAN C2c | 2000-3000 | not started |
| M6 | Degenerate Delta-moves (collinear triangle) and the 48 symmetries (`Equiv.map`) | 400 | not started |
| M7 | The finite computation of section 2 and `topHypQ6`; `no_short2` without hypothesis | 500 | not started |

Total about 6000-7000 lines of Lean. M5 is the bulk and the risk; M1 and M2 can be done first and are
useful whatever happens, because they tie the executable statement of the paper to the proved algebra.

## 4a. Staging: Reidemeister's theorem as an intermediate statement (30 Nov, after M1)

M2 to M7 split into two independent halves, and the split is worth making explicit.

Stage A (about 1500-2000 lines, certain). Define the relation `Rm` on signed Gauss codes generated by the
moves of `Gauss.lean` (planar relabelling and rotation, R1, R2, R3a, R3b) and prove
`Rm G G' -> colG G = colG G'` (this is `Gauss.lean` assembled). State the geometric fact as one
precise hypothesis,

  ReidThm: if P, P' are simple polygons, regular for D, and `Equiv P P'`, then `Rm* (gevs P) (gevs P')`.

This is Reidemeister's theorem for polygons (Burde-Zieschang, Knots, Prop. 1.14 with Def. 1.6, 1.7, 1.11;
Lickorish, Thm 1.5 and 1.8; Reidemeister, Knotentheorie, Ch. I). It is a statement of plane and space
geometry only: no homeomorphism, no fundamental group, no Wirtinger presentation. Then prove, in Lean,
M2 (executable diagram and `colCount` equal `colG` of `gevs`), M7 (the finite computation) and
`topHypQ6` from `ReidThm`. The hypothesis of paper 2 shrinks from "colourings are invariant" (topology
plus algebra) to a textbook theorem of elementary geometry, with the algebra proved.

Stage B (M3-M6, weeks). Prove `ReidThm` itself.

Why B is long (found while planning M4-M5). The classical proof subdivides the Delta-triangle so that each
piece contains at most one diagram feature (a vertex or a crossing) in its drawing. Features can lie on
one line through the apex for every direction (a 3D line through the apex meeting two strands), so a
generic projection direction does not separate them, and the pieces need a second subdivision (by
radius). A fan from the apex (thin triangles c p_k p_{k+1}, k = 0..N, with p_k on the old edge) handles
the angular order; ties need the radial split. Expect 15 or more local cases, each about 150 lines
(`PHASE3_PLAN.md` C2c), plus the perturbation argument.

## 5. Rules

* New Lean files go into this directory (`lean44/`), never into `lean42/` or `lean/`.
* No `sorry`, `axiom`, `native_decide`, `implemented_by`. Unfinished files go to `wip/`, outside the
  library. `#print axioms` must show only propext, Classical.choice, Quot.sound.
* Writing rules of `CLAUDE.md`: each file opens with what it proves and which book section it follows
  (Burde-Zieschang, Def. 1.6, 1.7, 1.11; Lickorish Ch. 1); every case written out.

## 6. Environment (30 Nov)

Toolchain `leanprover/lean4:v4.25.2` is installed (elan from GitHub, archive unpacked by hand). The
Mathlib cache hosts `mathlib4.lean-cache.cloud` and `lakecache.blob.core.windows.net` are blocked and the
user declined to allow them, so Mathlib is built from source (`lake update`, then `lake build Lean42`,
about 70 minutes on 4 cores; `.lake/` is git-ignored).

## 7. CompCert cannot become a kernel theorem with the present search (30 Nov, measured)

Request: make both hypotheses of `Len52.no_short` theorems. `TopHyp` can (sections 3-4); `CompCert` cannot, for size.

* `CompCert` is 1358 closed Boolean terms, about 2.27e12 search nodes. The compiled program does 5e5 nodes per second per core.
* The kernel (`decide +kernel`, Lean 4.25.0, `ulimit -s unlimited`, `maxHeartbeats 0`) on the smallest parts of
  `Len52.checkPart`: n = 10 (1 189 nodes) aborts with "Stack overflow detected"; n = 6 (41 nodes) did not finish in
  9 minutes. So the kernel is at least six orders of magnitude slower than the compiled program, and 2.27e12
  nodes is out of reach by about a factor 1e6 or more, before any restructuring of the search for the kernel.
* The only other kernel-free route, `native_decide`, adds the axiom `Lean.ofReduceBool` and trusts the compiler,
  which the rules of this repository forbid and which does not make the computation a kernel theorem anyway.
* What would work: a much smaller search (new DMON tests that cut the nodes by about 1e6 before n = 34), or a
  certificate format that the kernel checks in time linear in a small object. Neither exists.

`TopHyp` for `Len52` needs, in addition to M2-M7, a bridge from `Len52.diagram` (paper 1, Mathlib-free, integer
data) to the Gauss-code count of `Lean42/PolyGauss.lean`: the Fox rows `2 x_over - x_in - x_out` over `Z/7` are the
dihedral quandle `R_7` colourings of the arcs, and `HasNontrivialColoring` is "count > 7".

## 8. Go-ahead and architecture (1 Dec 2026)

The user asked for the full proof (Stage B). Decisions:

* **lean44 depends on the real `Len52`** (`[[require]] name = "len52" path = "../lean"` in `lakefile.toml`;
  checked: `import Len52` works under Lean 4.25.2 and `#print axioms Len52.no_short` gives propext,
  Classical.choice, Quot.sound). So the end theorem applies `Len52.no_short` itself, with
  `T = Lean42.KnotType P`, `hT` from `Lean42.knotClass` (the two `KnotClass` structures are copies of each other;
  a one-line field-by-field transfer), and `hTop` proved here. Only `CompCert` stays a hypothesis (section 7).
  The first build of Len52 under 4.25.2 overwrites its 4.25.0 oleans in `lean/.lake` (git-ignored, harmless).
* **TopHyp needed**: for `D` in `colorDirs` (six directions) and every `w` with `KnotType P w`:
  `Len52.diagram D w = some cs -> HasNontrivialColoring D w`. Route: M2 bridge to `colP`, M3-M5 invariance
  along an `Equiv` chain (Delta-moves by sweeping, or fine triangulation with at most one feature per cell), M6-M7
  the finite computation on the 48 images of `P` at the six directions (count 49 > 7).
* **Sources** (books are local copies, never committed; the proofs are written here, these are for fidelity and
  to cross-check each case): Burde-Zieschang, *Knots*, 2nd ed., Ch. 1 B-C (Def. 1.6, 1.7, 1.11, Prop. 1.10, 1.14);
  Lickorish, GTM 175, Ch. 1 (Thm 1.5, 1.8); Reidemeister, *Knotentheorie* (1932) Ch. I and *Elementare Begruendung
  der Knotentheorie* (1927); Prasolov-Sossinsky, *Knots, Links, Braids and 3-Manifolds*, Ch. 1; Murasugi, *Knot
  Theory and Its Applications*, Ch. 1; Cromwell, *Knots and Links*, Ch. 1-2.

## 9. Plan after the ideation report (1 Dec 2026)

`ideation/DELTA_TO_R.md` (Opus agent, medium effort) replaces M4-M6 of section 4. Its claims are checked only by an
exact-rational simulation (160 Delta-moves, about 1900 steps) and by hand; every statement is to be re-proved in Lean,
and a failing lemma there is a flaw of the design, not of the kernel. Route: a fan from a generic point `b*` of the old
edge next to `b`; 10 local cases (S/V, A0, A1s, A1r, FBR, FBB, FRR, FX, C-first, C-last: renamings, R2, R3, R1);
Lemma H (strands over a free triangle are on one side); one Sign Lemma `det(d_S, d_e) = kappa_S * O * Delta lambda_S`.
Needs one addition to `Gauss.lean`: `colG_renameOn` (renaming injective only on the names that occur).

| step | content | lines | state |
|---|---|---|---|
| M2c-i | `Len52.diagram` as a recursion (`diagram_eq`), `scan_spec` | 250 | **done** (`DiagramLoops.lean`) |
| M2c-ii | `PosDen`, `DistinctPos` from `scan_spec` (`DiagramSpec.lean`, `examine_crossing`, `pr_img`, `crossing_facts`), and `hasNontrivialColoring_of_colG`: a successful diagram with `7 < colG R7 (codeOf cs)` has a non-trivial colouring | 450 | **done** |
| M2c-iii | **pair level done** (`PairBridge.lean`: `prj_ptOf`, `pd_den`, `prms_eq`, `height_diff`, `xing_none_of_examine`, `xing_some_of_examine`); still to do: non-adjacent index pairs against `nonAdj`; `codeOf cs` against `gevs a b (edges (wpoly w))` up to renaming (sorted per edge, signs irrelevant for `R7`) | 700 | next |
| M3' | chain-wide rational direction near `D`, openness at both ends of the chain | 800 | |
| R | `ColEq` (same count for every quandle; replaces the inductive `Rm`), `colG_renameOn`, wrappers of R1, R2 (R3a, R3b when the case FX needs them) | 200 | **done** except the R3 wrappers (`Rm.lean`) |
| T | sorting (S1, S2), planar toolkit (frame, SL, XL, PL, LT) | 650 | |
| H | Lemma H (heights over a free triangle) | 200 | **H0, H1 done** (`LemmaH.lean`: barycentric frame, `recon`, `H0`, `H1`; the design's statement and proof work as written); H2, H3 and the one-bit consequence still to do |
| L | local configuration of one fan triangle (W, CL, O1, O2, SL') | 600 | |
| C | backbone lemma and the 9 fan/corner cases | 1500 | |
| SV | bisection, merge, vertical and degenerate Delta-moves | 300 | |
| F | the construction (features, `s*`, critical values, fan points, FanL, contents, genericity of `P_k`) and assembly | 1400 | riskiest |
| Q | lattice symmetries (`Equiv.map`), the finite computation for the 48 images at the six directions, `topHyp` for `Len52`, `no_short` for the Delta-class | 700 | |

Total about 7500 lines; done so far about 1250 (M1 310, ColSem 630, SortedPos 130, FoxBridge 450, DiagramLoops 250,
counted together).

## 10. State and decisions (1 Dec 2026, evening; goal: `TopHyp` proven)

Goal set by the user: "TopHyp is proven" (a Lean theorem, no sorry; hypotheses only the definitions).

**Target theorem.** `Len52.TopHyp` quantifies over all directions D, but `Len52.colorCheck_sound` only produces D from the six
`colorDirs` (its proof does: `colorCheckD_isSome`, `colorCheckD_sound` are public). So prove
`TopHyp6 T := forall D in colorDirs, forall w, T w -> (diagram D w).isSome -> HasNontrivialColoring D w` for `T = KnotType P36`
(Delta-class of the 36-step polygon, Lean42.Knot) and re-prove `no_short` with `TopHyp6` (copy of `Len52.Main`, 20 lines).
Direction independence (wall crossing) is NOT needed.

**Finite computation (checked in Python, `check/critique/latk.py`):** all 48 lattice images of `w_36` at all 6 `colorDirs` are
regular and have exactly 49 Fox 7-colourings (288 of 288). All six directions have Dz > 0.

**Route for one `w` in the class at one `D`:** `w ~ sigma(P36)` by an `Equiv` chain `P_0 .. P_m` of simple polygons.
(1) choose a rational direction `d` near `D` such that every `P_k` is generic for `d` (A1: bad directions on a line are finite;
each atomic condition is an affine or quadratic polynomial in (alpha, beta) that is not zero for a simple polygon; choose the slope
of the line outside finitely many values);
(2) openness at both ends: `P_0`, `P_m` regular at `D` implies `gevs` at `d` equals `gevs` at `D` for `d` close to `D`;
(3) each Delta-move between `d`-generic polygons is `ColEq` (design `ideation/DELTA_TO_R.md`); rotation, reversal, translation:
`PolyGauss` (done for rotation, translation; reversal to do);
(4) the count at `D` of `sigma(P36)` is 49 (finite computation, `decide`), so the count of `w` is 49 > 7, and
`hasNontrivialColoring_of_colG` + the list-level match `codeOf cs` / `gevs` give `HasNontrivialColoring D w`.

**Order of work** (certain first): M2c-iii list level; then Gen and A1; then the Delta-move core (T, H2/H3, L, C, SV, F); then the
chain, the finite computation, `no_short6`.

## 11. Progress log (2 Dec 2026)

Done and building (`lake build Lean42`, axioms propext/Classical.choice/Quot.sound): M2c complete
(`Match.lean`: `hasNontrivialColoring_of_colP`: a polygon word whose regular diagram has `7 < colP R7 a b (wpoly w)` has a
non-trivial Fox colouring).  Delta core, local layer: `Xing` (XL: crossing iff opposite line-function signs), `Surgery`
(`sortPar_eq_of_SS_perm`, `sortPar_map_mono`, `gap`), `Step` (`strand_surgery`, `step_rename`), `Frame` (barycentric frame,
crossings of a strand with the sides B, L, R), `Prof` (`three_sides`, `chords_meet`, `chords_meet_LB`), `Passive`/`Arc`/`Order`/
`StepA0` (**step A0: passive chords, `stepA0`**), `Side` (sides indexed by `Fin 3`, `den_side`, `two_feet_slope`, `chord_open`),
`Strand` (`chord_gap`, `strand_map`), `TwoCross` (`two_cross`: same over bit, sign relation `kap i * kap j`), `StrandTwo`
(`strand_two_code`), `Arc2` (`arc_unified`: arc code from a monotone map of events), `Order2` (`crosser_first_B`),
`StepA1s` (**step A1s: `stepA1s`**).  Lemma H0/H1 in `LemmaH`.

Still to do for the Delta core (design `ideation/DELTA_TO_R.md`): A1r (R2 insertion on the crosser strand), FBR (bent chord, renaming
across two consecutive strands), FBB, FRR (R2), FX (R3, needs the R3 wrappers and the 3-line identity), C-first, C-last (R1),
S/V (bisection `c` on the segment `ab`: pure renaming, Phi from `arc_unified`), then the fan construction (2.8), `Gen`,
chain-wide direction, openness, `Equiv.map`, the finite computation (plan: for each of the 48 images and 6 directions use the
Len52 kernel certificate `hasColoringWitness` for the word and a lower bound `card ArcSol <= colG`, the converse of `colG_le_card`).
Pitfall: `lake env lean` has `autoImplicit` on, `lake build` has it off; always confirm with `lake build`.

Update (2 Dec 2026, later): also done and building with clean axioms: `R2Pairs` (`colEq_R2_two`: R2 with the two pairs in either order),
`Arc2.arc_extra`/`perm_arc2` (arc code with extra events), `StepA1r` (**`stepA1r`**: crosser of `L` and `R`, R2 insertion, with `a1r_e0`,
`a1r_arc`, `a1r_cls`, `cls_aux`), `StepCFirst` (**`stepCFirst`**: corner strand at `a`, R1 insertion, `cfirst_g`, `cfirst_arc`),
pure lemmas `chords_meet_LB`, `chords_meet_LR`, `chords_meet_corner` in `Prof`, bridges `crosser_first_B/R`, `corner_first_R` in `Order2`.
Pattern for a new step lemma (pre = [] with the moving edge first, rotation handles the general position): (1) classify strands
(`A1rCls`-style), (2) strand codes via `a0_strand` / `strand_two_code` / `strand_surgery` + `sortPar_snoc_max`, (3) the arc code via
`arc_unified` / `arc_extra` (needs `perm_arc2`, a monotone `Phi` using `PhiA1r`, and the order lemmas), (4) assemble with
`step_rename` / `colEq_R1_cyc` / `colEq_R2_two`, with cid-goodness checks for `hX`/`hrest`.
Remaining local steps: C-last (two path edges to one), S/V bisection (`c = lerp a b mu`), FBR, FBB, FRR (vertex features: arms, the
two consecutive strands, `sortPar_snoc_max` / a `sortPar_cons_min`), FX (R3, Gauss.R3a/R3b wrappers).

Update (2 Dec 2026, evening): also done, axioms clean: `StepCLast` (`stepCLast`, R1 removal at the corner b), `Bisect`/`StepBisect`
(`stepBisect`: bisecting an edge at `lerp3 a b mu`, pure renaming; also the merge by symmetry). Local steps done: A0, A1s, A1r, C-first,
C-last, S/V. Still to do: FBR, FBB, FRR (vertex features), FX (R3), then the fan construction (2.8), Gen / chain-wide direction /
openness, `Equiv.map` for the 48 symmetries, the finite computation (Len52 `hasColoringWitness` + converse of `colG_le_card`),
reversal invariance, assembly of `TopHyp6 (KnotType P36)` and `no_short6`.

## 12. Progress log (2 Dec 2026, late)

Done, building, axioms propext / Classical.choice / Quot.sound:
* **Delta-move theorem** `delta_colEq` (`FanDelta.lean`): `Simple P`, `Simple P'`, `tri a b c ∩ pset P = seg a b`,
  `Odet α β a b c ≠ 0`, `Gen` of both edge lists give `ColEq (gevs (edges P)) (gevs (edges P'))`. Built from the fan
  walk: `FanMergeFan`, `FanTrans`, `FanLists`, `FanWalk` (`walk_bisect`, `walk_first`, `walk_step`, `walk_last`),
  `FanRec` (recursion over the critical slopes, `FanCtx.delta`).
* **No triple points** `noTriple_line` (`TripleIII.lean`): the conic case (iii) by the classification of factoring
  quadratic forms (`cls_forms`); with `exists_good_slope` (`BadDir.lean`) this gives `exists_reg_line`: a line of
  directions along which every polygon of a finite list is `Reg` off a finite set of `ε`, with the slope outside any
  given finite set.

Still to do for `TopHyp6 (KnotType P36)`:
1. Chain: turn `Equiv` (an `EqvGen`) into a list of simple polygons; at a direction where all are `Reg` and every
   non-collinear Delta-triangle is drawn non-degenerate (`Odet ≠ 0`, a finite set of slopes and of `ε`), compose
   `delta_colEq`, the collinear Delta-move (a bisection, `merge_bis`), rotation and translation (`PolyGauss`).
2. Reversal: `colP R7` is unchanged by reversing the polygon (the transfer matrices of an involutory quandle are
   symmetric, so the trace of the reversed product is the same).
3. Openness at the two ends of the chain: a polygon regular at `D` has the same count at `D + ε η` for small `ε`.
4. The 48 images of `P36` at the six directions: count `> 7` (a non-constant Fox colouring as a kernel-checked
   witness, and `colG` at least the number of arc solutions).
5. Assembly of `TopHyp6` and `no_short6`.

## 13. TopHyp proven (2 Dec 2026)

`Lean42.topHyp6_P36 : TopHyp6 (KnotType P36)` (`Lean42/TopHypProof.lean`), axioms propext, Classical.choice,
Quot.sound; no sorry, axiom or native_decide in `Lean42/`.  `P36 := wpoly Len52.w52`.
Corollary `Lean42.no_short_P36 : Len52.CompCert → ∀ w, KnotType P36 w → 36 ≤ w.length` (`no_short6` with
`knotClass_transfer (knotClass P36)`); `CompCert` stays a hypothesis.

Last steps:
* `SimpleRev.lean`: `Simple.reverse`, `Simple.of_reverse`.
* `Open.lean` (namespace `Opn`): `gevs_open` without the distinct-lines hypothesis; the collinear disjoint case
  is `pairA_coll`.
* `TopHypProof.lean`: `chain_simple`, `colP_equiv` (two `Equiv` polygons regular at `d0` have the same count at
  `d0`), `topHyp6_P36`, `no_short_P36`.
* Name clashes removed so that the whole library `Lean42` builds in one import.
