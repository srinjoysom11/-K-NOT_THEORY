# The conjecture Len(K) >= 4 alpha(K) + 4: index of the notes

**Conjecture.** For every nontrivial knot K, Len(K) >= 4 alpha(K) + 4, with equality only for the trefoil.
Len(K) is the least number of edges of a cubic lattice polygon of type K. alpha(K) is the arc index.

**Status: open.** Best bound with a written proof: **Len(K) >= (34/9) alpha(K)**, 34/9 = 3.778 (`11_CELL_PAYMENTS_34_9.md`, 25 December 2026). Before that: 117/32 = 3.656 and 29/9 = 3.222. **The bound 34/9 is proved in Lean** (`lean/lattice`, theorem `Lattice.Cut.thirty_four`, 26 December 2026) from two published theorems (isotopy extension, Edwards-Kirby; TB(K) + TB(mirror K) = -alpha(K), Dynnikov-Prasolov) and nothing else unproved. The Lean drawing differs from the one in files 10 and 11, so the text of those files still needs a referee.

New here? Read `../README.md` first: it has the current state and the short reading list. This page is the full index. Ropelength and other topics are on branch `research/handoff`.

## All files
Files 01 to 09 are the older phase. The present proof starts with file 10.

| File | Content |
|---|---|
| `01_CONJECTURE_AND_EVIDENCE.md` | exact statement, which cases are settled, data, sharper statements that would imply it |
| `02_METHOD_AND_PROOFS.md` | the method and the two proofs (slope 3 and slope 29/9), step by step |
| `03_ATTEMPT_LOG.md` | everything tried, in order, with what each attempt taught us |
| `04_DEAD_ENDS.md` | short table: idea, why it failed, what could revive it |
| `05_ROADS_TO_FOUR.md` | the routes to slope 4 and to the "+4" that are still open |
| `06_OPEN_PROBLEMS.md` | **what to do now**, with first steps; then the older list; a prompt for a new agent |
| `07_TOOLS.md` | every script, how to run it, expected output, test words, pitfalls |
| `08_LITERATURE.md` | sources, and what was and was not found |
| `09_NEON_FINDINGS_AND_LEADS.md` | Neon handoff: Empty-Box Shortcut Lemma, cut-corners audit, Leads 1–4, 5 out-of-the-box ideas |
| `10_CORRIDORS_AND_117_32.md` | Len >= (117/32) alpha = 3.656: the curve, heights, turning, chains. Read before file 11 |
| `11_CELL_PAYMENTS_34_9.md` | **Best constant now: Len >= (34/9) alpha = 3.778.** Better bookkeeping, one-second integer check, rule tester |
| `12_THREE_ROUTES_TO_FOUR.md` | Searches and plans for 4: the flip lemma, and the better of two bounds in each region. No new proven bound |
| `13_SHARP_OR_CUT.md` | One construction that contains both bounds, and one inequality that would give 4 alpha <= Len. False for strands that obey only the proved lemmas (Section 6), open for shortest polygons |
| `14_LITERATURE.md` | Papers found on 2026-12-25, what we can use from them, and which ones we still need |
| `15_NORMAL_FORM.md` | Choose the shortest polygon with the least cost. All packings that broke the earlier conjecture end below the limit. Not proved |
| `16_TWO_SIDES.md` | Conditional theorem: slope 4 follows if every straight joint pays on at most two of its four sides. The curve is the one already in Lean. The missing lemma is stated there |
| `17_BEST_HEIGHTS.md` | **Current line of attack.** Better heights make the known hard packings cheap; linear programs that look for a height rule that can be proved; what blocks them |
| `18_PARETO_AND_PINWHEEL_BOUNDS.md` | **New proved strengthenings of 34/9:** 24 alpha <= 7 L - C (complete 3-facet (L,C) envelope), global Signed Pinwheel-Excess Theorem (48 alpha <= 12 L + Sigma_signed), r=3 unified 36 alpha <= 9 L + Pi_{>=3}, exposed-surface bound 408 alpha + E(P) <= 108 L, and Z^3 refutation of the naive local Swap Lemma |
| `19_SYNTHESIS_AND_ATTACK_PLAYBOOK.md` | **Master synthesis & roadmap:** everything proved so far, the 5 proved walls, and prioritized attack angles for slope 4 (Len >= 4 alpha - c) and the +4 constant (Len >= 4 alpha + 4) |
| `20_SHARP_BAND_AND_NET_FLUX_W.md` | **Exact $W_{\text{true}}$ (with reversal jogs), net-flux closure (C12), and Width-1 Band $I_{p,g}(z)$:** 0/1176 closed crystals > 3L/4, 0/204 pinwheel violators > 3L/4 in $I_{p,g}$, and exact global all-words LP barrier (3.0 pure / 34/9 mixed) |
| `CLAIMS.md` | sign up here before you start |

## Status table
Labels: **PROVED** = written proof (not reviewed by a second person). **EXACT COMPUTATION** = finite, exact arithmetic. **NUMERICAL** = floating point or tests on examples. **SEARCH** = nothing found, no proof. **HEURISTIC** = plausible count. **GAP** = was claimed, proof is broken.

| Statement | Label | Where |
|---|---|---|
| 6 alpha <= L + C for every polygon with L edges, C corners, K nontrivial | PROVED | paper, first theorem |
| Len >= 3 alpha | PROVED | corollary |
| Len >= 4 alpha if some shortest polygon has C <= L/2 | PROVED | corollary |
| 72 alpha <= 37 L - 17 C for shortest polygons | PROVED, with an EXACT COMPUTATION | paper, Section 8 |
| **Len >= (29/9) alpha** | PROVED, with an EXACT COMPUTATION | paper, second theorem |
| 34 alpha <= 9 L (slope 3.7778) | PROVED in Lean (`Lattice.Cut.thirty_four`) + finite integer computation | `11_CELL_PAYMENTS_34_9.md`, `lean/lattice` |
| 24 alpha <= 7 L - C (complete 3-facet (L,C) Pareto envelope; strict gain whenever C != 10L/17, hence for all 34 not dividing Len(K)) | PROVED with a finite integer computation (`corridors/check_pareto_and_pinwheel.py`) | `18_PARETO_AND_PINWHEEL_BOUNDS.md` |
| 408 alpha + E(P) <= 108 L (exposed perpendicular cube-face strengthening of 34/9) | PROVED with a finite integer computation | `18_PARETO_AND_PINWHEEL_BOUNDS.md` |
| 48 alpha <= 12 L - Slack_pot(P) + Sigma_signed(P) <= 12 L + Pi_end(P) + 2 Pi_deep(P) (global signed pinwheel balance; <= 12 L on 1349/1349 knots & contest packings) | PROVED with a finite integer computation (`corridors/check_pareto_and_pinwheel.py`) | `18_PARETO_AND_PINWHEEL_BOUNDS.md` |
| 96 alpha <= 24 L + 3 Pi_end(P) + 2 Pi_deep(P) and 36 alpha <= 9 L + Pi_{>=3}(P) | PROVED with a finite integer computation (`corridors/check_pareto_and_pinwheel.py`) | `18_PARETO_AND_PINWHEEL_BOUNDS.md` |
| 3D Pinwheel Geodesic Rigidity (refutes naive local Swap Lemma of File 16 §7 in Z^3) | PROVED with a finite integer computation (`corridors/check_pareto_and_pinwheel.py`) | `18_PARETO_AND_PINWHEEL_BOUNDS.md` |
| 117 alpha <= 32 L (slope 3.65625) | PROVED with a finite integer computation (not yet reviewed by a second person) | `10_CORRIDORS_AND_117_32.md` |
| Empty-Box Shortcut Lemma (forbids `enuws` at k=5 and 12/14 chord-1 words at k=7) | PROVED (not yet reviewed by a second person) | `09_NEON_FINDINGS_AND_LEADS.md` |
| Cut-corners + Lemma 7 + Theorem 1 LP: 15/4 (half-cost) / 18/5 (two-sided) | EXACT COMPUTATION (charging & clamping proof audit open) | `09_NEON_FINDINGS_AND_LEADS.md` |
| Len >= (19/6) alpha, (24/7) alpha - const, 2 alpha | superseded | `03_ATTEMPT_LOG.md` |
| Len >= (18/5) alpha, (300/83) alpha | **GAP, do not cite** | `04_DEAD_ENDS.md` |
| 6 alpha + 6 <= L + C | open; SEARCH: holds on 249 knots, equality at 3_1 and 9_40 | `05_ROADS_TO_FOUR.md` |
| one axis is enough: min W <= L/4 - 1 for some shortest polygon | open; NUMERICAL: true for all 249 stored polygons, equality only at 3_1 | `05_ROADS_TO_FOUR.md` |
| Len >= 4 alpha + 4 for alpha <= 9 | rests on the project's exhaustive searches, which are computer results | `01_CONJECTURE_AND_EVIDENCE.md` |

The paper is `../arc_index/arc_index_bound.tex` (PDF next to it). The raw notes are `../arc_index/WORKING_NOTES.md`.

## Ground rules
1. The unknot is excluded: Len = 4 and alpha = 2.
2. The table of lengths gives **upper** bounds for Len, apart from the values that the exact searches prove. "Holds in the table" is not a proof.
3. Never call a bound proved because it passes the table. The smallest ratio Len/alpha there is 4.8, so the table cannot detect a false bound of 3.6.
4. Write a proof out in full before you announce the constant. Both false constants (3.6 and 3.614) looked finished until they were written out.
5. Assume only published theorems, quoted in the words of the source, with a reference.
6. No Lean theorem for Len(3_1) (owner's decision). No pull request unless the owner asks.
7. Record failures in `04_DEAD_ENDS.md`. They are as useful as progress.
