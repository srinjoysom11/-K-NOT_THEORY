# Sharp or cut: a plan that would give 4 alpha <= L

**Status.** The best bound with a written proof is still 34/9 (file 11). This file has a new construction, argued by hand, and one inequality, tested by computer. **If both are proved, then 4 alpha(K) <= Len(K) for every nontrivial knot.** The conjecture has + 4 on top; this file says nothing about that constant.


**Read Section 6 first (2026-12-25):** Conjectures S and S' are false for strands that only obey the short-word and one-flip lemmas. They are open for shortest polygons.

## 1. The construction
Fix an axis (a *view*). As in file 10, a cell is a site of the plane where the polygon enters by one side and leaves by another, with a vertical run of l edges between. A cell *turns* if the two horizontal edges are perpendicular. For every turning cell with l = 0 or 1 choose freely, in each view:
- **cut** (the rule of files 10 and 11): one piece between the midpoints of the two sides, in a diagonal direction, at level k + d/2;
- **sharp**: two half pieces through the site, in the directions of the two edges, at levels k and k + d. The joint between them is at the site.

All other cells are as before. All cut is the old rule. All sharp has T + F = C/2 in all examples computed, which is Theorem 1 (6 alpha <= L + C). So the two bounds are the two ends of one family, and a change from one kind to the other costs only what the joints show.

The heights are those of file 10: a piece of direction phi at level m/2 gets the height in its window for c, and the mean cost of a joint is max(|D|/2, |t|). Let X be the turning excess plus the mean number of wrong crossings, summed over the three views. As before

    3 alpha <= L/2 + X.

**Crossings in a chain (corrected).** An earlier version let a crossing use any half piece of a sharp strand. That is wrong in a mixed cell; the Lean agent found the gap. Let two strands run through common sides. At each common side one of them is left of the other; we may choose which. The choice fixes the crossings in each cell:
- *Both cut, or both straight:* no crossing if the order stays, one crossing of the two pieces if it changes.
- *Both sharp, turning together:* the crossings are at right angles, so they are never in the wrong order (`below_of_perp` in Lean).
- *One sharp, one cut, turning together:* the sharp strand passes through the site, outside the diagonal. At each of the two sides where it is on the inner side, it crosses the diagonal once with its half piece at that side, at an angle of 1/4. This can be wrong. It is free only if the sharp strand is outside at both sides.
- *Cells where the strands separate:* if one is cut, a needed crossing uses the half pieces at the common side. If neither is cut and one is sharp, it is at a right angle and free.

The cost of a chain is the least number of wrong crossings over all choices of the orders, the same choice for both structures, for each of the four phases of c. Chains with a free end count too, since a mixed cell can cost without a change of order. Program: `chain` in `corridors/sharp_or_cut_sides.cpp`.

*Still to be written carefully:* several strands in one square, crossings of strands without a common side, and closed chains (they occur in the periodic test packings, not in polygons; the program does not count them).

## 2. The inequality
**Conjecture S.** For a closed lattice polygon without a,b,-a, some choice of sharp and cut cells has X <= L/4.

*It gives slope 4:* 3 alpha <= L/2 + L/4 = 3L/4. A shortest polygon of a nontrivial knot has no a,b,-a (`open_moves`, proved in Lean).

**The simple rule fails.** "Least turning, and then as many sharp cells as possible" does not look at the neighbours. With the correct cost of mixed cells it breaks the limit by up to 0.06 per edge: on the 4x4x3 torus, strands `nuneddenunnuneddenun` from 0, `eueede` from 1, `eddssddeeuunnuue` from 5, it gives X = 13, while 10.5 is allowed and all cut gives 9. So the choice must depend on the neighbours, or avoid mixed cells.

**The separate rule (current candidate).** In each view:
1. Choose sharp and cut cells with the least turning T, and among those choices as many sharp cells as possible.
2. If two turning strands are neighbours over a site (level difference less than 2), have a common side there, and one is sharp and the other cut, make the sharp one cut. Repeat until nothing changes.

In the tests step 2 never changes T. After step 2 a sharp cell shares a side only with straight or sharp neighbours, so every crossing in it is at a right angle and free. In all other cells the crossings are those of all cut. So X is never larger than for all cut, and the 34/9 bound is kept.

**Conjecture S'.** X <= L/4 for the separate rule. It implies Conjecture S, and with Section 1 it gives 4 alpha <= L.

An earlier version of step 2, only for strands that turn together, fails by up to 0.023 per edge (4x3x4 torus, `neusuennwwnneusuenneen` from 0 and `wdndesswwssedndwsswwss` from 1).

## 3. Tests (all with the corrected cost)
| Test | Result |
|---|---|
| Packings that broke earlier targets (A, J25, J34, the three regions of file 12) | best choice X <= L/4 in all. Packing A: X = 18, allowed 24.75, old rule 27 |
| All cut, all sharp | give the old T + F' and C/2 on these packings |
| Search against the best choice (`sharp_or_cut_search.cpp`, 29 runs on tori with sides 3 to 6; excluded: a,b,-a, box words, short cuts in thin boxes, closed strands) | no violation; equality reached in 20 runs |
| Search against the simple rule | fails, see above |
| Search against the separate rule (`separate_rule.cpp` with STACK=1 STRICT=1; 58 runs, 14 million evaluations) | no violation; equality reached in 36 runs; T never changed in step 2; never worse than all cut |
| 273 stored polygons, separate rule | X <= L/4 always, least room 1.5; never below the known arc index |
| 273 stored polygons of 249 knot types without a,b,-a | best choice: X <= L/4 always (least room 1.5, at the trefoil), and (L/2 + X)/3 is never below the known arc index |

"Best choice" is found by local descent, so it is an upper bound for the true minimum; this is the safe side. The searches do not prove Conjecture S.

## 4. How to prove it
1. *Construction.* Write Section 1 in full; in Lean, a cell builder with a free choice per cell.
2. *Step 1 is local.* Describe the sharp cells of least turning by a few edges, and show that step 2 does not change T.
3. *Crossings.* A chain can cost only if it has no sharp cell. So every turning cell in it was cut in step 1, or was made cut in step 2 by a third strand over the same site. The second case is the new difficulty.
4. *Payments.* Use `cell_lp.py` with the new list. All words with T = L/4 should then be free of payments. If a local payment scheme with total L/4 exists, the proof is a finite check as in file 11.

## 5. First steps of a proof (nothing here is a proof of a new bound)
**Step 1 is local.** Call a cell *flat* if its vertical run is 0. In 350,000 random turning cells the result of step 1 depended only on the two neighbour cells, without an exception (`corridors/sharp_local.cpp`). In words:
- a flat corner is sharp if and only if each neighbour cell is flat and straight, or has run 1 and turns to the same side;
- a corner with run 1 is sharp unless a neighbour cell is flat and turns to the other side.

To prove this one compares the cost of the joints next to the cell. Not written yet.

**A simpler rule passes too.** In step 1 keep only the corners a,a,b,b sharp (flat, with flat straight cells on both sides), then do step 2. 31 runs: no violation, equality in 22; no violation on the 273 stored polygons (`separate_rule.cpp`, PAT=1 STACK=1 STRICT=1). Step 2 cannot be left out: without it the excess is up to 0.039 per edge.

**Payments between two strands** (`corridors/sharp_lp.py`, floating point). Only chains without a corner that step 1 makes sharp are counted. *Chains with a corner that is cut only because of a third strand are left out, so these numbers are what one could hope for, not bounds.*

| Rule | Payment sees | Chains that can cost | Slope |
|---|---|---|---|
| all cut (file 11) | 2 edges each way | 49 (up to 5 cells) | 3.7778 |
| full rule | 2 edges | 24 (up to 5 cells) | 3.7778 |
| full rule | 3 edges | 14 and 24 (up to 4 and 5 cells) | **42/11 = 3.8182** |
| simple rule | 2 and 3 edges | 23 and 49 (up to 4 and 5 cells) | 3.7778 |

Longer chains, up to 7 cells: all cut 3.7778 with 243 chains (2 edges), full rule 42/11 with 86 chains (3 edges), simple rule 3.7778 with 243 chains (3 edges). With only 5 cells all cut gives 3.774, because the program makes a chain that is broken off pay in full.
For the full rule the blocking strand can be the single word e,e,e,n,e,e,s repeated.

**What blocks 4 now.** One chain carries nearly all the weight: a strand that goes straight for three edges, and above or below it a strand a,b,a or a,b,-a with its middle edge along it. The program lets such a neighbour sit on all four sides of a straight piece, everywhere at once, and every one of them with its least room. The packing searches never find this. So the missing step is a statement about three or more strands: neighbours on different sides of one straight piece get in each other's way, or have room elsewhere.

**Next.**
1. Corners cut because of a third strand: show that the strand that forces the cut has room to pay.
2. Enumerate all ways to place such neighbours on the four sides of a straight piece of three edges, and use the joint list in the program in place of four independent sides.

## 6. Pinwheels: Conjectures S and S' need shortest strands
**Slack.** Multiply the cost of all wrong crossings by a factor. Payments between two strands reach slope 4 only for a factor up to 0.75 (chains up to 7 cells, payments that see 3 edges). In the random searches the inequality held at 1.05 and 1.15 (19 runs) and failed at 1.25. A proof needs 1. Payments by whole 2x2x2 blocks, with one class per edge or site, give no gain (`corridors/pinwheel/win.py`).

**The obstruction is real.** What limits the payments is a straight piece a,a,a with a jog a',b,a' over its middle edge on all four sides. By hand this is a *pinwheel*: the four jogs turn the same way round, and they fill all 18 sites of the 2x3x3 box. A SAT solver finds repeating packings in which every a,a,a has its four jogs and every jog has a straight piece on both sides.

**These packings break the inequality.** Torus 4x4x4, sites numbered (x*4+y)*4+z:
`eennwwwddeeesswwwdde` from 0, `esswss` from 1, `ennwnn` from 3, `euuwuu` from 4, `eddwdd` from 12. 44 edges, X = 12, allowed 11. **The best choice of sharp and cut also gives 12.** All strands are infinite, all words pass the rules for short words, and no single flip gives a short-cut. The largest excess seen is 2 on 88 edges.

So Conjectures S and S' are **false for strands that only obey the lemmas we have proved**. My earlier 58 searches missed this: they are random, and such packings are rare.

**But they are not shortest.** The packing above gets shorter in 6 moves (flips, and one step that first makes it longer). So S and S' are still open for shortest polygons, and *a proof must use shortening moves of several steps*. This is new: the proof of 34/9 uses only short words.

**How large are the moves?** One packing (4x4x8, 92 edges, X = 24, allowed 23: `eeunnuwwwnneeeuuwwwnneeeuuwwwsseeeunnuwwwsse` from 0, `esuwusesuwusesuwunenuwus` from 1, `esuwusesuwunenuwusesuwus` from 3) did not shorten when all moves were kept in a 4x4x4 box (8 places tried, 10 seconds each), and did in a 5x5x5 box, with patterns of 80 to 100 edges and empty sites. A larger box or a longer search could give smaller patterns; I have not shown that they are needed.

**Hunt for a jammed one** (`corridors/pinwheel/run_hunt.py`; only packings in which all pinwheel contacts are used):

| Torus | At most | Result |
|---|---|---|
| 4x4x4 | 47 edges | none left after 12 rounds, a complete search |
| 4x4x8 | 95 edges | stopped by the time limit after 90 rounds; every packing found gets shorter |
| 6x6x6 | 111 edges | stopped by the time limit after 52 rounds; every packing found gets shorter |

No jammed packing that breaks the inequality is known. One would refute S and S' for infinite strands.

**What this means for the plan.**
1. The two-strand target 42/11 (Section 5) is below the 3/(1/2 + 24/88) = 3.88 that the pinwheel packings above allow, so they do not rule it out.
2. Slope 4 by this curve needs a list of shortening patterns, found and checked by computer, that removes every pinwheel packing that breaks the inequality. Whether a finite list is enough is not known.

## 7. The third strand (correction to Section 5, and a first attempt that fails)
Section 5 left out more than it said. Step 2 can also cut a sharp corner of one strand because of the *other strand of the same pair* (it turns there and is cut). `corridors/sharp_lp_pairs.py` includes these chains: 30 types up to 4 cells and 67 up to 5. The value is still **42/11** (payments that see 3 edges). It is still not a bound.

What is missing are chains in which a corner is cut only because of a third strand u: 19 types up to 4 cells, 44 up to 5. If they are counted like all others, the value falls back to 34/9.

**Tried:** u makes one extra payment, the same least amount from every cell where u may turn without being sharp (`corridors/sharp_lp_third.py`). **No gain:** 34/9 again. The test is crude, because 231 cell classes must all be able to pay.

**Next:** treat s, t, u together. Let s be the strand whose corner is cut. If the chain of s and u costs nothing, what s and u pay on that side is free and can be used for s and t. So only the case that both chains cost is hard. List it.

