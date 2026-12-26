# Tools of the older phase (files 01 to 09)

For files 10 to 17 see `corridors/`, and the READMEs in `corridors/contest/` and `corridors/pinwheel/`. The current program is `corridors/best_heights/neighbour_lp_mix.py`; its test is in the README at the root.

Scripts are in `../arc_index/`, `experiments/lattice_heights/` (LH) and `experiments/lattice_halving/` (HV). Run Python scripts **from their own folder**. They need numpy and scipy.
C++: `g++ -O2 -std=c++17 file.cpp -o name`. All compile. Put binaries outside the repository.
"Checked" = run again on 25 December 2026 for this handoff, with the output shown.

## Part of the proofs
| Command | Purpose | Checked output |
|---|---|---|
| `arc_index/check_words.py` | the finite computation in the proof of 29/9, integers | 2262 words, 9534 arcs, 3 rounds, largest value 13, claim HOLDS |

## Tests of the proofs
| Command | Purpose | Checked output |
|---|---|---|
| `arc_index/check_heights.py` | explicit heights of the first theorem, exact | 249 checked, 188 with C <= L/2 |
| `arc_index/check_order.py polygons.txt 3` | halved polygons, all crossings; second argument = number of sign choices | 1494 views, 1977 hooks, wrong orders between diagonal steps: 0 |
| LH `thm < ../../../lattice_conjecture/data/polygons_1295.txt` | first theorem on 1295 polygons | order violations 0, below alpha 0 |

## Heights and optimum
| Command | Purpose | Checked output |
|---|---|---|
| LH `W.py 249` | least cost W for each axis, all table polygons, linear programs | contradictions 0; W = alpha for 218; max of min W - (L/4 - 1) is 0 |
| LH `W.hpp` | the same by minimum cut, plus the class `Walk` (BFACF moves keep the knot type) | used by `ann`, `minX`, `minC` |
| LH `ann L seed seconds adj mode [word]` | annealing; mode `sum` (excess over 3L/4) or `min` (over L/4). Without a word it starts from the square, so it finds **unknots** | `ann 40 1 20 0 sum`: best 0.500 |
| LH `minX T < file`, `minC T < file` | T seconds per knot: least L + C, least C at fixed L. Input lines: name alpha word | works on `tab.txt` |
| LH `diag.py tab.txt` | cut-corner bound with fixed directions | contradictions 0; worst sum/L 0.7222 at 9_1 |
| LH `coil L seed seconds irr word` | search for polygons without a, b, -a with large excess | works |

## Worst cases over all words
| Command | Meaning | Checked output |
|---|---|---|
| LH `turn.py 5`, `turn2.py 5`, `turn3.py 5` | greatest mean turning T, three versions | 0.5; 0.375; 0.3 (`suuswdnndw`) |
| LH `turn4.py 5 4` | T + F, first sharing | 0.375, slope 24/7 |
| LH `turn5.py 5 4`, `turn6.py 5 4` | T + F, better sharing | 1/3, prints "18/5" (**not a theorem**, see the gap) |
| LH `turn7.py 6 14/5` | charge at vertices | 0.33, prints 300/83 (**not a theorem**) |
| LH `turn8.py 6 0` | turning alone, lone straight vertices diagonal | 0.3, ceiling 15/4 |
| LH `coils.py 6` | turning under Rule 2, periods up to the argument (10 takes minutes) | period 6: 0.1875 |
| LH `price 1 en sddndd ...` | least price of a word; first argument = grid | `en` 0.2500, `sddndd` 0.1667, `suuswdnndw` 0.1000 |
| LH `price2 2 climb 12 1 15` | grid, climb, period, seed, seconds | max 0.2500 |
| LH `allwords_v1 G K B LIM H` | certificate for all words: grid, K, kept choices, limit on states, no return within H steps | `1 6 200 3000000 6`: price <= 0.3000 in 0.5 s. The certificate 1/4 needs G = 2, H = 8, B = 250 and much memory |
| LH `allwords_v2_corrected`, `allwords_v3_split` | corrected payment rules | not run again |
| HV `cyc.py`, `lp.py 3` | body diagonals, mix with the axis bound | 1/3 |
| HV `mu.py`, `pay.py`, `blk.py` | mix of bounds, payments, the blocking word | run without error |

Also there: `per`, `per2`, `ring`, `ham.py` (searches for counterexamples), `stress.py`, `axis.py`, `axis2.py`, `climb.py`. `check_3a.py` is an older copy of `check_heights.py`.

## Test words
| Word | Use |
|---|---|
| `wwwdsseennnuusswdddeeuun` | shortest trefoil, equality in all statements |
| `eeeeennwwwwusssseennnnnddsssswuuuunndddddeeuuuuswwwwdd` | 9_40 with L = 54, C = 18, equality in 6 alpha + 6 <= L + C |
| `enuenwdnwsdwseus` | unknot, no slack on one axis |
| `en`, `enu` (repeated) | staircase; the worst word for axis and body-diagonal bounds |
| `suuswdnndw` | coil, turning 0.30 with fixed directions |
| `enuwwdswuu` | worst turning under Rule 2 up to period 10: 0.2125 |
| `sddndd`, `eeneesswss`, `nnee` | broke the first payment rule, the coarse grid, the no-leaning rule |
| `dseendwssednwwsdennw` | stops every mix of halving and axis bound at 10/3 |

Repeated words are open paths, not polygons. A bound for closed walks in the word graph covers them too.

## Pitfalls
1. `ann` and `climb.py` without a knotted start word only show unknots. The conjecture says nothing about them.
2. In `check_order.py` the small numbers must be separated: concavity >> random nudge >> eps. Otherwise collinear steps seem to cross. This once produced 64 false errors.
3. The large certificates use several GB. Two at the same time ran out of memory on a machine with 15 GB.
4. A coarse grid of directions gives upper bounds for prices that are too high. Do not conclude "counterexample" from it.
5. Names: 10_83 and 10_86 are exchanged between KnotInfo and SnapPy.
6. In tables `len` is a known length, not Len.
7. Many scripts read `../sc.csv` and `../inv.csv`, which exist in `experiments/`.
