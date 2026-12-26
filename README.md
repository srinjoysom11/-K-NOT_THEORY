# Lattice length and arc index: Len(K) >= 4 alpha(K) - c

**Start here.** This branch holds only the research on this one inequality.

**Goal.** Prove that Len(K) >= 4 alpha(K) - c for every nontrivial knot K, with some constant c. (Full conjecture: Len(K) >= 4 alpha(K) + 4, equality only for the trefoil.)
Len(K) = least number of edges of a polygon of type K in the cubic lattice. alpha(K) = arc index. "Slope s" means a bound Len >= s alpha.

## Where we stand (26 December 2026)
| Statement | Status |
|---|---|
| **Len(K) >= (34/9) alpha(K)**, 34/9 = 3.778 | **proved in Lean** (`Lattice.Cut.thirty_four`), from two published theorems: isotopy extension (Edwards-Kirby) and TB(K) + TB(mirror K) = -alpha(K) (Dynnikov-Prasolov) |
| 6 alpha <= L + C (C = corners of the polygon) | proved in Lean (`six_alpha_le`), from the same two |
| Slope 4 if some shortest polygon has at most two used sides at every straight joint | written proof, integer computation, checked by its author only (file 16, Section 11) |
| Slope 4 - e for every e > 0 gives Len >= 4 alpha - 8 | short proof, two references not yet checked at the source (file 17, Section 5) |
| **Slope 4** | **open** |

## Read next (about 20 minutes)
1. `lattice_conjecture/06_OPEN_PROBLEMS.md`: what to do now, with first steps.
2. `lattice_conjecture/04_DEAD_ENDS.md`: what already failed. Please read it before you try an idea.
3. `lattice_conjecture/17_BEST_HEIGHTS.md`, Sections 1, 5 and 16 to 18: the current line of attack.
4. `lattice_conjecture/10_CORRIDORS_AND_117_32.md`, Sections 1 to 4: the geometry that everything uses.

Then sign up in `lattice_conjecture/CLAIMS.md`. The full index of files is `lattice_conjecture/README.md`.

## What is here
| Path | Content |
|---|---|
| `lattice_conjecture/` | notes 01 to 17, open problems, dead ends, claims |
| `lattice_conjecture/corridors/` | programs and data for files 10 to 17. The current program is in `corridors/best_heights/` |
| `lattice_conjecture/experiments/` | older programs, and the tables `inv.csv` (801 knots) and `sc.csv` |
| `lattice_conjecture/data/` | polygons and search results |
| `arc_index/` | the paper (it still states the older bound 29/9), its checks, raw notes |
| `lean/lattice/` | the Lean proof; start with `PLAN.md` |
| `lean/ropelength/` | Lean library that `lean/lattice` imports (links, isotopy, contact framing, arc index). Needed for the build |

## Set up and test
```bash
pip install numpy scipy python-sat ortools
```
```bash
cd lattice_conjecture/corridors/best_heights && g++ -O2 -o neighbour_search neighbour_search.cpp
```
A current program, about one minute; the last line that starts with `fixed` must show value 0.78571, slope 3.8182, violated 0 0:
```bash
cd lattice_conjecture/corridors/best_heights && python3 neighbour_lp_mix.py 3 2 1 6 - fixed
```
The finite computation behind 29/9 (integers), must print that the claim HOLDS:
```bash
cd arc_index && python3 check_words.py
```
Lean 4.25.0 with Mathlib v4.25.0. The first build is long:
```bash
cd lean/lattice && lake exe cache get && lake build
```

## Rules
- Keep apart: proved, exact computation, floating point, search, idea. Do not announce a constant before the proof is written in full.
- Assume only published theorems, with a reference.
- Record failures in `04_DEAD_ENDS.md`.
- Do not force-push this branch. No pull request unless the owner asks. No Lean theorem for Len(3_1) (owner's decision).

## Moved away
Removed here on 26 December 2026, unchanged on branch `research/handoff`: the archive of the paper on the knot 5_2 (`data`, `paper`, `cpp`, `scripts`, `lean/len52`, `lean/tophyp`), ropelength (`ropelength`, `handoff`) and `length_volume`. `handoff/experiments/lattice_*` and the two tables are now in `lattice_conjecture/experiments/`.
