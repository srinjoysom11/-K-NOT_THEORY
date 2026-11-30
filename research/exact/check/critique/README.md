# Independent checks of paper/len52 (30 Nov 2026)

Written from the paper's definitions and from `lean/Len52/Diagram.lean`, not from the C++ or Lean search.
Python 3 with `snappy` (pip), g++. Run from this directory.

| file | what it does |
|---|---|
| `latk.py` | port of the paper's diagram model: `diagram`, arcs, Fox rows, colouring count, PD code |
| `run_c.py` | random lattice polygons by BFACF moves from the unknot, the 24-step trefoil and the 36-step 5_2; counts in several directions; comparison with the SnapPy-simplified diagram |
| `brute.cpp` | enumerates every canonical polygon word of length n and counts those passing DMON1-7 (no obligations, no pruning except self-avoidance); `./brute 18`, `./brute2` style: pass a maximum length |
| `allsaw.cpp` | counts all closed self-avoiding walks (independent check of `brute.cpp`: 3, 22, 207, 2412, 31754, 452640 polygons for n = 4..14) |
| `classtest.py` | for the flip class of a minimal 3_1, 4_1, 5_1, 5_2 polygon: all sort-preserving lattice images, minimise (psiZ, psiY), check DMON1-7 on every minimiser |
| `classtest2.py` | the same for classes reached by descending (flips and U-turn removals) from random longer polygons; `python3 classtest2.py SEED`. A reported FAIL with m = 4 is the unit-square class, which the theorem excludes |

Results are in `../../paper/CRITIQUE_len52.md`.
