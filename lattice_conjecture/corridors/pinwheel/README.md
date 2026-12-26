Pinwheel hunt (see `../../13_SHARP_OR_CUT.md`, Section 6). Needs `pip install python-sat`. Run here, with `REPO` set to the repository root and `PYTHONPATH=..`.
- `g++ -O3 -o redb redb.cpp` : looks for moves inside a box that shorten a packing, and prints the edges and empty sites they need.
- `g++ -O3 -DONE -o rule1 ../separate_rule.cpp` : cost of one packing under the rule.
- `EMAX=95 python3 run_hunt.py 1000 4,4,8` : packings on a 4x4x8 torus with at most 95 edges in which all pinwheel contacts are used; every one that shortens is forbidden together with all copies of the pattern, until none is left or one does not shorten.
- `pin.py` : pinwheels in a box, first test. `win.py` : payments by 2x2x2 blocks (no gain). `lam.py` : largest factor on the crossing cost that payments between two strands allow.
- `equal_flips.py` : lowest cost reached from the three stored packings by flips that keep the length.
- `nf.cpp`, `desc.cpp` (compile in this folder with -O3, run with STACK=1 STRICT=1): moves to lower cost at equal length, once and repeated. `desc 4 200000 < violators_204.txt`.
- `samp.py` : random pinwheel packings with few edges. `curt.py` : curtains of a packing.
- `tight.cpp seed secs perPack`, `breed.cpp seed secs perRun`, `breed2.cpp` (same, no closed loops, env LO = least cell side): tighten tangles at fixed type, then least X. Results in `bred_tangles.txt`.
- `breed5.cpp seed secs perRun file` (env DEP): like `breed4.cpp`, started from the packings in a file. `sides.py` : jogged sides of straight pieces.
