Contest between payments and a search (file 16, Section 5). Run in this folder:

    g++ -O3 -march=native -o adversary adversary.cpp; g++ -O3 -march=native -DFEAT -o feat adversary.cpp
    export REPO=<repository> STACK=1 STRICT=1 LAM=1 DEP=4
    python3 payments.py 5 2 1 survivors.txt          # chains up to 5 cells, payment sees 2 edges, 1 = with the two-sides rows
    KK=4 RR=3 python3 contest.py 2700 survivors.txt  # seconds, files

`survivors.txt`: packings without closed loops that no sequence of <= 4 square moves improves. `seeds.txt`: starts for the search.

`used_sides.cpp` (compile with -DFEAT as `sidesu`), `used_sides.py`: used sides of straight joints. `open_pinwheel.cpp` (-DFEAT; input: packings, one per line; env SHOW=1 prints the swaps).

`edges.cpp` (-DFEAT, as `edges`) and `reach.py K r`: how far the excess at pinwheels must be moved (needs `feat` too).

`longer_moves.cpp cap part of` (DEP = moves) and `longer_moves_local.cpp cap part of radius extra` (input: old cell sides, `|`, doubled packing): can a pinwheel be removed by longer sequences? Both need -DFEAT and the environment STACK=1 STRICT=1 LAM=1 DEP=... Data: `with_pinwheels_130.txt`, `stuck_45.txt`.

`random_starts.cpp seed seconds seconds-per-run` (-DFEAT; STACK=1 STRICT=1 LAM=1 DEP=4): pinwheels from random starts. Results: `random_pinwheels_60.txt`, `random_stuck_8.txt`.
