#!/bin/bash
# All batches, 4 processes, one knot per process. Output: out/<batch>/<knot number>.txt. Finished knots are skipped, so it can be started again.
cd "$(dirname "$0")" || exit 1
g++ -O3 -march=native -std=c++17 -o band_search band_search.cpp || exit 1
python3 check_eval.py ./band_search | tee out_check.txt; grep -q 'compared 498 different 0' out_check.txt || { echo "CHECK FAILED"; exit 1; }
P=../../../arc_index/polygons.txt
batch(){ # name EXTRA STEPS T0 T1 SEED MODE
 mkdir -p out/$1; export P D=out/$1 A="$2 $3 $4 $5 $6 $7"
 seq 0 248 | xargs -P 4 -I{} bash -c '[ -s $D/{}.txt ] || { ./band_search run $P {} $(({}+1)) $A > $D/{}.tmp && mv $D/{}.tmp $D/{}.txt; }'
 python3 summary.py out/$1 | tee out/$1.summary.txt; }
batch updown0 0 100000 0.5 0.05 11 updown
batch max30 30 150000 0.6 0.08 12 max
batch max2 2 100000 0.5 0.05 13 max
batch min0 0 100000 0.5 0.03 14 min
echo ALL DONE
