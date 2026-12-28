#!/bin/bash
# run_sets.sh FIRST LAST SECONDS : knot sets for lines FIRST..LAST of starts_801.txt, 4 processes. Finished knots are skipped, so it can be started again.
cd "$(dirname "$0")" || exit 1; g++ -O3 -march=native -std=c++17 -o knot_sets knot_sets.cpp || exit 1; mkdir -p sets; export T=$3
sed -n "$1,$2p" starts_801.txt | xargs -P 4 -d '\n' -I{} bash -c 'set -- {}; n=$1; L=$2; shift 2; [ -s sets/$n.ks ] || { ./knot_sets $n $L sets/$n.set $T 100000 8 1 "$@" > sets/$n.tmp && mv sets/$n.tmp sets/$n.ks; }'
python3 sets_summary.py sets; echo ALL DONE
