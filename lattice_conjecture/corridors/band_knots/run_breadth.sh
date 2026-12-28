#!/bin/bash
# Breadth run (task 2): every stored polygon of every knot, annealing with square moves,
# lengths up to L0+30, 2 runs x 200000 steps each, T from 24 to 2 (E16 units), seed base 1.
# usage: run_breadth.sh  (writes out/breadth_*.csv; 4 parallel jobs)
cd "$(dirname "$0")"
mkdir -p out
jobs_list() {
  for idx in $(seq 0 248); do echo "polygons $idx"; echo "min $idx"; done
}
run_one() {
  set -- $1
  case $1 in
    polygons) file=../../../arc_index/polygons.txt ;;
    min) file=../../data/min_L_plus_C.txt ;;
  esac
  ./band_search $file $2 2 200000 1 30 4 24 2 out/breadth_$1_$2
}
export -f run_one
jobs_list | xargs -P 4 -I{} bash -c 'run_one "{}"'
echo BREADTH_DONE
