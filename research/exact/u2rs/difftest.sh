#!/bin/bash
# Differential test: C++ enum_u against u2rs, production flags, byte-for-byte on stdout and stderr.
# Usage: ./difftest.sh [rust-binary]   (builds ref/enum_u from ref/enum_u.cpp if missing)
cd "$(dirname "$0")" || exit 1
RS=${1:-./target/release/u2rs}
CPP=./ref/enum_u
[ -x $CPP ] || g++ -O3 -march=native -std=c++17 -pthread -o $CPP ref/enum_u.cpp || exit 1
T=$(mktemp -d)
prod() { # n  -> production flag set (walk window N/2 first, N/2+2 last, as in the n=42 run)
  local n=$1
  echo "-alt 4 -stair -tourcap 3 -aotc -aotm -face -plane4 -aotp -crank -adapt 1 -tourcap 0 -mstonly -ax1d -hk 5 -hkw -cycleaf -tau 1 -tauz 1 -tauax 1 -walk 8 $((n/2)) -gwv 1 -walkc 2 -pre1 -w3ent 2 -w3nb 4 -w3inc 2 -walk 8 $((n/2+2))"
}
fail=0
printf "%-4s %-9s %-7s %-12s %-9s %-9s %s\n" n part threads nodes words stdout stderr
run_case() { # n R M threads
  local n=$1 r=$2 m=$3 th=$4 f; f=$(prod $n)
  $CPP $n $f -threads $th -part $r $m > $T/c.out 2> $T/c.err
  $RS  $n $f -threads $th -part $r $m > $T/r.out 2> $T/r.err
  local so=OK se=OK
  cmp -s $T/c.out $T/r.out || { so=DIFF; fail=1; }
  cmp -s $T/c.err $T/r.err || { se=DIFF; fail=1; }
  local nodes; nodes=$(sed -n 's/.* nodes=\([0-9]*\) .*/\1/p' $T/c.err)
  printf "%-4s %-9s %-7s %-12s %-9s %-9s %s\n" $n "$r/$m" $th "$nodes" "$(wc -l < $T/c.out)" $so $se
}
for n in 24 26 28; do run_case $n 0 1 1; done
for r in 0 1 2 3; do run_case 30 $r 4 1; done
for r in 0 1 2 3 4 5 6 7; do run_case 32 $r 8 1; done
# threads: Rust -threads 4 against C++ -threads 4, and Rust 4 against Rust 1
for n in 28 30; do run_case $n 0 1 4; done
f=$(prod 30)
$RS 30 $f -threads 1 > $T/a.out 2> $T/a.err
$RS 30 $f -threads 4 > $T/b.out 2> $T/b.err
if cmp -s $T/a.out $T/b.out && cmp -s $T/a.err $T/b.err; then echo "rust threads 1 vs 4 (n=30, all parts): OK"; else echo "rust threads 1 vs 4: DIFF"; fail=1; fi
rm -rf $T
[ $fail = 0 ] && echo "ALL IDENTICAL" || echo "DIFFERENCES FOUND"
exit $fail
