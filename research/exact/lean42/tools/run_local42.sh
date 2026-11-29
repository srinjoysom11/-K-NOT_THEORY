#!/bin/bash
# Runs check42 N R for every part R of rcMain.parts N (L42/Targets.lean) for the lengths given, 4 at a time,
# and writes out/lean42/local/cN.partR_M.{txt,log} with the binary's sha256, the arguments and the time.
# A part is written to .tmp.* first and renamed when it ends; parts whose log has status=0 are skipped.
# usage: tools/run_local42.sh N1 N2 ...   (from research/exact/lean42)
bin=.lake/build/bin/check42
out=../out/lean42/local
parts() { case $1 in 30) echo 4;; 32) echo 16;; 34) echo 64;; 36) echo 256;; 38) echo 1024;; 40) echo 4096;; 42) echo 16384;; *) echo 1;; esac; }
for N in "$@"; do
  M=$(parts $N)
  for ((r=0; r<M; r++)); do
    (
      base=$out/c$N.part${r}_$M
      [ -f $base.log ] && grep -q "status=0" $base.log && exit 0
      tmp=$out/.tmp.c$N.part${r}_$M
      s=$(date +%s)
      $bin $N $r > $tmp.txt 2> $tmp.log
      st=$?
      e=$(date +%s)
      echo "status=$st binsha=$(sha256sum $bin | cut -c1-64) txtsha=$(sha256sum $tmp.txt | cut -c1-64)" >> $tmp.log
      echo "args=$N $r seconds=$((e-s)) host=local commit=$(git rev-parse HEAD)" >> $tmp.log
      mv $tmp.txt $base.txt; mv $tmp.log $base.log
    ) &
    while [ $(jobs -r | wc -l) -ge 4 ]; do sleep 1; done
  done
done
wait
