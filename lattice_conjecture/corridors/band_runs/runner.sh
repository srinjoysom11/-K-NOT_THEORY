#!/bin/bash
# runner.sh FIRST LAST SECONDS BRANCH : whole job without supervision. Runs run_sets.sh and pushes the partial results every 20 minutes to BRANCH only.
cd "$(dirname "$0")" || exit 1
case "$4" in research/knot-sets-*) ;; *) echo "branch must start with research/knot-sets-"; exit 1;; esac
N=sets_$1_$2; git checkout -q -B "$4" || exit 1
save(){ tar cJf $N.tar.xz sets 2>/dev/null; ls sets/*.ks 2>/dev/null | wc -l > $N.progress.txt; git add -f $N.tar.xz $N.progress.txt; [ -s $N.txt ] && git add -f $N.txt
 git commit -qm "Knot sets $1: $(cat $N.progress.txt) knots done"; git push -q -u origin "HEAD:$4" || echo "push failed $(date -u)"; }
./run_sets.sh $1 $2 $3 > $N.txt 2>&1 & J=$!
while kill -0 $J 2>/dev/null; do for i in $(seq 120); do kill -0 $J 2>/dev/null || break; sleep 10; done; save partial; done
save final; echo RUNNER DONE
