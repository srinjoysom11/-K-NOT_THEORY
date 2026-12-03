#!/bin/bash
# Check that the committed Aeneas output is the one the committed Rust gives (about 3 minutes).
# Regenerates into a scratch directory and compares with lean/U2rs/{Types,Funs}.lean.
cd "$(dirname "$0")" || exit 1
T=$(mktemp -d)
./aeneas.sh crate "$T" >/dev/null 2>&1 || { echo "aeneas.sh failed"; exit 1; }
for f in Types Funs; do cmp "$T/$f.lean" "lean/U2rs/$f.lean" || { echo "DIFFERENT: $f.lean"; exit 1; }; done
echo "generated files reproduce"
