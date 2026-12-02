#!/bin/bash
# Compare the WebAssembly engine with native check42, byte for byte, on engine/ref_parts.txt
# (or on the file given as $1).  Prints one line per part and finally "IDENTICAL k/k".
# Exit status 0 only if every part is identical.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
NATIVE="$HERE/../../lean44/ci/.lake/build/bin/check42"
LIST="${1:-$HERE/ref_parts.txt}"
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
ok=0; tot=0
while read -r n r; do
  case "$n" in ''|\#*) continue;; esac
  t0=$(date +%s.%N); "$NATIVE" "$n" "$r" > "$TMP/n.out" 2> "$TMP/n.err"; t1=$(date +%s.%N)
  node "$HERE/run_node.mjs" "$n" "$r" > "$TMP/w.out" 2> "$TMP/w.err"; t2=$(date +%s.%N)
  tot=$((tot+1))
  if cmp -s "$TMP/n.out" "$TMP/w.out" && cmp -s "$TMP/n.err" "$TMP/w.err"; then ok=$((ok+1)); st=same; else st=DIFF; fi
  printf 'N=%s R=%s %s native=%.1fs wasm=%.1fs\n' "$n" "$r" "$st" "$(echo "$t1-$t0" | bc)" "$(echo "$t2-$t1" | bc)"
done < "$LIST"
echo "IDENTICAL $ok/$tot"
[ "$ok" = "$tot" ]
