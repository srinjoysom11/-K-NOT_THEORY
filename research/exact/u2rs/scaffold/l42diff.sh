#!/bin/bash
# l42diff.sh: compare the word sets of L42 search42 and the Rust u2rs for the same options.
# Usage:
#   l42diff.sh N split M r lo hi lim plane aotp face
#       r = a part index, or "all" (union over parts 0..M-1 of both programs; see NOTE below)
#   l42diff.sh all
#       loops n = 20,22,24,26,28, M = 2, r = all, plane/aotp/face over the mapped combinations.
# Output: one line per case: SAME | RUST_SUPERSET k | MISSING k (first missing words) | SKIP (reason)
# NOTE: L42 part r is {w : key(w) % M = r} and Rust part r is {prefix t : t % M = r}. These partitions
#       differ, so single-part sets are not comparable. Only the union over all parts is compared
#       (r = all). A numeric r compares a single part and prints PART_ONLY.
# Rust is run with -noreduce (L42 has no leaf reducer) and -threads 1.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
L42BIN=$HERE/../../lean44/ci/.lake/build/bin/search42
RSBIN=${RS_BIN:-$HERE/../target/release/u2rs}   # RS_BIN overrides the Rust binary (see OPTIONS.md, mirror cut)
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

# Rust flags for one case (plane, aotp, face, lo, hi, lim, split); prints "SKIP reason" if unmappable
rust_flags() {
  local plane=$1 aotp=$2 face=$3 lo=$4 hi=$5 lim=$6 split=$7
  if [ "$aotp" = 1 ] && [ "$plane" != 1 ]; then echo "SKIP aotp=1 needs prime (plane=1) in Rust"; return; fi
  local f="-mstonly -noreduce -notour -tau 0 -threads 1 -aot -aotm -alt 4 -adapt 1 -split $split"
  [ "$plane" = 1 ] && f="$f -prime"   # NOT -plane4/-aotc: Rust-only prunes (4 extra words missing at n=26)
  [ "$aotp" = 1 ] && f="$f -aotp"
  [ "$face" = 1 ] && f="$f -face"
  if [ "$lo" -le "$hi" ]; then f="$f -walk $lo $hi -gwv 1 -walkc 2 -w3ent 2 -w3nb 4 -w3inc 2 -gwlim $lim"; fi
  echo "FLAGS $f"
}

# word set of one program over parts; $1 = program (l42|rust), rest = args
words_of() {
  local prog=$1 N=$2 split=$3 M=$4 r=$5 lo=$6 hi=$7 lim=$8 plane=$9 aotp=${10} face=${11} out=${12}
  : > "$out"
  local parts
  if [ "$r" = all ]; then parts=$(seq 0 $((M-1))); else parts=$r; fi
  local p
  for p in $parts; do
    if [ "$prog" = l42 ]; then
      "$L42BIN" "$N" "$split" "$M" "$p" "$lo" "$hi" "$lim" "$plane" "$aotp" "$face" 2>/dev/null >> "$out"
    else
      local fl; fl=$(rust_flags "$plane" "$aotp" "$face" "$lo" "$hi" "$lim" "$split"); fl=${fl#FLAGS }
      "$RSBIN" "$N" $fl -part "$p" "$M" 2>/dev/null >> "$out"
    fi
  done
  sort -u -o "$out" "$out"
}

run_one() { # N split M r lo hi lim plane aotp face
  local N=$1 split=$2 M=$3 r=$4 lo=$5 hi=$6 lim=$7 plane=$8 aotp=$9 face=${10}
  local tag="n=$N split=$split M=$M r=$r walk=$lo-$hi plane=$plane aotp=$aotp face=$face"
  local fl; fl=$(rust_flags "$plane" "$aotp" "$face" "$lo" "$hi" "$lim" "$split")
  case "$fl" in SKIP*) echo "$tag SKIP ${fl#SKIP }"; return;; esac
  local note=""; [ "$r" = all ] || note=" PART_ONLY"
  words_of l42  "$N" "$split" "$M" "$r" "$lo" "$hi" "$lim" "$plane" "$aotp" "$face" "$TMP/l42.txt"
  words_of rust "$N" "$split" "$M" "$r" "$lo" "$hi" "$lim" "$plane" "$aotp" "$face" "$TMP/rs.txt"
  local nl nr miss extra
  # face=1: Rust scans the face through the origin, L42 not, so compare Rust with the L42 words that have no cyclic face
  if [ "$face" = 1 ]; then python3 "$HERE/facefilter.py" < "$TMP/l42.txt" > "$TMP/l42f.txt"; sort -u -o "$TMP/l42f.txt" "$TMP/l42f.txt"; cp "$TMP/l42f.txt" "$TMP/l42.txt"; tag="$tag (L42 words with a cyclic face removed)"; fi
  nl=$(wc -l < "$TMP/l42.txt"); nr=$(wc -l < "$TMP/rs.txt")
  miss=$(comm -23 "$TMP/l42.txt" "$TMP/rs.txt" | wc -l)
  extra=$(comm -13 "$TMP/l42.txt" "$TMP/rs.txt" | wc -l)
  local res
  if [ "$miss" -gt 0 ]; then
    res="MISSING $miss first: $(comm -23 "$TMP/l42.txt" "$TMP/rs.txt" | head -3 | tr '\n' ' ')"
  elif [ "$extra" -gt 0 ]; then
    res="RUST_SUPERSET $extra"
  else
    res="SAME"
  fi
  echo "$tag l42=$nl rust=$nr $res$note"
  if [ "$miss" -gt 0 ]; then echo "  ALERT: L42 words missing from Rust; report to main" >&2; fi
}

if [ "${1:-}" = all ]; then
  for n in 20 22 24 26 28; do
    for combo in "0 0 0" "1 0 0" "0 0 1" "1 0 1" "1 1 0" "1 1 1" "0 1 0"; do
      set -- $combo
      run_one "$n" 8 2 all 1000 0 100000 "$1" "$2" "$3" 2>/dev/null
      run_one "$n" 8 2 all 8 $((n/2+2)) 100000 "$1" "$2" "$3" 2>/dev/null
    done
  done
  exit 0
fi
[ $# -eq 10 ] || { echo "usage: $0 N split M r lo hi lim plane aotp face | $0 all"; exit 2; }
run_one "$@"
