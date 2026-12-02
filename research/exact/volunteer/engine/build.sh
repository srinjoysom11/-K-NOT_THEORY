#!/bin/bash
# Build check42 (research/exact/lean44, configuration of ci/lakefile.toml) as a WebAssembly ES module.
#
#   engine/build.sh [WORKDIR]        default WORKDIR: $HOME/.cache/knot-volunteer-engine
#
# Output: engine/dist/check42.mjs, engine/dist/check42.wasm, engine/dist/SHA256SUMS,
#         engine/dist/targets.json, engine/dist/BUILDINFO.
# Every step skips work already done, so the script can be re-run after an interruption.
# Pinned versions (change only together, and re-run engine/compare.sh afterwards):
set -euo pipefail
LEAN_VERSION=v4.25.2          # must equal research/exact/lean44/lean-toolchain
EMSDK_VERSION=3.1.74
LIBUV_TAG=v1.48.0             # headers only (the version Lean v4.25.2 pins)

HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$HERE/../../../.." && pwd)"
L44="$REPO/research/exact/lean44"
WORK="${1:-$HOME/.cache/knot-volunteer-engine}"
TC="$HOME/.elan/toolchains/leanprover--lean4---$LEAN_VERSION"
DIST="$HERE/dist"
JOBS="${JOBS:-4}"
mkdir -p "$WORK" "$DIST"
log() { echo "[build] $*"; }

# 1. toolchains -----------------------------------------------------------------------------------
[ -x "$TC/bin/lean" ] || { echo "Lean $LEAN_VERSION not found at $TC (install with elan)"; exit 1; }
grep -q "$LEAN_VERSION" "$L44/lean-toolchain" || { echo "lean-toolchain is not $LEAN_VERSION"; exit 1; }
if [ ! -x "$WORK/emsdk/upstream/emscripten/emcc" ]; then
  log "installing emsdk $EMSDK_VERSION"
  [ -d "$WORK/emsdk" ] || git clone -q https://github.com/emscripten-core/emsdk "$WORK/emsdk"
  (cd "$WORK/emsdk" && ./emsdk install "$EMSDK_VERSION" && ./emsdk activate "$EMSDK_VERSION") >/dev/null
fi
# shellcheck disable=SC1091
source "$WORK/emsdk/emsdk_env.sh" >/dev/null 2>&1
emcc --version | head -1 | grep -q "$EMSDK_VERSION" || { echo "emcc is not $EMSDK_VERSION"; exit 1; }
if [ ! -d "$WORK/lean4src/src/util" ]; then
  log "fetching Lean runtime sources $LEAN_VERSION"
  rm -rf "$WORK/lean4src"
  git clone -q --depth 1 --branch "$LEAN_VERSION" --filter=blob:none --sparse https://github.com/leanprover/lean4 "$WORK/lean4src"
  (cd "$WORK/lean4src" && git sparse-checkout set --no-cone /src/runtime/ /src/include/ /src/util/)
fi
if [ ! -f "$WORK/libuv/include/uv.h" ]; then
  log "fetching libuv headers $LIBUV_TAG"
  rm -rf "$WORK/libuv"; git clone -q --depth 1 --branch "$LIBUV_TAG" https://github.com/libuv/libuv "$WORK/libuv"
fi

# 2. native build (gives the C of our modules, and the reference binary) ---------------------------
export PATH="$TC/bin:$PATH" LEAN_PATH="$TC/lib/lean"
log "lake build check42 (native)"
(cd "$L44/ci" && lake build check42 >/dev/null)
IR="$L44/ci/.lake/build/ir"

# 3. headers: lean.h from the toolchain, our config.h (small allocator, no mimalloc), githash.h ------
INC="$WORK/inc"; mkdir -p "$INC/lean"
cp "$TC/include/lean/lean.h" "$TC/include/lean/version.h" "$INC/lean/"
cp "$HERE/config.h" "$INC/lean/config.h"
printf '#pragma once\n#define LEAN_GITHASH ""\n' > "$INC/githash.h"

# 4. C for the import closure (Init, Std from the toolchain sources; ours from lake) -----------------
C="$WORK/c"; mkdir -p "$C"
python3 "$HERE/closure.py" "$L44/L42Check.lean" "$TC/src/lean" "$L44" > "$WORK/closure.txt"
log "closure: $(wc -l < "$WORK/closure.txt") modules"
grep -E '^(Init|Std)[. ]' "$WORK/closure.txt" | while read -r mod path; do
  [ -s "$C/$mod.c" ] || echo "$mod $path"
done | xargs -r -P "$JOBS" -n 2 sh -c 'cd "$0" && lean -c "$1/$2.c.tmp" "$3" && mv "$1/$2.c.tmp" "$1/$2.c"' "$TC/src/lean" "$C"
# only the modules of the closure (lake may hold the C of other programs, e.g. search42's L42Main)
for f in $(cd "$IR" && find . -name '*.c' | sed 's#^\./##'); do
  mod="$(echo "${f%.c}" | tr / .)"
  if [ "$mod" = L42Check ] || grep -q "^$mod " "$WORK/closure.txt"; then cp "$IR/$f" "$C/$mod.c"; fi
done
log "C files: $(ls "$C"/*.c | wc -l)"

# 5. compile the C files and the runtime -----------------------------------------------------------
O="$WORK/o"; RT="$WORK/rt"; mkdir -p "$O" "$RT"
CFLAGS="-O3 -DNDEBUG -fwrapv -I$INC"
ls "$C"/*.c | while read -r f; do b=$(basename "$f" .c); [ "$O/$b.o" -nt "$f" ] || echo "$f"; done |
  xargs -r -P "$JOBS" -I{} sh -c 'emcc '"$CFLAGS"' -c "{}" -o "'"$O"'/$(basename "{}" .c).o"'
# Runtime: all of src/runtime except mutex.cpp (needs threads; stubbed) and uv/dns.cpp, uv/system.cpp
# (their Emscripten branches do not compile in v4.25.2; check42 never calls them).
CXXFLAGS="-O3 -DNDEBUG -DLEAN_EMSCRIPTEN -DLEAN_EXPORTING -fwrapv -fwasm-exceptions -std=c++20 -I$INC -I$WORK/lean4src/src -I$WORK/lean4src/src/include -I$WORK/libuv/include"
for f in "$WORK"/lean4src/src/runtime/*.cpp "$WORK"/lean4src/src/runtime/uv/*.cpp; do
  case "$f" in */mutex.cpp|*/uv/dns.cpp|*/uv/system.cpp) continue;; esac
  o="$RT/$(basename "$(dirname "$f")")_$(basename "$f" .cpp).o"
  [ -f "$o" ] || echo "$f $o"
done | xargs -r -P "$JOBS" -n 2 sh -c 'em++ '"$CXXFLAGS"' -c "$0" -o "$1"'
em++ -O3 -fwasm-exceptions -c "$HERE/stubs.cpp" -o "$WORK/stubs.o"

# 6. link (undefined symbols are an error) ---------------------------------------------------------
log "linking"
em++ -O3 -fwasm-exceptions "$O"/*.o "$RT"/*.o "$WORK/stubs.o" -o "$DIST/check42.mjs" \
  -sMODULARIZE=1 -sEXPORT_ES6=1 -sEXPORT_NAME=createCheck42 -sENVIRONMENT=web,worker,node \
  -sINVOKE_RUN=0 -sEXIT_RUNTIME=0 -sALLOW_MEMORY_GROWTH=1 -sMAXIMUM_MEMORY=4GB -sSTACK_SIZE=8MB \
  -sEXPORTED_RUNTIME_METHODS=callMain

# 7. metadata ----------------------------------------------------------------------------------------
python3 "$HERE/targets.py" "$L44/L42/Targets.lean" > "$DIST/targets.json"
# The page's device check runs check42 24 0 and compares with this hash (= spec/vectors/part_n24.json).
cp "$HERE/release/selftest.json" "$DIST/selftest.json"
(cd "$DIST" && sha256sum check42.mjs check42.wasm targets.json > SHA256SUMS)
{
  echo "source_commit $(git -C "$REPO" rev-parse HEAD)"
  echo "lean $LEAN_VERSION"; echo "emsdk $EMSDK_VERSION"; echo "libuv_headers $LIBUV_TAG"
  echo "native_check42_sha256 $(sha256sum "$L44/ci/.lake/build/bin/check42" | cut -d' ' -f1)"
} > "$DIST/BUILDINFO"
log "done: $(cat "$DIST/SHA256SUMS" | tr '\n' ' ')"
