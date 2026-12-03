#!/usr/bin/env bash
# Builds Charon and Aeneas from source into $PREFIX (default /opt/aeneas), and the Aeneas Lean library
# against Mathlib. See SETUP.md for what each step does and what it needs from the network.
# Idempotent: a step whose result exists is skipped.
set -euo pipefail

PREFIX=${PREFIX:-/opt/aeneas}
HERE=$(cd "$(dirname "$0")" && pwd)
AENEAS_REV=bdd300bddcc9704c6c46273d38478ed30af1c5f3    # Aeneas main, needs Lean v4.36.0
CHARON_REV=c15e066e00d7e4968a743d5095aa8e14e5a7c530    # the Charon commit that Aeneas pins (flake.lock)
RUST_NIGHTLY=nightly-2026-11-25                       # Charon's rust-toolchain file
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$PATH

mkdir -p "$PREFIX" && cd "$PREFIX"

# 1. sources
if [ ! -d aeneas-src ]; then
  git clone --filter=blob:none https://github.com/AeneasVerif/aeneas.git aeneas-src
  git -C aeneas-src checkout -q $AENEAS_REV
fi
if [ ! -d charon ]; then
  git clone --filter=blob:none https://github.com/AeneasVerif/charon.git charon
  git -C charon checkout -q $CHARON_REV
  git -C charon submodule update --init --depth 50 crates/minirust
  # The test rule of charon-ml reads every UI test of Charon; we build no tests, and dune 3 from
  # nixpkgs rejects the rule, so it is emptied.
  sed -i 's|(glob_files_rec ../../charon/tests/ui/\*)||' charon/charon-ml/tests/dune
fi

# 2. Charon (Rust)
if [ ! -x charon/charon/target/release/charon ]; then
  rustup toolchain install $RUST_NIGHTLY --profile minimal -c rustc-dev,llvm-tools,rust-src,miri
  (cd charon/charon && RUSTUP_TOOLCHAIN=$RUST_NIGHTLY cargo build --release)
fi

# 3. Aeneas (OCaml), in one dune workspace with charon-ml and two libraries nixpkgs lacks
if [ ! -x ws/_build/install/default/bin/aeneas ]; then
  mkdir -p ws && cd ws
  ln -sfn ../charon charon
  ln -sfn ../aeneas-src/src aeneas
  [ -d easy_logging ] || git clone -q --depth 1 -b v0.8.2 https://github.com/sapristi/easy_logging.git
  [ -d ppx_deriving_hash ] || git clone -q --depth 1 -b 0.1.5 https://github.com/sim642/ppx_deriving_hash.git
  echo '(lang dune 3.0)' > dune-workspace
  cd ..
  nix-shell "$HERE/shell.nix" --run "cd ws && AENEAS_VERSION=${AENEAS_REV:0:7} dune build @install --profile release"
fi

# 4. Lean 4.36 and the Aeneas Lean library (Mathlib from its cache)
elan toolchain install leanprover/lean4:v4.36.0
(cd aeneas-src/backends/lean && lake exe cache get && lake build)

# 5. smoke test: a small crate through Charon, Aeneas and Lean
rm -rf smoke && cp -r "$HERE/smoke" smoke && cd smoke
PATH=$PREFIX/charon/charon/target/release:$PATH charon cargo --preset=aeneas
"$PREFIX/ws/_build/install/default/bin/aeneas" -backend lean smoke.llbc -dest out
(cd "$PREFIX/aeneas-src/backends/lean" && lake env lean "$PREFIX/smoke/out/Smoke.lean")
echo "Aeneas toolchain ready in $PREFIX"
