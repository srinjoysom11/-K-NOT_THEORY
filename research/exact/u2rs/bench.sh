#!/bin/bash
# Benchmark: C++ enum_u against u2rs (three builds). Wall time and peak memory, median of REPS runs.
# Builds: bin/u2rs-generic (x86-64), bin/u2rs-v2 (x86-64-v2), bin/u2rs-native (target-cpu=native).
# Usage: ./bench.sh [quick]      (REPS=3 by default)
cd "$(dirname "$0")" || exit 1
export PATH=$PATH:/root/.cargo/bin
[ -x ref/enum_u ] || g++ -O3 -march=native -std=c++17 -pthread -o ref/enum_u ref/enum_u.cpp || exit 1
mkdir -p bin
cargo build --release >/dev/null 2>&1 && cp target/release/u2rs bin/u2rs-generic
RUSTFLAGS="-C target-cpu=x86-64-v2" cargo build --release --target-dir target/v2 >/dev/null 2>&1 && cp target/v2/release/u2rs bin/u2rs-v2
RUSTFLAGS="-C target-cpu=native" cargo build --release --target-dir target/native >/dev/null 2>&1 && cp target/native/release/u2rs bin/u2rs-native
python3 -I bench.py "$@"
