# Minimal HPC / NSM-CDAC Branch-Cut Specification (`u2rs` + `check42`)

*Author: Neon · Target base: `srinjoysom11/-K-NOT_THEORY@29ee03f7` (`claude/issues`)*

This document specifies everything an implementer needs to cut a **minimal, self-contained, offline-ready HPC branch** (e.g., `hpc/nsm-slurm`) from `srinjoysom11/-K-NOT_THEORY` for running **`N = 54` (`N54-rc2`)** and **`N = 56` (`N56-rc2`)** on **NSM-CDAC** supercomputing clusters (PARAM Kamrupa, PARAM Pravega, PARAM Siddhi-AI, PARAM Ganga, etc.).

Compute nodes on NSM clusters typically have **no outbound internet**, **SLURM** job scheduling, **Lustre/GPFS** shared scratch, and **40–48+ CPU cores/node** (x86-64 Xeon / EPYC). The branch cut must drop all GitHub Actions, Cloudflare Worker, D1, OIDC, and web-UI machinery while preserving **bit-for-bit compatibility** with the formally verified `u2rs` + `check42` contract.

---

## 1. Exact Minimal File Manifest

### Keep (12 existing files, < 500 KB total)
Everything required to build and verify the search kernel offline:

| Path | Role |
| :--- | :--- |
| `research/exact/u2rs/Cargo.toml` | Rust crate manifest (**zero external crate dependencies** — stdlib only, builds 100% offline) |
| `research/exact/u2rs/Cargo.lock` | Lockfile for `--locked` builds |
| `research/exact/u2rs/pgo_build.sh` | Two-stage PGO build script (adapt `-C target-cpu=native` for cluster CPUs) |
| `research/exact/u2rs/src/cfg.rs` | Search configuration & constants |
| `research/exact/u2rs/src/driver.rs` | Multi-threaded `-range` driver (`&tasks` shared across threads, `words_sum256`, `-max-secs`) |
| `research/exact/u2rs/src/gw3.rs` | Walk / gap-walk pruning (`-gwk`, `-gwsel`, `-gwlim`) |
| `research/exact/u2rs/src/lib.rs` | Library root |
| `research/exact/u2rs/src/libtab.rs` | Composed-move library table (`-lib`) |
| `research/exact/u2rs/src/main.rs` | CLI & `--preset rcFast` definitions |
| `research/exact/u2rs/src/reducer.rs` | Local reduction moves |
| `research/exact/u2rs/src/search.rs` | Core DFS kernel |
| `research/exact/volunteer/pins/rcfast.json` | Canonical `N`, `split`, `total_tasks`, `perm`, `preset`, and pinned release URLs/SHA-256s |

### Add in the HPC branch (`research/exact/hpc/`)
1. `research/exact/hpc/build_hpc.sh` — offline `u2rs` build (with optional 2-stage PGO + `target-cpu=native`, falling back to non-PGO if `llvm-profdata` is absent) + binary SHA-256 / `rustc -vV` provenance stamp.
2. `research/exact/hpc/stage_binaries.sh` — login-node (or laptop-side) script to download and SHA-256-verify the pinned `check42` (and optionally prebuilt `u2rs`) from `pins/rcfast.json` so **no Lean 4 toolchain is required on the cluster**.
3. `research/exact/hpc/run_range.sh` — single-chunk wrapper executing `u2rs` + `check42 --sep-range` in `$TMPDIR`, emitting atomic `range-LO-HI.json` records matching `vol-run.yml` schema plus non-empty `words/<words_sha256>.txt`.
4. `research/exact/hpc/slurm_array.sbatch` — SLURM job-array template (with `-max-secs` walltime guard, per-NUMA-socket or per-node `-threads`, and automatic checkpoint/resume of unfinished `[done_hi, hi)` tails).
5. `research/exact/hpc/verify_coverage.py` — offline verifier checking gap-free coverage of `[0, total_tasks)`, `exit == 0`, consistent `total_tasks` / `targets_sha256`, witness extraction, and optional random-slice export for independent spot-check against GitHub Actions (`u2rs-05956741d8dd`).
6. `research/exact/hpc/README.md` — operator runbook (staging, `sbatch`, requeuing stragglers, verifying coverage, archiving provenance).

### Exclude from the minimal branch cut
Drop everything not needed on the cluster to keep the repo tiny and audit-friendly:
- `research/exact/volunteer/controller/` (Cloudflare Worker, D1, Wrangler)
- `research/exact/volunteer/web/` (dashboard UI)
- `research/exact/volunteer/py/` (GitHub Actions ledger collector)
- `.github/workflows/` (Actions runners, OIDC signing)
- `research/exact/lean44/` (not needed on cluster when using pinned `check42-05956741d8dd`; keep only if building `check42` from source on the login node)
- `research/exact/u2rs/{lean,bridge,ref,scaffold,drvcheck,speedup}/` (Aeneas proof files)
- `lattice_conjecture/`, `papers/`

---

## 2. Target Campaigns & Cluster Resource Sizing

Values are pinned in `research/exact/volunteer/pins/rcfast.json` (`05956741d8dd` binaries):

| Campaign | $N$ | `P` | `--preset` | `-split` | `-perm` | `total_tasks` | Est. Core-Hours | Est. Longest Task | RAM per `u2rs` Process |
| :--- | :---: | :---: | :---: | :---: | :---: | ---: | ---: | ---: | ---: |
| `N54-rc2` | `54` | `1` | `rcFast` | `14` | `affine-phi-v1` | `4,963,415` | ~80,000 | ~10,000 s (~2.8 h) | ~0.5 GB |
| `N56-rc2` | `56` | `1` | `rcFast` | `15` | `affine-phi-v1` | `19,084,008` | ~400,000 | ~12,000–16,000 s (~3.5–4.5 h) | ~2.0 GB |

Pinned binaries (verified `sha256` from `pins/rcfast.json`):
- `u2rs-05956741d8dd`: `c9c668e4a5e6717f80212552cf1f5ffba68999a5ed9ad1801b881f0e7974f524`
- `check42-05956741d8dd`: `c2a838b79580ac6821b8c625f1b0f7fab7abd78e966bd789e9b9efccf2142a59`

> **Note on `check42` for `N = 54, 56`:** `check42-05956741d8dd` covers targets up to `L = 58` (all prime knots tested at `N = 54` and `N = 56`). Verify glibc compatibility (`ldd check42`) on the cluster login node during staging; if glibc on the cluster is older than Ubuntu 24.04, either run `check42` offline on a modern machine over the collected `u2rs` word files or build `check42` statically.

---

## 3. Critical HPC Performance & Memory Design Rules

1. **Use `-threads` per node (or per NUMA socket), NOT 1 `u2rs` process per core:**
   - In `src/driver.rs`, `u2rs` generates the prefix table `&tasks` **once** and shares it across all `-threads T` workers via `std::thread::scope`, pulling indices atomically from `[lo, hi)`.
   - At `N = 56, -split 15` (`19,084,008` tasks), the prefix list takes **~17 s and ~2 GB RAM** per process. Running 48 independent 1-thread processes on a 48-core PARAM Kamrupa node would waste **~96 GB RAM** and 48× startup time.
   - **Recommended layout on a 2-socket 40–48 core node:** either 1 process with `-threads $SLURM_CPUS_PER_TASK` or **2 processes × (cores/2) threads** pinned with `numactl --cpunodebind=0/1 --membind=0/1` (only ~4 GB total RAM, zero cross-socket memory traffic).
2. **Dynamic work stealing / chunking inside each SLURM job:**
   - Task durations vary by $10^4\times$ (heavy tail). Even with `-perm affine-phi-v1`, fixed equal slices will have stragglers.
   - Partition `[0, total_tasks)` into medium chunks (e.g., `2,000` tasks for `N = 54`, `5,000` tasks for `N = 56`) stored in a work queue directory (or `flock`-protected cursor file on shared scratch, or a SLURM `--array` with a second-pass requeue script for unfinished tails).
   - **Always pass `-max-secs`** set to `(SLURM_REMAINING_SECS - 1200)` (20-minute safety buffer) or a periodic checkpoint interval (e.g. `3600` s = 1 h per `u2rs` invocation) so every hour's work is flushed to disk and verified by `check42` before walltime expires!
3. **Node-local `$TMPDIR` for scratch, Lustre/GPFS only for final records:**
   - Do **not** write intermediate `u2rs.out` / `u2rs.err` files directly to shared Lustre/GPFS across hundreds of nodes.
   - Run inside `${TMPDIR:-/tmp}/u2rs_${SLURM_JOB_ID}_${SLURM_ARRAY_TASK_ID}`, and atomically `mv` only the final `range-LO-HI.json` (and `words/<words_sha256>.txt` if non-empty) to the shared results directory.
4. **Native PGO build (`-C target-cpu=native`):**
   - `pgo_build.sh` defaults to `-C target-cpu=x86-64-v3`. On NSM Cascade Lake / Ice Lake / EPYC nodes, pass `-C target-cpu=native` (enabling AVX-512 / BMI2 where available) and run the 2-stage PGO training pass on a compute node (via `srun --ntasks=1 ...`) so the profile matches the compute node microarchitecture, not the login node.

---

## 4. Exact Invocation & Output Contract (Matches `vol-run.yml`)

Each completed subrange `[lo, done_hi)` must execute the exact same pipeline as `.github/workflows/vol-run.yml`:

```bash
# 1. Run u2rs (note: -split MUST follow --preset rcFast so it overrides the preset default of 12)
./bin/u2rs "$N" --preset rcFast -split "$SPLIT" -threads "$THREADS" \
  -perm affine-phi-v1 -range "$CUR_LO" "$HI" -max-secs "$CHUNK_LIM" \
  > "$WORK/u2rs.out" 2> "$WORK/u2rs.err"

# 2. Parse RANGE summary from u2rs.err (verify total_tasks matches pins/rcfast.json)
#    RANGE lo=<L> hi=<H> target_hi=<T> total_tasks=<TOT> elapsed_s=<S> nodes=<N>
#    words_sha256=<SHA> perm=affine-phi-v1 perm_a=<A> prefix_nodes=<PN> words_sum256=<SUM>

# 3. Verify emitted words with check42 (if glibc compatible on compute node; else defer to post-pass)
./bin/check42 --sep-range "$N" "$CUR_LO" "$DONE_HI" "$TOTAL_TASKS" 1 \
  "$NODES" "$GW_CALLS" "$GW_DEAD" "$GW_STATES" \
  < "$WORK/u2rs.out" > "$WORK/c42.out" 2> "$WORK/c42.err"
```

### Required fields in `results/range-<lo>-<hi>.json`
Preserve the exact JSON schema from `vol-run.yml` so existing analysis/audit tools work unchanged:
- `N`, `P`, `lo`, `hi`, `exit`, `nodes`, `elapsed_s`, `threads`, `core_s`, `check42_s`
- `gw_calls`, `gw_dead`, `gw_states`, `perm`, `perm_a`, `runner_cpu`
- `targets_count`, `targets_sha256`, `words_count`, `words_sha256`, `words_sum256`, `targets`, `stderr`, `stdout` (if witness found), `words` (if witness found)
- Plus HPC provenance fields (either per-file or in a top-level `manifest.json`): `u2rs_sha256`, `check42_sha256`, `source_commit`, `slurm_job_id`, `cluster_name`.

> **Important determinism detail:** `words_sha256` depends on output order across threads, whereas **`words_sum256` is order-independent** (`src/driver.rs:168`). Cross-architecture / cross-thread-count spot checks MUST compare `words_sum256`, `nodes`, and `targets_sha256`.

---

## 5. Verification & Independent Auditability (No OIDC Required)

Because NSM compute nodes cannot mint GitHub OIDC tokens, provenance for the paper and public ledger is established by:
1. **Gap-free coverage verification (`verify_coverage.py`):**
   - Union of all `[lo, hi)` with `exit == 0` equals `[0, total_tasks)` with zero gaps (overlaps permitted only if `words_sum256` and `nodes` match identically).
   - Every record has identical `total_tasks`, `perm == "affine-phi-v1"`, `perm_a`, and `targets_sha256`.
   - Zero `ok=false` targets (or every `ok=false` witness word is saved and reported).
2. **Cross-platform bit-for-bit spot check:**
   - Randomly sample 0.1%–1% of completed ranges (or ~100–500 ranges) and re-run them on GitHub Actions using the pinned `u2rs-05956741d8dd` + `check42-05956741d8dd`.
   - Assert exact equality of `nodes`, `words_count`, `words_sum256`, and `targets_sha256` between the native NSM PGO binary and the pinned Actions binary.
3. **Archival bundle:**
   - Tarball `manifest.json` + all `range-*.json` + any non-empty `words/*.txt` + `u2rs`/`check42` SHA-256s + NSM acknowledgment metadata for Zenodo / repo release attachment.

---

## 6. Definition of Done (DoD) for the Implementer

- [ ] Minimal branch cut created containing **only** the 12 files in §1 + `research/exact/hpc/*` (no controller/web/Actions/Lean bloat).
- [ ] `build_hpc.sh` builds `u2rs` completely offline (`cargo build --release --locked --offline`) with optional PGO and `target-cpu=native`.
- [ ] `stage_binaries.sh` fetches and SHA-256-verifies `check42-05956741d8dd` (and optional `u2rs-05956741d8dd`) from `pins/rcfast.json` and checks `ldd` compatibility.
- [ ] `run_range.sh` + `slurm_array.sbatch` handle `-max-secs` graceful checkpointing, `$TMPDIR` local scratch, NUMA-aware `-threads`, and automatic resume of unfinished `[done_hi, hi)` ranges.
- [ ] `verify_coverage.py` validates a full end-to-end test run at `N = 36` (all `5,832` tasks) locally (multi-threaded) and asserts exact `words_sum256` + `nodes` agreement with a 1-thread reference run.
- [ ] Operator `README.md` documents exact `sbatch` commands for `N54-rc2` (`split 14`) and `N56-rc2` (`split 15`) on NSM-CDAC SLURM clusters.
