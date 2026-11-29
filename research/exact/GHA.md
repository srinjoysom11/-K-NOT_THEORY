# GitHub Actions in this project: what runs where, and how to start it yourself

Every computation on GitHub Actions is started by **pushing a change to a small JSON request file** on
the right branch. No Claude session is needed: edit the file, commit, push, and the workflow starts.
A last `collect` job of each workflow commits the results back to the same branch.

## 1. Setup (once, on your own computer)

```bash
git clone https://github.com/srinjoysom11/-K-NOT_THEORY.git
```
```bash
cd -K-NOT_THEORY && git checkout claude/great-einstein-snvnnb
```
Install the GitHub CLI (`gh`, https://cli.github.com) and log in once:
```bash
gh auth login
```
Pushing needs write access to the repository. Before every new request, update the branch: the collect
jobs commit results to it.
```bash
git pull --no-edit origin claude/great-einstein-snvnnb
```

## 2. Limits that decide how big a request can be

| limit | value | consequence |
|---|---|---|
| jobs per request | 256 (GitHub's matrix limit; the workflows refuse more) | larger runs are split into waves |
| jobs at once | about 20 per account, shared by **all** workflows and branches | a big request queues behind everything already queued |
| job run time | 350 minutes (`timeout-minutes`), then the job is cancelled | choose parts per job so one job takes well under 5 hours |
| queue wait | a job that waits more than 24 hours is cancelled by GitHub | push a wave only if its last job will start within 24 hours: jobs x minutes per job / 20 < 1440 |
| runner | 4 cores, 16 GB, ubuntu-latest | the Lean and C++ jobs run 4 or more parts at once |

A cancelled or failed job loses only its own parts: re-run it from the Actions page, with
`gh run rerun RUN_ID --failed`, or push a request for the missing parts.

## 3. Watching, cancelling, re-running (any workflow)

```bash
gh run list --workflow lean42-enum.yml --limit 10
```
```bash
gh run view RUN_ID
```
```bash
gh run watch RUN_ID
```
```bash
gh run cancel RUN_ID
```
```bash
gh run rerun RUN_ID --failed
```
Re-run a workflow with the request file as it is on the branch (no new commit needed):
```bash
gh workflow run lean42-enum.yml --ref claude/great-einstein-snvnnb
```
List everything that is queued or running on the account's runners:
```bash
gh run list --status queued --limit 50
```
```bash
gh run list --status in_progress --limit 50
```

## 4. The workflows

Active ones first. "Branch" is where the request file must be pushed (a workflow runs only on its
branch). Results land in the folder named under "output".

### 4.1 `lean42-enum` — the proof runs of paper 2 (Lean, active)

* Branch `claude/great-einstein-snvnnb`, request `research/exact/lean42/ci/request.json`.
* Jobs: `proof` (builds every Lean proof, checks that `shortest_found` and `no_short2` use only
  propext, Classical.choice, Quot.sound), then one `run` job per group of parts, then `collect`.
* `check42 N R` runs part R of the search for length N with the configuration `rcMain`
  (L42/Targets.lean) and prints one `RESULT ... target=K ok=true|false` line per target.
  The lower bound for a target needs every part of every length below its bound with `ok=true`.
* Request format:
  ```json
  {"runs": [{"n": 42, "m": 16384, "per_job": 64, "exe": "check42", "from": 0, "to": 16384}]}
  ```
  `m` must be the number of parts of `rcMain` for that length: 4, 16, 64, 256, 1024, 4096, 16384 for
  n = 30, ..., 42 (1 for n <= 28). `"parts": [..]` instead of `from`/`to` runs exactly those parts.
* Output: `research/exact/out/lean42/parts/cN.partR_M.log` (RESULT lines, node counts, binary hash)
  and the summary `research/exact/out/lean42/cN.mM.summary.txt` (COMPLETE or the missing parts, and the
  number of parts with ok=true / ok=false per target). The word lists are not committed.
* **The helper `research/exact/lean42/tools/gha42.py` writes the request for you** and prints the
  three git commands to push it:
  ```bash
  python3 research/exact/lean42/tools/gha42.py status
  ```
  ```bash
  python3 research/exact/lean42/tools/gha42.py wave 42
  ```
  ```bash
  python3 research/exact/lean42/tools/gha42.py wave 42 --waves 2 --wave 0
  ```
  ```bash
  python3 research/exact/lean42/tools/gha42.py missing 42
  ```
  `status` reads the committed logs (local runs and Actions runs) and shows which lengths are complete;
  `wave N` requests all parts of length N (or one of `--waves` equal slices); `missing N` requests only the
  parts that have no finished log yet. Then:
  ```bash
  git add research/exact/lean42/ci/request.json
  ```
  ```bash
  git commit -m "lean42-enum: n = 42"
  ```
  ```bash
  git push origin claude/great-einstein-snvnnb
  ```
* Sizes (measured on 4-core machines, one core per part): n = 38 about 23 CPU-hours in total, n = 40
  about 100-150, n = 42 about 600-800. So n = 42 as one request of 256 jobs x 64 parts takes about
  45-60 minutes per job and about 10-13 hours in all with 20 jobs at a time: under the 24-hour queue
  limit, but only if nothing big is queued before it. Otherwise use `--waves 2`.
* After the runs: `python3 research/exact/paper2/make_tables.py` rebuilds the tables of the paper from
  the logs, then compile `research/exact/paper2/len44.tex` (pdflatex, bibtex, pdflatex, pdflatex).
* The same runs can be done on any Linux machine with Lean 4.25.2:
  `cd research/exact/lean42 && lake build check42 && tools/run_local42.sh 40` (4 parts at a time,
  restartable: finished parts are skipped; logs go to `research/exact/out/lean42/local/`).

### 4.1a `research/exact/lean44` — the faster search with the plane test (no workflow yet)

* The same search with the DMON9 plane test (Lemma 3 of the paper, kept as the hypothesis `PlaneHyp T`
  in `no_short3`). About 2.2x fewer nodes and about 1.5x less time at n = 28, 30, with the same words.
  See `research/exact/lean44/README.md`.
* Local run: `cd research/exact/lean44 && lake build check42`, then `.lake/build/bin/check42 N R 1`
  for part R of length N with the test (`rcPlane`), or `check42 N R` without it (`rcMain`, same output
  as lean42).
* No workflow watches `lean44/` yet. The lean42 runs do not need Lemma 3, so their bounds stay
  unconditional. Use lean44 for n >= 44.

### 4.2 `dmon2-validate` — C++ prototypes U2 / F on many parts (active, the experiments session)

* Branch `claude/dmon-experiments`, request `research/exact/ci/dmon2_request.json`:
  ```json
  {"label": "U2_n46", "runs": [{"src": "enum_u.cpp", "n": 46, "m": 512, "parts": [0, 1, 2],
    "opts": "<flags>", "tag": "U2"}]}
  ```
  At most 128 jobs per request (one part per job). Options `-alt 4 -stair -tourcap 3 -aotc -aotm
  -threads 4` are always added. The flags of U2 are in `research/exact/RESUME_SONNET.md` on that branch.
* Output: `research/exact/out/dmon2/<label>/` on that branch (sorted words and logs per part, SUMMARY.txt).
* Sizes: U2 at n = 44 was 41.5 runner-hours (256 parts), n = 46 about 280 (512 parts), n = 48 is estimated
  at 2000-2300 runner-hours (4096 parts, 5-6 waves over 4-5 days).

### 4.3 `dmon2-bench` — paired benchmark of C++ prototypes (occasional)

* Branch `claude/great-einstein-snvnnb`, request `research/exact/dmon2/bench_request.json`:
  `{"runs": [{"src": "enum_v.cpp", "n": 36, "m": 8, "opts": "...", "tag": "F"}]}` (one job per part;
  the same common options as 4.2 are added). Output under `research/exact/dmon2/bench/ci/`.

### 4.4 `lean-enum`, `lean-proof`, `lean-collect` — paper 1 (Len(5_2) = 36), finished

* `lean-proof` rebuilds the paper-1 proofs whenever a file under `research/exact/lean/` changes.
* `lean-enum`: request `research/exact/lean/ci/request.json`
  (`{"runs": [{"engine": "lean", "n": 34, "split": 9, "m": 64, "per_job": 4}]}`), output
  `research/exact/out/lean/`. `lean-collect` (request `research/exact/lean/ci/collect.json`,
  `{"run": RUN_ID}`) commits the artifacts of an earlier run. All 1358 parts are done; the sources of
  `research/exact/lean/` are frozen and must not change (the run logs are tied to their hash).

### 4.5 `exact-enum` — the original C++ search `enum.cpp` (finished)

* Branch `claude/great-einstein-snvnnb`, request `research/exact/ci/request.json`:
  `{"runs": [{"n": 36, "m": 250, "opts": "-prime -tourcap 3", "tag": "prime"}]}` (one part per job).
  Output `research/exact/out/ci/`.

### 4.6 `bidir-enum` — two-ended C++ search `enum_bidir.cpp` (finished; produced n = 40, 42)

* Branch `claude/dmon-experiments`, request `research/exact/ci/bidir_request.json`:
  `{"runs": [{"n": 42, "m": 256, "opts": "-stair -tourcap 3 -alt 4 -aotc -aotm", "tag": "stair_bd"}]}`
  (optional `from`/`to`). Output `research/exact/out/bidir/` on that branch.

### 4.7 Arc runs — knotted half-space arcs for the composite knots

* `arc-enum` (branch `claude/great-einstein-snvnnb`, request `research/exact/ci/arc_request.json`,
  `{"runs": [{"W": .., "L": .., "m": 64, "minsum": 24}]}`, `m` a multiple of 4; output
  `research/exact/out/arcslab/ci/`).
* `arc19-enum` (branch `claude/dmon-experiments`, request `research/exact/ci/arc19_request.json`,
  `{"runs": [{"L": 21, "m": 256, "parts": [0, 1, ...]}]}`, 4 parts per job). The 22/23-edge runs needed for
  composites at n = 44/46 have not been submitted.

### 4.8 Others

* `slab-enum` (branch `claude/great-einstein-snvnnb`, request `research/exact/ci/slab_request.json`,
  `{"runs": [{"L": 2, "n": 40, "m": 64, "opts": "-stair -tourcap 3"}]}`): knots confined to a slab;
  output `research/exact/out/slab/ci/`.
* `dmon-bench` (branch `claude/dmon-experiments`, request `research/exact/ci/dmon_request.json`): paired
  benchmark of `enum` against `enum_dmon` with one flag.
* `pages` (branch `main`): publishes the interactive site `research/exact/site/`.

## 5. Recipe: the remaining proof runs of paper 2

1. Check what is done: `python3 research/exact/lean42/tools/gha42.py status`.
2. Look at the queue (`gh run list --status queued`). If it is empty or short:
   `python3 research/exact/lean42/tools/gha42.py wave 42` and push (one request, about 10-13 hours).
   If other runs are queued, push `--waves 2 --wave 0` now and `--wave 1` when the first is running.
3. When the collect job has committed (`git pull`), run `status` again. For any gaps:
   `python3 research/exact/lean42/tools/gha42.py missing 42` and push.
4. `python3 research/exact/paper2/make_tables.py`, recompile the paper, commit.
