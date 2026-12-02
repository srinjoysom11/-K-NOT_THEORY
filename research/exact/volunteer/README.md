# Volunteer computing for the lattice knot search

## What the system is

A volunteer forks the repository, enables Actions in the fork, and installs the GitHub App
**PanDMONium** on the fork only. A controller (a Cloudflare Worker with a schedule) gives each fork
a set of work units and starts the fork's copy of `vol-run.yml` with that set as input. The run
builds the native `check42`, computes the parts on GitHub-hosted runners, reports progress to the
controller, and signs its result file with GitHub's artifact attestation. When the run ends, the
controller starts `vol-collect.yml` in this repository. It downloads the result, verifies the
signature, and records the parts in the ledger as trusted, credited to the fork's owner. The page
`/compute/` shows the whole system live. After the install, the volunteer does nothing.

The full specification is `spec/FORKS.md`. The owner's one-time setup is `controller/SETUP.md`.

## Why one result is enough

The attestation says which workflow file, at which commit, ran in which repository, on which kind of
runner. `vol-collect` accepts a run only if all of these hold:

- the workflow is `.github/workflows/vol-run.yml` of the fork, on a GitHub-hosted runner, in the run
  that the controller named;
- its commit is part of our `main` (the compare API says `behind` or `identical`), and not older than
  the campaign's `runner.min_commit`, so an old buggy workflow cannot be pinned;
- the file says the parts were computed by `check42` built from the commit `runner.source_commit`
  of the campaign;
- every part passes the format checks (`checks.check_part`), and lies in the assignment.

A volunteer who changes anything in the fork produces a commit outside `main` and is refused. So a
run is as trustworthy as one of our own Actions runs. No second volunteer and no account age rule is
needed. If a part differs from an already trusted part, nothing is overwritten: the conflict goes to
`conflicts.ndjson` and the work unit is disputed.

Campaigns for prime targets use the plane test (`P = 1`); its Lemma 3 is proved in the paper but not
in Lean. Composite targets (names with `#`) keep `P = 0`, and the campaign loader refuses the mix.

## Files (fork flow)

| path | what it is |
|---|---|
| `spec/FORKS.md` | the specification, with its deviations |
| `.github/workflows/vol-run.yml` | runs in the fork: build, one job per part, result and attestation |
| `.github/workflows/vol-collect.yml` | runs here: verifies one run and writes the ledger |
| `controller/worker.mjs`, `schema.sql`, `wrangler.toml` | the controller, its D1 tables and its config |
| `controller/worker.test.mjs` | its tests (`node --test`, fake GitHub, SQLite as fake D1) |
| `controller/SETUP.md` | the owner's setup: App, Cloudflare, repository settings |
| `py/volunteer/attest.py` | the checks of one fork run (pure) |
| `py/tests/test_attest.py` | their tests |
| `web/` | the live page, published at `/compute/` (`index.html`, `js/board.js`, `js/config.js`) |
| `web/tests/e2e.cjs` | the page test (Chromium, fixture servers, no WebAssembly) |

The ledger lives on the branch `vol/ledger`, under `volunteer/ledger/<campaign>/`. Besides the older
files it now holds `credit.ndjson` (work units delivered by fork runs), `conflicts.ndjson` and
`attestations/<sha256>.json` (the verified attestation of every recorded run). Each line of
`trusted.ndjson` that came from a fork run carries a `provenance` object.

## How to run the tests

```
cd research/exact/volunteer/py && python3 -m pytest -q tests
node --test research/exact/volunteer/controller/worker.test.mjs     # Node 22 or later (uses node:sqlite)
node research/exact/volunteer/web/tests/e2e.cjs                     # needs Playwright and Chromium
node --test research/exact/volunteer/web/tests/                     # tests of the archived browser modules
```

## Archive: the browser (WebAssembly) flow

The browser flow was retired. The page no longer offers it. Its code stays in the repository:
`engine/` (the WebAssembly build), `engine/release/` (the pinned engine), `auth-worker/` (the sign-in
worker), `web/archive/` (the page code, the sign-in module and the engine loader), and in `web/js/`
the modules that the old tests still check (`formats.js`, `seal.js`, `forward.js`, `meter.js`,
`selftest.js`, `chooser.js`, `pool.js`, `mock_engine.js`). The intake and audit workflows still work
on results of this kind. The old description follows.

### What the system is

Volunteers run a search program in their web browser. The program checks lattice walks for one
family of knots and sends back an encrypted result. The maintainers decrypt the results, check
them, and keep the ones that agree. The search has no server of its own. GitHub hosts the
issues, the ledger and the workflows.

The program is `check42`, built from the Lean code in `research/exact/lean44`. The browser build
is WebAssembly. Native and browser output are byte-identical on the reference parts (see
`engine/compare.sh`).

### Trust model

1. **Encrypted submissions.** A result is sealed to the campaign public key. Only the maintainers
   can open it. Attachments on GitHub are public, so the encryption matters.
2. **Quorum of 2.** A work unit counts as done when two different accounts give the same answer.
3. **Hidden ringers.** Some parts have a known answer that is kept secret. A volunteer who
   returns a wrong answer for one of them is caught. The public files do not say which parts are
   ringers.
4. **Secret audits.** A random share of accepted work units is run again on GitHub Actions. The
   choice is made with a secret that volunteers cannot compute.
5. **Strikes.** An account whose answer disagrees with a public answer, or with a ringer, is
   struck. Its results no longer count.
6. **Canonical hashes.** Each part has one hash that covers its words, exit status and
   diagnostic lines. Two answers agree exactly when their hashes agree.

### Files

| path | what it is |
|---|---|
| `engine/` | the build of `check42` to WebAssembly, and the comparison with the native program |
| `spec/vectors/` | the contract test vectors: one part, one sealed submission, a test key |
| `py/volunteer/formats.py`, `crypto.py` | the shared data format and the sealing scheme (the contract) |
| `py/volunteer/campaign.py` | campaign files: load, save, work unit arithmetic, creation |
| `py/volunteer/checks.py` | the rules for words, parts and submissions |
| `py/volunteer/intake.py` | validates one sealed submission and records it |
| `py/volunteer/transition.py` | decides each work unit and writes the public status |
| `py/volunteer/audit.py` | stores a part run on GitHub, as public or as a hidden ringer |
| `py/volunteer/ledger.py` | reads and writes the ledger files of one campaign |
| `py/volunteer/secrets_.py` | the keyed helpers for ringers and audits |
| `py/volunteer/cli.py` | the command line (`python3 -m volunteer ...`) |
| `py/run_intake.py` | the orchestrator that the intake workflow runs |
| `py/tests/` | the unit tests |
| `campaigns/TEST-N24/campaign.json` | the test campaign (N = 24, one part, test key) |
| `campaigns/N36-pilot/campaign.json` | the pilot campaign (N = 36, 16 parts per work unit) |
| `engine/release/` | the pinned engine that the page serves (copied from `engine/dist/`; hashes in `SHA256SUMS`) |
| `.github/workflows/vol-*.yml` | the intake (hourly and manual), audit (daily and manual) and engine workflows |
| `web/` | the browser client; published at `/compute/` by `.github/workflows/pages.yml` |
| `web/auth.json` | the GitHub App client ID and the sign-in worker URL (empty: no sign-in offered) |
| `auth-worker/` | the Cloudflare Worker for sign-in, its tests, and `SETUP.md` |
| `engine/release/selftest.json` | the known part (check42 24 0) and its hash, for the page's device check |

The ledger lives on the branch `vol/ledger`, under `volunteer/ledger/<campaign>/`.

### The page (what a volunteer sees)

1. **Device check** (`web/js/selftest.js`, about 20 s). It checks, in order: the campaign file
   loads; IndexedDB can save a checkpoint; Web Crypto can seal a result; the engine downloads and its
   SHA-256 equals the campaign's; the engine computes check42 24 0 with the reference hash of
   `engine/release/selftest.json`. Then it runs the same part on 1, 2, half, all-but-one and all
   logical cores at once, and recommends the smallest thread count that reaches 90% of the best
   measured throughput (capped by `navigator.deviceMemory` where the browser reports it). The
   result is kept for a week per engine hash; Start runs the check first if there is none.
2. **Settings.** Presets Light (1), Balanced (half the recommendation), Full (the recommendation)
   and Custom (slider), changeable while running. Options: keep the screen awake (Wake Lock), pause
   on battery (Battery API, Chromium only), start the next batch after submitting, graph window.
3. **Live view.** Counters (thread time given, parts, threads busy) update four times a second. The
   graph (`web/js/meter.js`) plots threads busy and "full-speed cores given" = threads busy x speed,
   where speed comes from a tiny probe (`web/js/probe_worker.js`, about 0.3% of a core) timed
   against the first 30 s of the run; a banner appears if speed stays under 70% for 30 s. Each
   thread has a lane with its part and elapsed time; each part of the batch is a square that
   turns green when its checkpoint is saved. A failed part runs again (up to 3 attempts); a crash
   that looks like running out of memory also removes one thread.
4. **All threads on one part.** The threads work on one part together, so parts finish one after
   the other, each about `threads` times sooner than on one thread. One call of the engine
   (`check42 enum N R P D`, see `lean44/L42/Split.lean`) walks the top of the part's search tree
   down to depth D (13 for N = 36, about 1 to 2 percent of the part's work) and lists the subtrees
   there (2,400 to 4,800 per part for N = 36). The subtrees are dealt round-robin into chunks
   (16 per thread), and each chunk is one call `check42 sub N R P D K1 K2 ...` on whichever thread is
   free. A chunk names its subtrees by their keys; the engine rebuilds each subtree's root by
   replaying its letters with the same tests as the search, and refuses a key the part does not
   reach. Round-robin dealing matters: neighbouring subtrees have similar sizes, so consecutive
   pieces would leave one chunk with a run of large subtrees and the part would wait for it.
   While the last chunks of a part run, the next part is already divided, and free threads start
   on it, so no thread waits. `web/js/split.js` joins the outputs into exactly the bytes that
   `check42 N R` prints: the words of the subtrees in search order, the counters summed, each
   RESULT the conjunction over the subtrees. So the result files, the quorum and the audits do not
   change. `engine/split_check.mjs` checks this against native check42 part by part (parts 0 to 7
   of N = 36 are identical so far; the run over all 256 is in progress). Lengths below 20 are not split. When a batch's parts have all started,
   the next batch is opened, so the end of a batch leaves no thread idle; each batch is still
   forwarded or sealed on its own, and the page remembers which batches it has finished (IndexedDB
   `done-wus`). Each thread has a colour, used for its light in the hero knot
   (`web/js/knot_gl.js`, WebGL; `web/js/knot.js` without WebGL) and its lane; a running part's
   square fills as its chunks finish, and the lights of its threads go round the knot together,
   once per part.
5. **Checkpoints.** Every finished chunk is saved in IndexedDB at once (with the part's list of
   subtrees), and every finished part too, so a closed tab, a crash or a sleeping computer loses at
   most the chunks that were running, a few seconds of work per thread. A pilot part (N = 36) takes
   about 2 to 3 thread-minutes in WebAssembly.
6. **Engine updates.** A campaign may list earlier engine builds in `engine.earlier_sha256_wasm`;
   intake accepts their results too, since each build was checked to print the same bytes as
   native check42.

### How results reach GitHub

- **Signed in (the usual way).** The volunteer presses "Sign in with GitHub" once (a GitHub App that
  may only read and write Issues of this repository; setup in `auth-worker/SETUP.md`). At the first
  finished part of a batch the page opens an issue `vol-result <campaign> WU <wu>` in their name, with
  the marker `<!-- vol-forward v1 -->` in its body. Every finished part is sealed on its own and posted
  as a comment holding one envelope in a ```` ```vres ```` block (`web/js/forward.js`). Parts that
  cannot be sent wait in an outbox in IndexedDB and are retried. The intake (`py/run_intake.py`)
  reads only the issue author's comments, merges the parts (`intake.merge_parts`), waits while parts
  are missing, then runs the usual checks on the whole batch (`intake.process_parts`). An issue with no
  new part for 7 days is closed.
- **Not signed in.** The page seals the whole batch into one file; the volunteer attaches it to an
  issue by hand. The intake handles both kinds of issue.
- Issues are found by title as well as by label, because GitHub drops the label of a new-issue link
  or API call when the author cannot triage the repository.

### How to run the tests

Python 3.13 and the `cryptography` package (version 42 or later) are needed.

```
cd research/exact/volunteer/py
python3 -m unittest discover -s tests -t .
python3 -m volunteer verify-vectors
```

The first command runs every unit test. The second checks the contract vectors in `spec/vectors/`.

To check the engine against the native program, run `engine/build.sh` and then `engine/compare.sh`.
Both need Lean 4.25.2 and Emscripten 3.1.74.

To try the browser page, serve the `web/` folder with a static server:

```
cd research/exact/volunteer/web
python3 -m http.server 8000
```

Then open `http://localhost:8000/`. Add `?mock=1` to use the mock engine.

### Command line

Run from `research/exact/volunteer/py`.

| command | what it does |
|---|---|
| `campaign-new --id ID --N N --P P --wu-size K --engine-dist DIR --repo OWNER/REPO --out DIR` | writes `DIR/ID/campaign.json` and prints the private key once |
| `intake --campaign FILE --ledger DIR --envelope FILE --issue N --author A --author-created ISO` | needs `VOL_PRIVATE_KEY`; prints the verdict; exit 0 if accepted, 3 if rejected |
| `transition --campaign FILE --ledger DIR` | writes `state.json` and `status.json`; uses `VOL_SECRET` if set |
| `audit-queue --campaign FILE --ledger DIR` | prints the part numbers to run now; needs `VOL_SECRET`; the output is never saved |
| `audit-record --campaign FILE --ledger DIR --R R --stdout F --stderr F --exit E --run-id ID` | stores a part run on GitHub; needs `VOL_SECRET` |
| `verify-vectors` | checks the contract vectors |

Exit codes: 0 for success, 1 for failure, 2 for a missing secret.

### How a campaign is created and opened

These steps are for the maintainer. Nothing here is done automatically.

1. Build the engine with `engine/build.sh`. It writes `engine/dist/`. Copy the files to
   `engine/release/` and commit them: builds are not byte-reproducible across machines, so the
   campaign pins the committed binary by its hash.
2. Run `campaign-new`. It makes a key pair and writes `campaign.json`. Keep the private key. It
   is printed once.
3. Create the `vol/ledger` branch.
4. Store three Actions secrets: `VOL_PRIVATE_KEY` (the private key, as JSON text), `VOL_SECRET`
   (32 random bytes in hex), and nothing else. `GH_TOKEN` is supplied by GitHub.
5. Create the label `vol-result` (for submissions) and the label `vol-rejected`.
6. In Settings, Actions, General, allow GitHub Actions to create and approve pull requests.
7. Set `"open": true` in `campaign.json` on the ledger branch.

Each submission is one issue with the label `vol-result`. The page prepares the issue text. The
volunteer drags the sealed file into the issue box.
