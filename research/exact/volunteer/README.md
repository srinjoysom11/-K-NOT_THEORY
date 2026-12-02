# Volunteer computing for the lattice knot search

## What the system is

Volunteers run a search program in their web browser. The program checks lattice walks for one
family of knots and sends back an encrypted result. The maintainers decrypt the results, check
them, and keep the ones that agree. The search has no server of its own. GitHub hosts the
issues, the ledger and the workflows.

The program is `check42`, built from the Lean code in `research/exact/lean44`. The browser build
is WebAssembly. Native and browser output are byte-identical on the reference parts (see
`engine/compare.sh`).

## Trust model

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

## Files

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

## The page (what a volunteer sees)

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
4. **No idle threads.** A batch has only 8 parts, so near its end some threads would wait. The page
   therefore opens the next batch as soon as a thread is free and every part of the open batches has
   started (at most ceil(threads / batch size) + 1 batches have parts running at once;
   `App.start` in `web/js/app.js`). A part is never split: it is the unit that the verified engine
   computes and that two volunteers must agree on byte for byte. Each batch is still forwarded or
   sealed on its own. The page remembers which batches it has finished (IndexedDB `done-wus`), so it
   does not pick one again before the intake has recorded it. Each thread has a colour, used for its
   light in the hero knot (`web/js/knot_gl.js`, WebGL; `web/js/knot.js` without WebGL), its lane, and
   the square of the part it runs; the light goes once around the knot per part.
5. **Checkpoints.** Every finished part is saved in IndexedDB at once, so a closed tab, a crash or a
   sleeping computer loses at most the parts that were running. A pilot part (N = 36) takes about
   2 to 3 minutes in WebAssembly, so a batch of 8 parts is about 20 thread-minutes.

## How results reach GitHub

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

## How to run the tests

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

## Command line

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

## How a campaign is created and opened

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
