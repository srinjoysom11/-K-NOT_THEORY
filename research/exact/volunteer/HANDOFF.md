# Hand-off: PanDMONium (volunteer compute on GitHub Actions) and the paused side work

Written 2026-12-02, updated 2026-12-03 after the audit fixes and the speed changes were merged, so that the work can be resumed in a new session. Read this file first, then
`spec/FORKS.md` (the design, with its deviations in section 12) and `controller/SETUP.md` (the owner's
setup steps).

## 0. Direction as of 2026-12-03 evening (read this section first)

The main line of work is now a **verified fast search**. The volunteer runs use `check42`, the
Lean search L42 compiled to C. A Rust port of the C++ search U2 (`research/exact/u2rs`) is about
10 times faster. The owner decided: **the Rust binary replaces `check42` in the pinned runner block
only after a Lean proof, through Aeneas, that it outputs every word L42 outputs.** Until then
`check42` stays pinned. The owner wants the code itself proved sound. Evidence checking is only a
fallback for the walk search (see "Open choice" below).

**Done (all on branch `ccr-753264fb-ah5g5m`; the Lean 4.36 part is also on `main`):**
- **Lean 4.36.** `lean44/ci` (the no-Mathlib build of L42, `check42`, `search42`) is on Lean v4.36.0.
  The L42 sources build on both 4.25.2 (the parent `lean44`, with Mathlib) and 4.36.
  `check42` gives the same output on both for n = 24..32. The vol workflows read
  `lean44/ci/lean-toolchain` (commit d0d7d9a5).
- **Aeneas toolchain.** `research/exact/aeneas/` holds `build_toolchain.sh` and `SETUP.md`. It
  installs into `/opt/aeneas`. **A new cloud container does not have it**, so run the script first.
  It takes hours: Charon's Rust build, the OCaml build, and Mathlib from its cache. It needs the hosts
  listed in SETUP.md; `cache.mathlib.org` and `releases.lean-lang.org` are on the allowlist.
- **The Rust port** `research/exact/u2rs`: safe Rust (`forbid(unsafe_code)`), a kernel library plus a
  binary. `./difftest.sh` must print ALL IDENTICAL (output byte-identical to the C++ `ref/enum_u.cpp`).
  Check this after every Rust change.
- **Translation.** `./aeneas.sh` (5 min, 10 GB peak; run nothing beside it) turns the whole kernel
  into Lean. The generated files are committed. No axioms remain beyond propext,
  Classical.choice and Quot.sound.
- **Empirical gate (M2).** With the in-scope options, the Rust output contains every L42 word for
  n = 20..30 (n = 30: 1715 L42 words, all among Rust's 2782). n = 30 on one thread takes 18 s for Rust
  and 181 s for `search42`.
- **M3 started:** geometry, vertex push/pop with undo, and the relation `Rel` / invariant `Inv`
  between the Rust state and the L42 state.

**Where to resume:** `research/exact/u2rs/PROOF_PLAN.md` is the authority. Read it fully, especially
"Findings that change the plan" and "Resume at". The map from L42 functions to Rust functions
is `u2rs/scaffold/FUNCMAP.md`. Some of its details are stale; trust the code.

**Decisions taken (do not reopen without the owner):**
1. **Target theorem.** For the in-scope Rust options: if w is in the output of L42's `searchPart` for
   some part, then w is in the Rust output, taken as the union over parts. It is stated for Rust runs
   that return `ok`. Every step lemma goes one way: if L42 accepts, then Rust accepts. With
   `shortest_found`, a corollary like `no_short2` follows for the Rust output.
2. **In-scope options** (exact list in PROOF_PLAN.md): every prune that L42 lacks is switched off.
   That covers the mirror cut (`-tau 0`), `-notour`, `-noreduce`, and no `-plane4`, `-aotc`, `-face`
   or `-crank`. The side rule is `-alt 4 -adapt 1` (the production rule, so the proof can follow
   L42's `chooseSide` step by step). The walk search stays on: without it Rust is 2.2 times slower
   than `search42`.
3. **Extensions, later, each with its own proof:**
   - E1, Rust's stronger face test (cyclic F1);
   - E2, the mirror cut;
   - E3, `-plane4`, `-aotc` and the tour bound.
   The production C++ runs used `-plane4`, which drops some L42 words (PROOF_PLAN.md lists them), so
   those old C++ counts rest on an unproved lemma. No verified result depends on them.
4. **Open choice for the owner, the walk search (`gw3.rs` against L42's `gwDfs`).** It is about half
   the proof, and it has caches, a state budget, and the `-w3inc` witnesses that L42 lacks.
   - A: prove it (the default, matching the owner's aim).
   - B: have `check42` recheck the subtrees that the walk search cut.
   Until the owner decides, the proof keeps it as a hypothesis `WalkRel`.

**How the work is organised.** A coordinating session hands the proof work to Sonnet agents and
mechanical tasks (doc sync, comparison runs) to Haiku agents. An agent reports back when stuck for
more than 45 minutes on one lemma. Agents hit the 5-hour usage limit. Each stops at a clean commit and
updates "Resume at" in PROOF_PLAN.md, so a new agent can start from that file alone. Estimated
remaining effort: several weeks of agent work, with the walk search about half of it.

**Other threads, paused:** the volunteer controller (sections 1 to 6 below; it waits for the owner's
setup), campaigns for n = 44/46/48, the TopHypQ proof (`lean44/TOPHYP_PLAN.md`), the lean44 Mathlib
build on 4.36 (blocked by the frozen `research/exact/lean` dependency; ask the owner first).

## 1. Where things stand

Everything below is on `main` and on the working branch `ccr-753264fb-ah5g5m` (the audit fixes are merged; see section 2),
unless it is marked otherwise.

**The design in one paragraph.** A volunteer forks the repository, enables Actions in the fork, and
installs the GitHub App **PanDMONium** on it. A Cloudflare Worker, `pandmonium-controller` (D1
database `pandmonium`), splits the campaign into work units. It gives each fork a disjoint set of
work units and starts `.github/workflows/vol-run.yml` in that fork. The fork builds `check42`, runs
the parts, and signs `result.json` with a GitHub artifact attestation. Then `vol-collect.yml` in our
repository verifies the signature and the source commit (between `runner.min_commit` and `main`) and
records the parts in the ledger on the `vol/ledger` branch. `/compute/` is a live board of all this.
The browser (WebAssembly) compute is retired, and its code is kept in `web/archive`.

**Built and tested** (77 controller tests, run both on the source and on the one-file bundle; 161
Python tests; the page test in Chromium):

- **The controller** (`controller/worker.mjs`):
  - webhook handling;
  - disjoint assignment, enforced by the database with the `live_wus` table and a unique index;
  - progress calls signed by GitHub (OIDC);
  - `/collected`, `/status`, and the cron.
- **The control panel** at `/admin` (`controller/admin.mjs`, `admin_page.mjs`):
  - locked by Cloudflare Access; the Worker also verifies the Access token itself;
  - a setup self-check, one line per step of SETUP.md;
  - scheduler settings: paused, interval, campaign (which also sets N), assignment size, deadline;
  - manual commands: dispatch work to a fork; pause, resume, suspend a fork; set its budget; check
    it; cancel an assignment; collect it again;
  - campaign pace and estimated finish;
  - each fork's record over 7 days;
  - alerts to Discord or Slack (`ALERT_WEBHOOK`) and a test-alert button;
  - the list of webhook deliveries, and redelivery of a failed one.
- **For volunteers:**
  - **Out-of-date forks.** A fork older than `min_commit` gets the state `needs_sync` and no work.
    The scheduler checks it again at every pass.
  - **Actions off.** A fork whose Actions are off is shown to its owner, with a link to the Actions
    page.
  - **"Your fork"** on `/compute/`: the state of the fork of the username typed in step 02. The page
    remembers the name.
  - **Thanks after installing**, via `?installed=1`, which is the App's Setup URL.
  - **The pace and estimated finish** next to the campaign progress.
- **One-file Worker** for the Cloudflare dashboard: `controller/dist/pandmonium-worker.mjs`.
  Regenerate it with `node controller/bundle.mjs` after any change to the three source files.

**Nothing has run on GitHub or Cloudflare yet.** The owner's setup (section 4) comes first.

## 2. Work in flight when this was written

**The audit fixes are done and merged** (2026-12-03, merge e41058a6). The fixing agent fixed every
finding in section 3 and O1–O4, in four commits:
- b8dc204b, workflows and Python;
- 879c0bf9, the controller;
- d7779685, the page;
- 7539cde1, the docs.

All four test commands pass. The agent's own deviations and open points are listed in `spec/FORKS.md`
section 12. The ones that matter for whoever resumes:

- **Database migration.** A database created before this merge must run `schema.sql` again. It adds
  the tables `accepted` and `collecting`. Nothing is deployed yet, so this matters only later.
- **`vol-audit` race: fixed** (2026-12-03). It pushes with `py/push_ledger.sh`.
- **A fork with its own commits: fixed** (2026-12-03). The scheduler also compares `main` with the
  fork's branch, and holds a fork that is ahead as `needs_sync` (`need = own`).
- **Untested here.** The artifact name filter (item 7) and the sparse checkouts and curl retry (O4)
  need a real GitHub run.
- **The 30-minute `dispatched` limit.** It goes by age only, so a run that has queued for longer
  than 30 minutes is cancelled too.
- **New entry point.** The workflows call `py/vol_cli.py`. The new workflow tests need PyYAML, and
  are skipped without it.

**Paused agents.** They were paused on purpose, until the controller works:

- **Lean, face rule F1.** Merged: `faceHyp_of` and `shortest_found_face` are proved, and the
  `insertUturn` field is proved for `KnotType`. The face test is off by default, and the output is
  byte-identical to the current build for n = 24, 26, 28 and 30.
  Next:
  1. Add `rcFace` and `rcPlaneFace` to `Targets.lean`.
  2. Measure at n = 28 and 30.
  3. Fill the table in U2PORT.md.
  4. Check the other KnotClass constructions.
  5. Then plane4, then the crank.
- **Speed of the Lean search.** `lean44/SPEED.md` has the baseline, the profile, and the first sweep
  point: at n = 30, `gwHi` 13 is 7 times slower than 17, with the same words. The rest of the sweep is
  listed there: `gwHi` 15, 19, 21; then `gwLo`; then `lim`; then n = 32, 34, 36.
- **Stretch goal.** A Lean proof of PlaneHyp (Lemma 3). It is proved in the text only, which is
  accepted for now.

## 3. The audit (2026-12-02): findings, all fixed

Every item below is fixed (section 2). The list is kept as the record of what was wrong and why.

An independent read-only audit, with throwaway scripts. Line numbers are approximate.

**Sound, no change needed:**
- the webhook signature check and size cap;
- the checks on the GitHub OIDC token for progress calls;
- the secret compare on `/collected`;
- the Access token check on `/admin` and the `X-Admin` header rule;
- both pages, which set text only, so script cannot be injected;
- comparing ISO times as strings;
- the disjointness of assignments;
- the core chain that verifies the attestation.

**Bugs, most severe first.** Each entry gives the problem, then the fix.

1. **Critical. `status.json` is never rewritten after a collect.**
   - **Problem.** `vol-collect.yml` skips the transition step of FORKS.md section 5, step 5. So the
     scheduler hands accepted work units out again once its 10-minute hold (`DONE_GRACE`) has
     passed. A script showed it.
   - **Fix.** Run the transition, with credit and conflicts, in `vol-collect.yml`, and commit
     `status.json` with the ledger rows. Add a D1 table `accepted(campaign, wu)`, filled by
     `/collected` from `outcome.wus_accepted`. The scheduler leaves those out, and `DONE_GRACE` is
     removed. Today the hold also covers work units that were not accepted.
2. **Collect runs can be cancelled.**
   - **Problem.** The concurrency group `vol-ledger` is shared by collect, audit (up to 350 minutes),
     engine and intake. With `cancel-in-progress: false`, GitHub keeps only one pending run and
     cancels the earlier pending ones. A cancelled collect leaves its assignment in `collecting`
     until the deadline.
   - **Fix.**
     - Give each assignment its own group.
     - Push the ledger with a fetch, rebase and retry loop. Use `merge=union` for the ndjson files.
     - Make the job fail if the push never succeeded; today it exits 0 after 3 failed pushes, and
       the controller is told "accepted".
     - The controller dispatches collect again for an assignment that has been `collecting` for more
       than 20 minutes, at most twice, and then fails it.
3. **`run_intake.py` calls `transition.decide` without credit or conflicts.**
   - **Problem.** `cli.py` passes both. So intake rewrites `status.json` without credit, and work
     units that are disputed because of a conflict show as accepted.
   - **Fix.** Share one helper between the two callers.
4. **A fork can attest work units it was not given.**
   - **Problem.** The fork chooses its own `workflow_dispatch` inputs.
   - **Fix.** The controller passes the assigned work units to `vol-collect` as an input. The collect
     refuses a result whose work units are not a subset of that input. Later, weigh credit by
     compute time, not by the number of work units.
5. **The JWKS can be refetched on every request.**
   - **Problem.** An unknown `kid` forces a refetch of the signing keys before any authentication
     (`worker.mjs` `jwks`, `admin.mjs` `teamKeys`).
   - **Fix.** Force a refetch at most once a minute.
6. **Webhooks cause too many database writes.**
   - **Problem.** `last_webhook` is written on every event. `onWorkflowJob` stores jobs of unrelated
     runs, because it falls back to "the latest live assignment of this repository". A hostile fork
     could use up the free D1 write quota.
   - **Fix.** Throttle the `last_webhook` write. Store a job only when its run id matches the
     assignment's.
7. **`vol-collect.yml` can miss the result.**
   - **Problem.** It lists run artifacts with the default page size of 30. A run of 64 parts has
     66 artifacts.
   - **Fix.** Ask for the artifact by name, with `?name=result&per_page=100`.
8. **The panel allows sizes the workflow cannot run.**
   - **Problem.** The panel allows 1 to 64 work units per assignment, but `vol-run` refuses more than
     256 parts, which is 32 work units of 8 parts. It also allows a deadline of up to 72 hours,
     where the campaign's cap is 24.
   - **Fix.** Clamp the work units to `min(floor(256 / wu_size), 64)` and the deadline to 24 hours.
9. **Out-of-date or diverged forks are suspended for good.**
   - **Problem.** A fork whose commit is not between `min_commit` and `main` is refused, and then
     suspended with no way back. This conflicts with the `needs_sync` handling.
   - **Fix.** Treat it as an error of kind "stale": put the fork in `needs_sync` and ask the owner to
     sync. Suspend only for a bad attestation or bad content.
10. **Assignments can get stuck.**
    - **Problem.**
      - A dispatched run that never starts locks its work units until the deadline (6 hours).
      - So does a missed `completed` webhook: GitHub does not resend after a Worker 5xx.
      - A single 5xx on dispatch pauses the fork for 6 hours.
    - **Fix.**
      - Expire a `dispatched` assignment after 30 minutes and pause its fork.
      - Poll the run of a `running` assignment older than 30 minutes, once per pass.
      - Retry a 5xx dispatch once before pausing.
11. **Input checks pass multi-line values.**
    - **Problem.** `grep -Eq '^...$'` passes if any one line matches (`vol-run.yml` about lines
      52–55, `vol-collect.yml` about lines 34–36). This hurts only the volunteer's own run.
    - **Fix.** Use bash `[[ $x =~ ^...$ ]]`, or reject newlines first.
12. **A failed checksum does not stop the run.**
    - **Problem.** The result of `sha256sum -c` in `vol-run.yml` is ignored.
    - **Fix.** Make a failed check fail the step.
13. **`/status` can hide live assignments.**
    - **Problem.** `status()` returns at most 40 assignments, so further live ones disappear.
      `progress` and `jobs` rows are never deleted.
    - **Fix.** Always include every live assignment, plus the 20 most recent finished ones. Once a
      day, delete the rows of assignments finished more than 7 days ago.

**Cheap optimizations.** These were also given to the fixing agent.

- **O1. `/status`.**
  - **Problem.** It makes 85 D1 queries with 40 assignments, because it queries once per assignment
    (N+1). The free plan allows 50 queries per request, so it would fail. The `Cache-Control` header
    does nothing on a Worker response.
  - **Fix.** Use two `IN (...)` queries, and cache the answer in `caches.default` for 15 seconds. The
    page polls only while its tab is visible.
- **O2.** In `schedule()`, read the taken and accepted work units once, outside the per-fork loop.
- **O3. Faster hand-out.** Make the default interval 5 minutes, not 30, and run the scheduler when a
  fork joins. This removes about 15 minutes of average wait.
- **O4. Leaner workflows.** Sparse checkouts in `vol-collect.yml`, which take about 60–90 seconds
  now. Add `--retry 3` to the download of `campaign.json` in `vol-run.yml`.

## 4. The owner's setup (not done yet)

Follow `controller/SETUP.md`. The panel's setup check then shows what is still missing.

1. Create the GitHub App, named PanDMONium (or PanDMONium Runner if the name is taken).
   - Permissions: Actions read and write; Metadata read-only.
   - Events: Workflow run, Workflow job.
   - Webhook URL: `<Worker URL>/webhook`.
   - Setup URL: `/compute/?installed=1`, with "Redirect on update" ticked.
   - Install it on our repository only.
2. In Cloudflare:
   - create the D1 database `pandmonium` and run `schema.sql` in it;
   - create the Worker `pandmonium-controller` and paste `dist/pandmonium-worker.mjs`;
   - bind the database as `DB`;
   - set its variables, its secrets, and the cron `*/5 * * * *`.
3. In the repository settings:
   - variables `VOL_APP_ID` and `VOL_CONTROLLER_URL`;
   - secrets `VOL_APP_KEY` and `VOL_CONTROLLER_TOKEN`.
4. Run the `vol-build` workflow with the chosen `source_commit`. Then add the `runner` block to the
   campaign on `vol/ledger`: `source_commit`, `min_commit`, `"assignment_wus": 8`, and the `check42`
   block that vol-build prints. Until then the scheduler only logs "no runner block".
5. Set up Cloudflare Access for the path `/admin` only, then set `ACCESS_TEAM`, `ACCESS_AUD` and
   `ADMIN_EMAILS`. This step has not been tried: it is not yet known whether Access accepts a path
   rule on a `workers.dev` host. Check it: `/admin` must ask for a login, and `/status` must not.
6. Optional: the `ALERT_WEBHOOK` secret.
7. In `web/js/config.js`:
   - check that `CONTROLLER_URL` is the real Worker URL (the current value is a guess);
   - set `APP_SLUG` to `pandmonium-runner` if the App had to take the fallback name.
8. Test with a second account's fork (SETUP step 7).

9. Because `vol-run.yml` changed on 2026-12-03 (input `order`), set `min_commit` to that commit or
   later (panel: **Move min_commit to main**).
10. Make the dry-run campaign from the panel, pin its check42, and press **Dry run** on a test fork.

The browser flow, its sign-in Worker and its WebAssembly engine were deleted on 2026-12-03; nothing
of it needs setting up.

## 5. Speed changes (done 2026-12-03)

The owner chose all three. They are described in `spec/FORKS.md` sections 4.1 to 4.3.

1. **Build `check42` once.** A new workflow, `.github/workflows/vol-build.yml`, builds it from a
   commit of `main` with `-march=x86-64-v2`, signs it, and publishes it as the release
   `check42-<12 digits>`. The campaign pins it in `runner.check42` (url, sha256). `vol-run`
   downloads it and checks its sha256. `vol-collect` refuses results made with another binary.
   Without the pin, forks build as before. Measured here: the portable binary's output is
   byte-identical to the native one's on 8 parts, at the same speed.
2. **Four parts per job.** The parts are dealt round-robin into bins of `runner.parts_per_job`
   (default 4), and each job runs its bin side by side, one part per core. One part uses about
   22 MB. Costliest first: done, see section 6.
3. **8 work units per assignment** (was 3): 64 parts, 16 jobs. This is the documented value for the
   runner block. It is not a code default, so the owner sets it in the campaign.

**Owner action.** Run `vol-build` once with the campaign's `source_commit`, then paste the printed
`check42` block into the runner block (SETUP step 5). The panel's setup check shows "?" until then.

## 6. Features added 2026-12-03

All described in `spec/FORKS.md` (end of section 12, and 6.6); tests in all four suites.

- **New campaign, min_commit, pin, open/close from the panel**: workflow `vol-campaign.yml`, CLI
  `campaign-update`, panel section "Campaign files".
- **Dry run**: campaign `DRYRUN-N24`, panel button, command `dryrun`.
- **Credit badge**: `GET /badge/<owner>.svg`.
- **Volunteer pause**: disable vol-run in the fork; the controller sees it (`owner_paused`).
- **Costliest parts first**: the controller sends `order`, from the times of finished parts nearest
  in R; vol-run deals in a snake. Whether nearby parts cost alike is not measured yet.
- **The page `/compute/` was rewritten** as a live view of what each fork is doing (FORKS section 7):
  stages, parts with clocks and estimated progress, the knot's lights, the event feed, what a part
  is, and the volunteer's own fork with its badge. It polls `/status` every 15 s only while visible.
- **The browser flow was deleted**: `engine/`, `auth-worker/`, `web/archive/`, the browser modules,
  the sealed-file intake (`intake.py`, `crypto.py`, `run_intake.py`, `vol-intake.yml`,
  `vol-engine.yml`, `spec/vectors/`), `PLAN_VOLUNTEER.md` and `PLAN_WASM_CODING.md`.

## 7. Working rules for whoever resumes

- **Commits.** Commit as chai314:
  `git -c user.name=chai314 -c user.email=<the owner's email> commit`. The repository's local git
  config is already set to this. No Co-Authored-By or Claude lines.
- **Pushing.** Push to `ccr-753264fb-ah5g5m` and to `main`. First check that `main` is included, with
  `git merge-base --is-ancestor origin/main HEAD`. After any Python change, merge `origin/main` into
  `vol/ledger`. There is no local `main` branch.
- **Lean.** No `sorry`, `axiom` or `native_decide` in the Lean libraries.
- **Rust.** `u2rs/difftest.sh` must print ALL IDENTICAL after every change to `u2rs/src`. New Rust
  options must leave the default behaviour unchanged.
- **Heavy jobs.** Charon (`aeneas.sh`), a big `lake build` and difftest compete for memory. Run one at
  a time. Charon has been killed for lack of memory before.
- **Agents.** Several agents may share the working tree. Stage only your own files, by path
  (`git add <paths>`, never `git add -A`).
- **Secrets.** Never put them in the repository.
- **Writing.** Follow CLAUDE.md: plain English, proofs not sketches.
- **The bot.** It uses no AI: GitHub Actions and Python only.
- **Tests.** Run all four:
  - `node --test research/exact/volunteer/controller/worker.test.mjs`
  - `BUNDLE=1 node --test research/exact/volunteer/controller/worker.test.mjs`, after
    `node research/exact/volunteer/controller/bundle.mjs`
  - `cd research/exact/volunteer/py && python3 -m pytest -q`
  - `node research/exact/volunteer/web/tests/e2e.cjs`
- **History.** One merge commit, d1ee1485, is authored "Claude". The owner chose to leave it.
