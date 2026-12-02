# Subplan: volunteer computing in the browser for the n = 48 campaign

Written 2 Dec 2026. Parent plan: `PLAN_LEN50.md` (Phase 4, the runs). The design follows the concepts of
BOINC (Berkeley Open Infrastructure for Network Computing): work units, replication with a quorum, a
validator, credit, and adaptive replication. It replaces BOINC's project server with GitHub: the repository
holds the record, GitHub Pages serves the client, and GitHub Actions does the server work.

## 1. The problem it solves

* The Lean search at n = 48 needs thousands of runner-hours even after the speed-up of `PLAN_LEN50.md`
  section 5.
* GitHub Actions gives us about 20 runners at a time, about 480 runner-hours a day.
* Volunteers who open a web page can add CPU time, provided we can trust what they send back.

**What volunteers can realistically add.** One runner has 4 vCPUs.
* A volunteer laptop gives 4 to 8 threads for some hours a day, at about 0.6 times native speed in
  WebAssembly.
* Replication of 2 halves the useful work.
* So about 300 active volunteer machines are needed to match GitHub Actions.
* Volunteers are an addition to Actions, not a replacement. The design must work at 10 volunteers as well
  as at 1,000.

## 2. The trust model: what a result must prove

A work unit (WU) is a set of parts (N, r, m) of `check42`, typically 64 parts, about 30 to 60 minutes of one
thread. Its result is:
* the canonical log of each part (RESULT lines, node count, the SHA-256 of the returned words, and the
  binary hash);
* the returned words.

**Threats.**

| threat | example | defence |
|---|---|---|
| T1. Honest error | a bad memory bit, a browser bug, a tab killed mid-write | determinism and replication (2.1, 2.2) |
| T2. False claim of "nothing found" | a lazy or malicious volunteer submits `ok=true` with fewer words, without computing | replication by distinct accounts (2.2), random audit (2.3) |
| T3. Forged words | words that are not valid shortest-candidate polygons | full check of every returned word (2.4) |
| T4. Tampered client | a modified page or binary | reproducible build, pinned hashes (2.5) |
| T5. Attack on the repository | a submission that injects shell or YAML into a workflow, or floods issues or PRs | the workflow security of section 5 |
| T6. Many fake accounts (Sybil) | one person with ten accounts forms a quorum alone | account rules (2.2) and audit (2.3) |

**The important asymmetry.** Every returned word can be checked cheaply. The expensive and uncheckable claim
is the *absence* of other words: the search visited every node. So T2 is the threat that matters, and the
design is built around it.

### 2.1 Determinism

* The search uses only integers, and WebAssembly integer semantics are the same on every machine.
* So the same binary on the same part gives a byte-identical log, apart from the timing fields.
* The canonical log is the log with the `seconds=` field removed. Every comparison below is on canonical
  logs, so two honest results always agree exactly.
* **Gate V0 (section 7)** checks this against the native runs already done on Actions.

### 2.2 Replication with a quorum (BOINC: target_nresults, min_quorum)

A WU is accepted when one of these holds:
* **(a)** Two results from two distinct volunteer accounts have byte-identical canonical logs and identical
  word hashes.
* **(b)** One result came from a trusted host: a GitHub Actions runner, or a machine of the authors whose
  key is listed in `volunteer/trusted_hosts.json`.

**Account rules for the quorum.**
* A GitHub account at least 30 days old.
* The two results come from two different accounts.
* An account may not supply both results of more than a small share of the WUs of one campaign (default:
  none, if the pool allows).

**When the results disagree.**
* The WU gets a third result from a trusted host.
* An account that is wrong once loses its quorum rights for the campaign.
* Its other results are marked for recomputation.

**Adaptive replication** (BOINC's mechanism).
* An account with at least 50 accepted results and no disagreement counts as *reliable*.
* A WU from a reliable account needs only one result, but it is audited at a higher rate (2.3).
* This nearly doubles throughput once the volunteer pool is stable.
* Turn it on only after the pilot (section 7, V4).

### 2.3 Random audit on Actions

* A fraction `a` of accepted WUs (default 2 %; 10 % for single-result WUs from reliable accounts) is
  recomputed on Actions **one part at a time**.
* For each audited WU, Actions recomputes k randomly chosen parts of its 64 (default k = 2) and compares
  canonical logs.
* **Unpredictability.** The audit choice is made after submission, from the SHA of the commit that recorded
  the result. A volunteer cannot predict it when computing.
* **Detection.** A cheater who skipped a fraction f of the parts in a WU is caught with probability about
  1 − (1 − f)^k for each audited WU.
  * Over a campaign the probability of escaping goes to zero geometrically in the number of that
    account's audited WUs.
  * One detected mismatch invalidates every result of the account.
* **Cost.** About a × (k/64) of the campaign, that is about 0.06 % at the defaults, plus single-result
  audits.

### 2.4 Full check of the returned words (on Actions, cheap)

For every word in a result, the validator checks:
* it has length N;
* it is closed and self-avoiding;
* it is in canonical position;
* it passes the DMON tests (the Lean program `checkWord`, which we add);
* its quandle counts, recomputed, give the RESULT line it claims.

The validator also checks that the SHA-256 of the words equals the hash in the log. These checks cost
milliseconds per word.

### 2.5 The client cannot be swapped unnoticed

* The WebAssembly binary is built by a workflow from a tagged commit, with a pinned Emscripten version.
  The build must be reproducible: the same commit gives the same SHA-256.
* `volunteer/campaign.json` lists the accepted binary hash.
* Every log contains that hash, and the validator rejects any other.
* The page loads the binary with a Subresource Integrity hash.
* A modified client therefore produces results that are rejected, unless its output is byte-identical to the
  honest one, which is harmless.

### 2.6 What the paper can say

For every part of every length, the paper can state one of:
* the part was computed on GitHub Actions; or
* it was computed by two volunteers whose canonical logs agree byte for byte, and a random 2 % of such WUs
  were recomputed on Actions with no disagreement.

The ledger (section 3) is the evidence. This is weaker than "every part on Actions", and the paper must say
so in one plain sentence. Parts that were only computed once by a reliable account should be listed
separately, or recomputed on Actions before the paper is written.

## 3. Source of truth: the repository

```
volunteer/
  campaign.json          current campaign: N, m, parts per WU, binary sha256, source commit,
                         quorum, audit rate, account rules, open/closed
  trusted_hosts.json     public keys of the authors' machines (signing of native results)
  wu/N48.json            WU list for a campaign (generated, deterministic: WU i = parts 64i .. 64i+63)
  ledger/N48/shard-000.ndjson
                         append-only, one line per result: WU, account, client (wasm/native/gha),
                         binary sha, canonical-log sha, words sha, issue/PR number, time
  ledger/N48/accepted.ndjson
                         one line per accepted WU: how (quorum/trusted/reliable), result ids, audit outcome
  audits/N48.ndjson      audited WU, parts, outcome, run id
  status/                generated by Actions, deployed to Pages (not edited by hand)
```

* **The blobs live in GitHub Releases, not in git.** The full logs and words, gzip-compressed, go to a
  release per campaign shard. At n = 48 they are too big for git: about a million parts.
* Git holds their SHA-256 in the ledger, so the record is anchored in git, and a blob is trusted only if its
  hash matches.
* The ledger branch is `vol/ledger`. It is merged into the working branch only at the end of a campaign, so
  that thousands of result commits do not trigger the paper site's Pages workflow.

## 4. Communication: page, GitHub and Actions

```
 volunteer's browser (GitHub Pages: /compute/)
   1. GET status/N48.json (which WUs need results, cached for 10 min)
   2. pick a WU at random among those still needing results, preferring
      WUs with one result not from this account
   3. run 64 parts in Web Workers (one WebAssembly instance per worker), and
      save each finished part in IndexedDB, so a closed tab resumes where it stopped
   4. submit: canonical logs and words, compressed
        │
        ▼
 submission (two modes, section 4.1)
        │
        ▼
 GitHub App "knot-compute-bot"
   5. writes the result to branch vol/inbox/<account>/<id>, and opens a PR into vol/ledger
        │
        ▼
 Actions on that PR (no secrets, read-only token)
   6. validator: format, binary hash, size limits, the word check of 2.4,
      then appends ledger lines
   7. if green: the PR auto-merges (bot), and the blobs are uploaded to the release
        │
        ▼
 Actions on push to vol/ledger (and every hour)
   8. transitioner: decides which WUs are accepted (quorum, trusted, reliable),
      chooses audits from the merge-commit SHA, and queues audit jobs
   9. rebuilds status/*.json and the credit table, and redeploys Pages
  10. comments on the volunteer's PR: accepted / waiting for quorum / audited
```

There is no lease or lock. Two volunteers may take the same WU at the same time, and this is fine: the
second result is the quorum's replica. With random choice and the preference rule in step 2, about 10 % of
volunteer time is wasted at the end of a campaign. That is the price of having no server.

### 4.1 How a result reaches GitHub

GitHub Pages is static. To write to GitHub the page needs a credential, and it must never hold the bot's
key. There are two modes.

**Mode A, no infrastructure (pilot).**
* The page saves the result as a file `wu-48-01234.res.gz`.
* It then opens a prefilled "new issue" page (title and label `vol-result` set by the URL). The volunteer
  attaches the file by dragging it in.
* An hourly workflow reads the open `vol-result` issues, downloads the attachments and does steps 5 to 10.
* The issue author is the account. It costs one manual step per WU.

**Mode B, one click (production).**
* The volunteer signs in with GitHub (OAuth of the GitHub App).
* The page POSTs the result with the user token to a small **relay**: about 100 lines in a Cloudflare
  Worker or similar.
* The relay checks the token, which gives the account name, applies a size and rate limit, and uses the
  App's installation token to create the inbox branch and the PR (step 5).
* The relay's code is in `volunteer/relay/`, and it is deployed by a workflow. Its only secrets are the
  App key and client secret, held as workflow and relay secrets.
* **The relay is needed because** GitHub's OAuth token endpoint does not accept calls from a browser page
  (no CORS), so a static page cannot finish the sign-in. *To check in V3:* if GitHub's PKCE support for
  Apps allows a browser-only exchange, the relay shrinks to nothing, and the page creates the PR itself
  with the user token.

**A PR for every submission** gives each volunteer a visible, credited contribution. At scale, more than
about 500 submissions a day, the bot switches to **one batched PR per hour** (inbox branches merged
together), so the PR list stays readable. Credit stays per account in the ledger.

### 4.2 Native volunteers (the authors' machines and power users)

* A command-line client: `volunteer/client/run.sh` downloads the native `check42` release binary (the same
  source commit), takes a WU, runs it, and submits with `gh`.
* This is the same protocol and the same validator.
* Native results signed with a key in `trusted_hosts.json` count as trusted (quorum (b)).
* Native code is about 1.5 to 2x faster than WebAssembly.

## 5. Security of the workflows

* **Submissions are untrusted data.** No workflow puts issue or PR text into a shell command or a
  `${{ }}` expression. Every field is read from a file by the validator (Python, `-I`), checked against a
  strict schema, and size-limited: logs at most 64 KB, words at most 8 MB compressed per WU.
* **Two jobs per PR.**
  * Validation runs with `contents: read` and no secrets.
  * A separate job, `pull_request_target` or `workflow_run`, with write permission only merges PRs that
    the validation job passed, and touches nothing but `volunteer/ledger/`.
  * A PR that changes any other path is closed automatically.
* **Branch protection.**
  * `vol/ledger` accepts merges only from the bot.
  * The working branch and `main` are never written by the volunteer system.
* **Rate limits.**
  * Per account: at most 20 submissions an hour.
  * The relay also rate-limits by IP address.
* **Actions capacity.** Validation is batched (hourly, or one job per PR with a 5-minute limit), so
  volunteer traffic cannot crowd out the search jobs.

## 6. The client page (`/compute/` on the existing GitHub Pages site)

**Engine.**
* `check42` is built with Emscripten as one WebAssembly module plus a JS loader.
* Each Web Worker holds its own instance, so the page needs no SharedArrayBuffer. GitHub Pages cannot send
  the COOP/COEP headers that SharedArrayBuffer needs.
* Arguments are passed with `callMain`, and stdout is captured as the log.

**Controls.**
* Start and stop, and the number of threads (default: half of `navigator.hardwareConcurrency`).
* Pause when the page is hidden or the device is on battery, where the browser reports it.
* Progress of the current WU, the account's credit, and the campaign's progress.

**Persistence.**
* Finished parts are kept in IndexedDB until the WU is submitted. A closed tab resumes with the next
  unfinished part.
* Each WU is short (64 parts, 30 to 60 minutes in total), so little is lost if a tab is killed.

**Consent and privacy.**
* The page says what runs, how much CPU it takes, and that the GitHub account name is public in the ledger
  and the credits.
* Nothing else is collected.
* A volunteer may compute without signing in, but such results cannot enter the ledger.

**Explanation.** A short section on what is being computed, with a link to papers 1 and 2. This follows the
writing rules of `CLAUDE.md`.

## 7. Phases, each with a gate

| phase | work | gate (must hold before the next phase) |
|---|---|---|
| V0 feasibility, 2 to 3 days | Build `check42` (lean44, Lean v4.25.2: generated C and the Lean runtime) with Emscripten; run it in Node and in a browser worker | Canonical logs byte-identical to the native Actions logs on at least 200 parts of n = 34 to 40; speed at least 0.5x native; memory below 2 GB per instance. **Risk:** the Lean runtime under Emscripten for this version. The fallback is to build the runtime from source with the same flags upstream uses for its WebAssembly target |
| V1 protocol, 2 to 3 days | `campaign.json` and WU schema; canonical log; `checkWord` in Lean; validator, transitioner and status builder (Python), with tests | Synthetic campaign: honest, duplicate, forged-word, missing-part and wrong-hash results are all classified correctly |
| V2 page, 3 to 4 days | Worker pool, IndexedDB resume, Mode A submission, status display | A WU finished on Firefox and on Chrome gives identical canonical logs; a killed tab resumes |
| V3 bot, 3 to 4 days | GitHub App, relay (Mode B), inbox branches and PRs, auto-merge, audit jobs, credit table | Red-team test: workflow injection strings, oversized blobs, PRs touching other paths, Sybil pair, cheating client skipping 10 % of parts. All rejected or caught by audit |
| V4 pilot, 1 week | A volunteer re-run of the parts of n = 40 already done on Actions, so every answer is known; first a few people, then public | All accepted WUs match Actions; measured throughput, waste and dropout |
| V5 live | Campaigns n = 44, 46, 48 alongside Actions; Actions takes the WUs that volunteers leave unfinished near the end of each campaign | Before the paper, every part is accepted under 2.2, and the audit log has no unresolved mismatch |

V0 can start now. The rest waits for the binary of the main plan's Phase 1, but only the binary hash in
`campaign.json` changes.

## 8. BOINC and our design, side by side

| BOINC component | here |
|---|---|
| project server, database | the repository: `volunteer/` and `vol/ledger`, blobs in Releases |
| scheduler (hands out work) | the static `status/*.json` plus random choice in the client (no leases) |
| feeder, work generator | `wu/N48.json`, generated from `campaign.json` |
| client and app | the web page plus the WebAssembly `check42`, or the native command-line client |
| file upload handler | Mode A: issue attachment. Mode B: relay plus GitHub App |
| validator, quorum | the validator workflow on each PR, and the transitioner (2.2) |
| homogeneous redundancy | not needed: WebAssembly integer code is deterministic everywhere |
| adaptive replication | reliable accounts (2.2), with heavier audit |
| assimilator | merge into `vol/ledger`, blobs to Releases, status rebuild |
| credit | node counts per account, in the ledger and on the page |

## 9. What the user must provide or decide

1. **A GitHub App for the bot.** It has to be created by the repository owner (Settings, Developer
   settings) with permissions contents:write and pull_requests:write on this repository only.
2. **A host for the relay** (Mode B): for example a free Cloudflare account. Alternatively stay with Mode A
   (no relay, one manual step per WU).
3. **The quorum policy:** replication 2 for everyone, or adaptive replication after the pilot.
4. **Whether the paper may count volunteer-computed parts** (the sentence in 2.6). If not, volunteers
   can still do the classification runs and cross-checks, and Actions does the proof runs.
5. **The public face:** project name, privacy text, where the page is announced.
