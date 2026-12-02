# Coding spec: the WebAssembly volunteer client, version 1

Written 2 Dec 2026. This is the work order for the coding agents. Everything that needed a decision or an
experiment has been decided or tried. **Implement exactly what is written. Do not redesign.** If something
here is impossible, stop and report it; do not work around it.

Parent plans: `PLAN_VOLUNTEER.md` (architecture), `PLAN_LEN50.md` (why). The research that shaped this
spec is summarised in section 0.

## 0. Facts established before this spec (all tested on 2 Dec 2026)

1. **The engine works.**
   * `check42` (lean44, Mathlib-free configuration `lean44/ci`) builds to WebAssembly with Emscripten 3.1.74.
   * Native and WebAssembly output are **byte-identical** on every reference part tried: all N from 4 to 28,
     and N = 30 and 32 (see `engine/compare.sh`).
   * It runs in a Chromium module Web Worker, with one fresh instance per part from one compiled module.
   * Speed is 0.69x native at N = 28. Size is 2.0 MB of wasm.
   * The build is `research/exact/volunteer/engine/build.sh`, written and tested. It needed four things:
     * C for the 552 Init and Std modules, generated with `lean -c` from the toolchain sources;
     * the Lean runtime compiled from v4.25.2 sources with `-DLEAN_EMSCRIPTEN`;
     * `config.h` with the small allocator instead of mimalloc;
     * 6 stub symbols (`engine/stubs.cpp`).
2. **The crypto contract works both ways.**
   * The JS side seals in WebCrypto: ECDH P-256, HKDF-SHA256, AES-256-GCM, gzip
     (`web/js/seal.js`).
   * The Python side opens with `cryptography` 50 (`py/volunteer/crypto.py`).
   * Canonical hashes agree between `web/js/formats.js` and `py/volunteer/formats.py`.
   * The vectors are in `spec/vectors/`.
3. **What the prior-art research taught us**, and what it means here:
   * **No framework to fork.** We copy designs: BOINC quorum, GIMPS assignment expiry, distributed.net
     ringers, and the Equational Theories issue → PR → CI workflow.
   * **A static page cannot finish a GitHub sign-in** (no CORS on the token endpoint). So version 1
     submits by **issue attachment** (Mode A), and the volunteer drags one file.
   * **Attachments are public.** So submissions are **encrypted** to the campaign key, and the plaintext
     names the account.
   * **Never run submitted content in a privileged workflow.** Our workflows only parse data, with Python
     `-I`, and no issue text ever appears in `${{ }}` or a shell string.
4. **The repository is public, and GitHub Pages already serves `/site/` from `main`** (`pages.yml`).
   * The volunteer page will be published later at `/compute/`.
   * The page reads the campaign and status files from `raw.githubusercontent.com` on branch
     `vol/ledger`. That site allows CORS, so no Pages redeploy is needed for status changes.

## 1. Files, owners, rules

```
research/exact/volunteer/
  README.md                      agent P (overview, how to run everything)
  engine/                        DONE (main session): build.sh closure.py targets.py config.h stubs.cpp
                                 run_node.mjs compare.sh ref_parts.txt ; dist/ is build output (gitignored)
  spec/vectors/                  DONE (contract vectors; never edit by hand)
  py/
    volunteer/__init__.py        agent P (empty)
    volunteer/__main__.py        agent P (calls cli.main())
    volunteer/formats.py         DONE (contract)
    volunteer/crypto.py          DONE (contract)
    volunteer/campaign.py        agent P
    volunteer/checks.py          agent P
    volunteer/ledger.py          agent P
    volunteer/intake.py          agent P
    volunteer/secrets_.py        agent P   (HMAC helpers; name avoids the stdlib module `secrets`)
    volunteer/transition.py      agent P
    volunteer/audit.py           agent P
    volunteer/cli.py             agent P
    run_intake.py                agent P (the GitHub-facing orchestrator used by the workflow)
    tests/test_*.py              agent P
  web/
    index.html  style.css        agent W
    js/formats.js js/seal.js     DONE (contract)
    js/config.js js/store.js js/chooser.js js/engine.js js/worker.js js/pool.js
    js/mock_engine.js js/app.js js/ui.js                         agent W
    tests/*.test.mjs  tests/e2e.cjs  tests/fixtures/             agent W
  workflows/                     agent P (inactive copies; NOT under .github/)
    vol-intake.yml vol-audit.yml vol-engine.yml
  campaigns/TEST-N24/campaign.json   agent P (test campaign, see 2.1)
```

**Rules for every agent.**
* Write only the files your section assigns to you.
* Never edit DONE files. If you believe one is wrong, stop and report.
* Do not run `git commit`, `git push`, or any GitHub API call. Do not create issues, sessions or agents.
* Python: standard library, plus `cryptography` (installed, version 50).
* JavaScript: plain ES modules. No npm packages in `web/` at runtime. Playwright, which is preinstalled,
  only in `tests/e2e.cjs`.
* Node is 22 (`node`), Python is 3.13 (`python3`).
* Never report a test as passing without running it. Paste the final summary lines of every test run into
  your report.

## 2. Data (contract between agents P and W; already partly implemented in the DONE files)

### 2.1 Campaign: `volunteer/campaigns/<id>/campaign.json`

```json
{
  "id": "TEST-N24",
  "N": 24, "P": 0, "M": 1,
  "wu_size": 1,
  "engine": {"sha256_wasm": "<64 hex>", "sha256_mjs": "<64 hex>", "base_url": "engine/"},
  "targets": [{"name": "3_1", "L": 24}, ...],
  "quorum": 2, "audit_rate": 0.02, "audit_parts": 2, "ringer_rate": 0.01,
  "min_account_age_days": 30,
  "public_key": {"kty": "EC", "crv": "P-256", "x": "...", "y": "..."},
  "repo": "srinjoysom11/-K-NOT_THEORY",
  "ledger_branch": "vol/ledger",
  "open": true
}
```

* `M` is the number of parts of length N in `rcMain`: N ≤ 28 → 1, 30 → 4, 32 → 16, 34 → 64, 36 → 256,
  38 → 1024, 40 → 4096, otherwise 16384.
* **Work unit (WU) i** is the parts `R` with `i*wu_size ≤ R < min(M, (i+1)*wu_size)`, in increasing order.
* The number of WUs is `ceil(M / wu_size)`.
* `targets` is copied from `engine/dist/targets.json` at campaign creation.
* The test campaign `TEST-N24` uses:
  * the key pair in `spec/vectors/TEST_ONLY_key.*`;
  * `N = 24`, `M = 1`, `wu_size = 1`;
  * engine hashes from `engine/dist/SHA256SUMS`, or 64 zeros if dist is absent.
* The real pilot campaign (`N36-pilot`: N = 36, M = 256, wu_size = 16) is created later by the main
  session.

### 2.2 Part result, canonical hashes, submission, envelope

These are already implemented in `formats.py`, `formats.js`, `crypto.py` and `seal.js`. Read those files;
their docstrings are the spec. In short:

* **Part:** `{N, R, P, exit, stdout, stderr}`. stdout and stderr are the exact program output, every line
  ending in `\n`.
* **`canon(part)`** = `sha256( "N R P exit\n" + sha256hex(stdout) + "\n" + stderr )`.
* **`canon_wu(parts)`** = `sha256( concatenation of canon(part)+"\n" in increasing R )`.
* **Submission:** `{v:1, campaign, wu, account, client, engine_sha256, started, finished, parts:[...]}`.
  * `client` is `"wasm-1"` for the page.
  * `account` is the GitHub login typed by the volunteer.
* **Envelope file** `<campaign>-wu<wu>-<account>.vres.txt`. Its content is the JSON envelope:
  `{v, alg, campaign, epk, iv, ct}`.

### 2.3 Ledger: `volunteer/ledger/<campaign>/` on branch `vol/ledger`

| file | written by | content |
|---|---|---|
| `results.ndjson` | intake (append) | one line per accepted submission: `{"wu","account","client","issue","ct_sha256","canon_wu","canon_parts":[...],"engine_sha256","ok_false":[[R,target],...],"received"}` |
| `blobs/<wu>/<account>.json.gz` | intake | gzip of the submission JSON (UTF-8, `separators=(",",":")`) |
| `trusted.ndjson` | audit (append) | one line per part computed on Actions and made public: `{"R","canon","run_id","time"}` |
| `ringers.json` | audit | `{"<hmac_id(R)>": "<hmac_canon(R, canon)>"}`, which hides which parts are ringers |
| `state.json` | transition (rewritten) | per WU: `{"status": "need"\|"accepted"\|"disputed", "how": "quorum"\|"trusted"\|null, "canon_wu", "accounts":[...]}`, plus `"struck": {account: reason}` |
| `status.json` | transition (rewritten) | the public view for the page (2.4) |

### 2.4 `status.json` (read by the page)

```json
{"campaign": "N36-pilot", "generated": "2026-12-02T12:00:00Z", "n_wus": 16,
 "accepted": 3, "need0": [0, 4, 5], "need1": [[1, "alice"], [2, "bob"]], "disputed": [7],
 "credit": {"alice": 2, "bob": 1}}
```

* `need0`: WUs with no counted result.
* `need1`: WUs with exactly one counted account, and that account.
* `credit`: the number of accepted WUs in which the account's result matches the accepted canon.

### 2.5 Secrets (Actions secrets; never in files)

* `VOL_PRIVATE_KEY`: the campaign private JWK, as JSON text.
* `VOL_SECRET`: 32 random bytes, hex. Keys derived from it (`secrets_.py`):
  * `hmac_id(R)` = `HMAC-SHA256(key=VOL_SECRET, msg="ringer-id:<campaign>:<R>")`, hex;
  * `hmac_canon(R, c)` = `HMAC-SHA256(VOL_SECRET, "ringer-canon:<campaign>:<R>:<c>")`, hex;
  * `is_ringer(R)` ⇔ `int(HMAC(VOL_SECRET, "ringer-pick:<campaign>:<R>")[:16], 16) < ringer_rate * 2**64`;
  * `audit_pick(wu)` ⇔ `int(HMAC(VOL_SECRET, "audit-pick:<campaign>:<wu>")[:16], 16) < audit_rate * 2**64`;
  * the `audit_parts` parts of an audited WU are those with the smallest
    `HMAC(VOL_SECRET, "audit-part:<campaign>:<wu>:<R>")`.

Volunteers cannot predict any of these. The maintainers can reproduce all of them.

## 3. Agent P: Python package, intake orchestrator, workflows

Use type hints and docstrings. Every public function gets at least one unit test.

### 3.1 `campaign.py`

```python
@dataclass
class Campaign: id: str; N: int; P: int; M: int; wu_size: int; engine: dict; targets: list[dict]
                quorum: int; audit_rate: float; audit_parts: int; ringer_rate: float
                min_account_age_days: int; public_key: dict; repo: str; ledger_branch: str; open: bool
def load(path) -> Campaign            # validates: types, 0<wu_size, 1<=quorum, rates in [0,1], P in {0,1}
def save(c: Campaign, path) -> None   # json, indent=1, sorted keys
def parts_for_n(N: int) -> int        # the rcMain table of 2.1
def n_wus(c) -> int
def wu_parts(c, wu: int) -> list[int] # raises ValueError if wu out of range
def expected_targets(c) -> list[str]  # names with c.N < L, in campaign order
def new(id, N, P, wu_size, engine_dist_dir, repo, **policy) -> tuple[Campaign, dict]
      # reads engine_dist_dir/SHA256SUMS and targets.json; M = parts_for_n(N); generates a key pair with
      # crypto.keygen(); returns (campaign, private_jwk). The CLI prints the private JWK once to stdout.
```

### 3.2 `checks.py` (pure functions; each returns a list of error strings, empty if fine)

```python
def check_word(word: str, N: int) -> list[str]
    # len == N; letters in "ewnsud"; closed (sum of STEP vectors == (0,0,0));
    # self-avoiding: the N vertices visited before returning to the start are pairwise distinct.
def check_part(p: PartResult, c: Campaign, R_expected: int) -> tuple[list[str], list[tuple[int, str]]]
    # returns (errors, ok_false). Rules, in this order (stop collecting after 50 errors):
    #  N == c.N, P == c.P, R == R_expected, exit == 0
    #  stderr ends with "\n"; lines = stderr[:-1].split("\n")
    #  lines[0] matches RE_CFG with "rcMain" if P == 0 else "rcPlane"
    #  lines[1:-1] all match RE_RESULT with n=N, r=R, m=c.M; their targets, in order, == expected_targets(c)
    #  ok=false lines are not errors: they go to ok_false as (R, target)
    #  lines[-1] matches RE_COUNT with N=N, part=R, M; words= equals the number of stdout lines
    #  stdout is "" or ends with "\n"; each line passes check_word(line, N)
def check_submission(s: Submission, c: Campaign, author: str) -> tuple[list[str], list]
    #  s.v == 1; s.campaign == c.id; s.account.lower() == author.lower();
    #  s.client == "wasm-1" and s.engine_sha256 == c.engine["sha256_wasm"];
    #  0 <= s.wu < n_wus(c); [p.R for p in s.parts] == wu_parts(c, s.wu);
    #  every check_part; total len(stdout) over parts <= 32 MiB
```

### 3.3 `ledger.py`

```python
class Ledger:
    def __init__(self, root: Path, campaign_id: str)    # root = volunteer/ledger
    def results(self) -> list[dict]; def append_result(self, rec: dict) -> None
    def trusted(self) -> dict[int, str]                 # R -> canon (last line wins)
    def append_trusted(self, R: int, canon: str, run_id: str) -> None
    def ringers(self) -> dict[str, str]; def set_ringer(self, hid: str, hcanon: str) -> None
    def write_blob(self, wu: int, account: str, submission_json: dict) -> Path
    def read_blob(self, wu: int, account: str) -> dict
    def write_state(self, state: dict) -> None; def write_status(self, status: dict) -> None
```

* NDJSON files are written with `json.dumps(rec, sort_keys=True, separators=(",",":")) + "\n"`.
* Appends open in mode `"a"`.
* Account names in paths are lowercased and must match `^[a-z0-9-]{1,39}$`. Otherwise raise ValueError.

### 3.4 `intake.py` (pure apart from the ledger)

```python
@dataclass
class Verdict: accepted: bool; reason: str; wu: int | None = None; record: dict | None = None
def process(envelope_text: str, *, campaign: Campaign, ledger: Ledger, private_jwk: dict,
            issue: int, author: str, author_created: datetime, now: datetime) -> Verdict
```

Steps, in order. The first failure returns `Verdict(False, reason)` and writes nothing.

1. `crypto.open_envelope`. The envelope campaign must equal `campaign.id`, and `campaign.open` must be true.
2. `ct_sha256` must not already be in `ledger.results()`. Otherwise the reason is `"copied envelope"`.
3. `author_created` must be at least `min_account_age_days` before `now`.
4. `Submission.from_json`, then `check_submission`.
5. There must be no existing result with the same (wu, account), else `"duplicate"`.
6. Accept:
   * write the blob;
   * build the record of 2.3, with `canon_parts` in R order and `received = now` (ISO, `Z`);
   * `append_result`;
   * return `Verdict(True, "accepted", wu, record)`.

### 3.5 `secrets_.py`

The HMAC helpers of 2.5:

```python
hmac_hex(secret_hex, msg) -> str
hmac_id(secret, campaign, R)
hmac_canon(secret, campaign, R, canon)
is_ringer(secret, campaign, R, rate) -> bool
audit_pick(secret, campaign, wu, rate) -> bool
audit_parts(secret, campaign, wu, parts, k) -> list[int]
```

### 3.6 `transition.py` (deterministic: same inputs give the same outputs)

```python
def decide(c: Campaign, results: list[dict], trusted: dict[int, str], ringers: dict[str, str],
           secret: str | None, now: datetime) -> tuple[dict, dict]     # (state, status)
```

1. **Strikes.** An account is struck if any of its `canon_parts[i]` (part R) differs from:
   * `trusted[R]`, when R is in `trusted`; or
   * the ringer entry, when `secret` is given, `hmac_id(R)` is in `ringers`, and
     `hmac_canon(R, its canon) != ringers[hmac_id]`.

   Record the reason as `"part R disagrees with trusted"` or `"ringer R"`. Without a secret, ringer checks
   are skipped. This is how the page builder can run it.
2. **For each WU**, ignoring the results of struck accounts:
   * if every part of the WU is in `trusted`: `accepted`, how `trusted`, `canon_wu` from the trusted canons;
   * else group the results by `canon_wu`:
     * if some group has at least `c.quorum` distinct accounts: `accepted`, how `quorum`;
     * else if there are 2 or more groups: `disputed`;
     * else `need`, with accounts = the accounts of the single group, if any.
3. **status.json** as in 2.4. Lists are sorted. `credit` counts the accepted WUs in which the account is in
   the accepted group.

```python
def audit_queue(c, state, trusted, ringers, secret) -> list[int]   # sorted list of R
```

The queue contains:
* the ringer parts (`is_ringer`) whose `hmac_id` is not yet in `ringers`;
* for each accepted-by-quorum WU with `audit_pick`, its `audit_parts` not in `trusted`;
* all parts of each `disputed` WU not in `trusted`.

**The output is never written to a file.** It reveals ringers.

### 3.7 `audit.py`

```python
def record(c, ledger, secret, R, part: PartResult, run_id) -> None
```

* Computes `canon`.
* If `is_ringer(R)` and the part is not needed for an audited or disputed WU: `set_ringer(hmac_id,
  hmac_canon)`, hidden.
* Otherwise `append_trusted(R, canon, run_id)`, public.

### 3.8 `cli.py`: `python3 -m volunteer <command>` (argparse; run from `volunteer/py`)

| command | does |
|---|---|
| `campaign-new --id --N --P --wu-size --engine-dist --repo --out DIR` | writes `DIR/<id>/campaign.json`, prints the private JWK |
| `intake --campaign FILE --ledger DIR --envelope FILE --issue N --author A --author-created ISO` | runs `intake.process` (key from env `VOL_PRIVATE_KEY`), prints the Verdict as JSON, exit 0 if accepted, else 3 |
| `transition --campaign FILE --ledger DIR` | `decide` (secret from env `VOL_SECRET`, optional), writes state.json and status.json |
| `audit-queue --campaign FILE --ledger DIR` | prints `R` values, one per line (needs `VOL_SECRET`) |
| `audit-record --campaign FILE --ledger DIR --R R --stdout F --stderr F --exit E --run-id ID` | `audit.record` |
| `verify-vectors` | opens `spec/vectors/sealed_by_js.vres.txt`, checks `part_n24.json` canons; exit 0 if OK |

### 3.9 `run_intake.py`: the workflow's orchestrator

It uses `subprocess.run([...])` with **argument lists only, never `shell=True`**. Environment:
`GH_TOKEN`, `VOL_PRIVATE_KEY`, `VOL_SECRET`, `GITHUB_REPOSITORY`, `GITHUB_RUN_ID`. Steps:

1. **List the open issues:**
   `gh issue list --label vol-result --state open --limit 200 --json number,author,title,body`.
2. **For each issue, oldest first,** with at most 20 per author per run:
   1. **Account age.** `created_at` from `gh api users/<login> --jq .created_at`. The login must match
      `^[A-Za-z0-9-]{1,39}$`; otherwise close the issue with "invalid".
   2. **Attachment URL.** From the body, take the first URL matching
      `https://github\.com/user-attachments/files/\d+/[A-Za-z0-9._-]+\.vres\.txt` or
      `https://github\.com/[^/\s]+/[^/\s]+/files/\d+/[A-Za-z0-9._-]+\.vres\.txt`.
      If there is none, comment "no .vres.txt attachment found" and close.
   3. **Download** with `urllib.request` (timeout 60 s). Read at most 16 MiB + 1 byte; if it is larger,
      reject.
   4. **Find the campaign:** the envelope's `campaign` field must name a directory
      `volunteer/campaigns/<id>/`, matching `^[A-Za-z0-9-]{1,40}$`.
   5. **Validate:** run `intake.process` in-process.
   6. **If accepted:**
      * `git switch -c vol/inbox/issue-<n>` from the current `vol/ledger`, then commit the result line
        and the blob, as user `github-actions[bot]`, with message
        `vol: <campaign> WU <wu> by @<author> (issue #<n>)`;
      * `git push origin HEAD`;
      * `gh pr create --base vol/ledger --head vol/inbox/issue-<n> --title <msg> --body "Validated by
        vol-intake run <run id>."`;
      * `gh pr merge --squash --delete-branch <pr>`;
      * `git switch vol/ledger && git pull --ff-only`;
      * comment "accepted: WU <wu>, canonical hash <canon_wu[:12]>" and close the issue.
   7. **If rejected:** comment "rejected: <reason>" and close the issue with label `vol-rejected`.
3. **After the loop,** for each campaign touched: `transition`. If state.json or status.json changed,
   commit them directly to `vol/ledger` ("vol: status <campaign>") and push.

Write it so that every external call is in one small function (`gh(*args)`, `git(*args)`, `download(url)`).
The tests replace them with fakes.

### 3.10 Workflows (now active in `.github/workflows/vol-*.yml`)

All three use the following, and **never** put `github.event.*` text into `run:` or `${{ }}`:

```yaml
permissions: { contents: write, issues: write, pull-requests: write }
concurrency: { group: vol-ledger, cancel-in-progress: false }
```

* **`vol-intake.yml`**
  * Triggers: `schedule: cron "17 * * * *"` and `workflow_dispatch`.
  * Steps:
    * `actions/checkout@v4` with `ref: vol/ledger`;
    * `pip install "cryptography>=42"`;
    * `git config` for user `github-actions[bot]`;
    * run `python3 -I research/exact/volunteer/py/run_intake.py`.
  * Env from secrets: `VOL_PRIVATE_KEY`, `VOL_SECRET`, and `GH_TOKEN: ${{ github.token }}`.
  * `timeout-minutes: 30`.
* **`vol-audit.yml`**
  * Triggers: `workflow_dispatch` and `schedule: cron "41 3 * * *"`.
  * Steps:
    * checkout `vol/ledger`;
    * install Lean v4.25.2, copying the step "install Lean 4.25.0 (official release from GitHub)" of
      `.github/workflows/lean-enum.yml` with the version changed, including its digest check;
    * `cd research/exact/lean44/ci && lake build check42`;
    * for every open campaign: `audit-queue`, then for each R, at most 200 per run, 4 in parallel with
      `xargs -P4`, run native `check42 N R [1]`, then `audit-record`;
    * `transition`;
    * commit and push to `vol/ledger` as "vol: audit <campaign> run <id>".
* **`vol-engine.yml`**
  * Triggers: `workflow_dispatch` and `push` of tags `engine-v*`.
  * Runs `research/exact/volunteer/engine/build.sh` (the Lean install step as above), then
    `engine/compare.sh`, which must pass.
  * Uploads `engine/dist/*` as a release asset of the tag (`gh release create <tag> engine/dist/*
    --notes-file engine/dist/BUILDINFO`).

### 3.11 Tests (`python3 -m unittest discover -s tests -t .` from `volunteer/py`, all must pass)

Write a fixture builder `tests/util.py` that:
* makes a temporary campaign: N = 24, M = 4, wu_size = 2, quorum 2, the test key;
* makes synthetic part results whose stderr follows 2.2 exactly for the campaign's targets, and whose
  stdout holds valid words (for example `"e"*a + "n"*b + "w"*a + "s"*b` with 2a + 2b = 24, and
  self-avoiding rectangles);
* seals submissions with `crypto.seal`.

Required tests:
* `test_contract`: `verify-vectors` passes; `canon` of `part_n24.json` equals the stored value.
* `test_checks`:
  * valid word;
  * wrong length;
  * bad letter;
  * not closed;
  * self-intersecting (`"enws"*6` is closed but revisits);
  * each stderr rule broken once;
  * `ok=false` collected, not an error;
  * words count mismatch.
* `test_intake`:
  * an honest submission is accepted and writes a result and a blob;
  * the same envelope again gives `copied envelope`;
  * a second envelope from the same account gives `duplicate`;
  * an author different from the account is rejected;
  * a young account is rejected;
  * the wrong engine hash is rejected;
  * a missing part is rejected;
  * a tampered ciphertext (flip one base64 character) is rejected;
  * a closed campaign is rejected.
* `test_transition`:
  * two agreeing accounts give accepted, by quorum;
  * one account gives need1;
  * two disagreeing accounts give disputed;
  * a trusted part disagreeing with an account strikes it, and its WU returns to need;
  * a ringer mismatch with a secret strikes; without a secret it does not;
  * fully trusted gives accepted, by trusted;
  * credit counts;
  * the output is identical across two runs.
* `test_audit`:
  * the queue contains unbuilt ringers and audit picks, and disputed parts;
  * `record` routes ringer parts to `ringers.json` and the others to `trusted.ndjson`.
* `test_run_intake`, with fake `gh`, `git` and `download`:
  * one accepted issue leads to commit, push, PR create, merge, comment and close, in that order;
  * one rejected issue leads to comment and close with a label;
  * the per-author limit is respected;
  * a body without an attachment is handled;
  * an oversized download is rejected.

### 3.12 README.md

Explain, in plain English with short sentences:
* what the system is;
* the trust model in 6 lines: encrypted submissions, quorum of 2, hidden ringers, secret audits, strikes,
  canonical hashes;
* the files;
* how to run the tests and the page locally;
* how a campaign is created and opened: a key pair, two secrets, the `vol/ledger` branch, and the
  workflows moved into `.github/workflows/`.

The last two steps are for the user to do.

## 4. Agent W: the web client

The page works from `file`-free static hosting (`python3 -m http.server` in `volunteer/web`).

### 4.1 `js/config.js`

```js
export function readConfig(location) -> {campaignUrl, statusUrl, engineBase, mock, repo, threads}
```

* Query parameters: `?campaign=URL&status=URL&engine=URL&mock=1&threads=N`.
* Defaults:
  * `campaignUrl = https://raw.githubusercontent.com/srinjoysom11/-K-NOT_THEORY/vol/ledger/research/exact/volunteer/campaigns/N36-pilot/campaign.json`;
  * `statusUrl` = the same with `ledger/N36-pilot/status.json`;
  * `engineBase = "engine/"`;
  * `threads = max(1, floor(navigator.hardwareConcurrency / 2))`.

### 4.2 `js/store.js`: IndexedDB

* Database `knot-volunteer`, version 1.
* Object stores:
  * `parts`, keyPath `["campaign", "wu", "R"]`;
  * `meta`, keyPath `"k"`.

```js
export async function openStore() -> store
store.putPart(campaign, wu, part)        // part = {N,R,P,exit,stdout,stderr}
store.getParts(campaign, wu) -> part[]   // sorted by R
store.clearWu(campaign, wu)
store.getMeta(k) / store.setMeta(k, v)   // e.g. "account", "current" = {campaign, wu, started}
```

* All functions return Promises.
* No other module touches IndexedDB.

### 4.3 `js/chooser.js` (pure)

```js
export function chooseWu(status, account, nWus, rand = Math.random) -> wu | null
```

1. With probability 0.7 pick uniformly from `need1` entries whose account is not `account`
   (case-insensitive), when there are any.
2. Otherwise pick uniformly from `need0`.
3. If both are empty, pick from `need1` excluding own entries. Otherwise return `null`.

Never return a WU for which `need1` names `account`, and never a WU outside `[0, nWus)`.

### 4.4 `js/engine.js`: used inside the worker only

```js
export async function loadEngine({ base, sha256Wasm, mock }) -> { runPart(N, R, P) -> Promise<part> }
```

* **Real mode:**
  * fetch `base + "check42.wasm"` as an ArrayBuffer;
  * compute its SHA-256 with `formats.sha256Hex`. If it is not equal to `sha256Wasm`, throw
    `Error("engine hash mismatch")`;
  * `WebAssembly.compile(bytes)` once;
  * dynamic `import(base + "check42.mjs")`.
* **`runPart`:**
  * creates a **fresh** instance:
    ```js
    createCheck42({print, printErr, instantiateWasm:(imports, ok) => { WebAssembly.instantiate(mod, imports).then(i => ok(i)); return {}; }})
    ```
  * calls `callMain([String(N), String(R)].concat(P ? ["1"] : []))`;
  * returns `{N, R, P, exit, stdout: linesText(out), stderr: linesText(err)}`.

  This is exactly the code tested on 2 Dec in Chromium.
* **Mock mode:** import `mock_engine.js`, and skip the hash check.

### 4.5 `js/mock_engine.js`

```js
export function mockRun(N, R, P, targets, M) -> part
```

It is deterministic and valid under the Python `check_part` rules:
* stdout: for `k = R % 3`, `k` distinct rectangle words of length N (2a + 2b = N, with a = 1 + j for
  j < k);
* stderr: `CFG rcMain` (or `rcPlane`), one `RESULT n=N r=R m=M target=T ok=true` for each target with
  N < L in order, then the count line with `words=k` and nodes = `1000 + R`, `gwCalls=0 gwDead=0
  gwStates=0`.

The mock needs the targets and M. The worker passes them from the campaign.

### 4.6 `js/worker.js`: the message protocol

| from | message | reply |
|---|---|---|
| main → worker | `{type:"init", base, sha256Wasm, mock, targets, M}` | `{type:"ready"}` or `{type:"fatal", message}` |
| main → worker | `{type:"run", id, N, R, P}` | `{type:"done", id, part}` or `{type:"error", id, message}` |

Start it with `new Worker(new URL("./worker.js", import.meta.url), {type: "module"})`.

### 4.7 `js/pool.js`

```js
export class Pool {
  constructor(n, initMsg)            // starts n workers and waits for each "ready"
  async ready()                      // resolves when all are ready; rejects on any "fatal"
  run(N, R, P) -> Promise<part>      // queues; one job per worker at a time
  setSize(n)                         // grow, or shrink after current jobs finish
  stop()                             // terminate all workers; pending promises reject with Error("stopped")
}
```

### 4.8 `js/app.js`: the orchestration (no DOM code; it emits events)

```js
export class App extends EventTarget {
  constructor(config, store)
  async load()      // fetch campaign + status (cache:"no-store"); emits "campaign", "status"
  async start(account, threads)
  stop()
}
```

**`start`** does the following:
1. Saves the account in meta.
2. Resumes `meta.current` if it names this campaign. Otherwise it calls `chooseWu` (null emits
   `"nothing"`) and stores `current = {campaign, wu, started: ISO}`.
3. Runs every missing part of the WU through the pool, and `putPart`s each one as it finishes. It emits
   `"progress" {wu, done, total}`.
4. When all parts are done:
   * `buildSubmission` with client `"wasm-1"`;
   * `seal` to `campaign.public_key`;
   * emits `"sealed" {filename, text, issueUrl}`;
   * then clears `current` and keeps the parts until the user presses "submitted".

**Filename** is `${campaign}-wu${wu}-${account}.vres.txt`.

**`issueUrl`** is
`https://github.com/${repo}/issues/new?labels=vol-result&title=${encodeURIComponent(`vol-result ${campaign} WU ${wu}`)}&body=${encodeURIComponent(BODY)}`.
BODY says in two lines: "Attach the file `<filename>` below (drag it into this box), then press Submit
new issue. Do not edit the file."

**Errors:** emit `"error" {message}` and stop. The engine hash mismatch message is shown verbatim.

### 4.9 `index.html`, `style.css`, `js/ui.js`

* One page, plain HTML. Sections:
  1. **What this is.** Three short paragraphs: the search for the shortest lattice knots; the program runs
     on your computer in WebAssembly, in a background thread; nothing else is read or sent. Link to the
     paper site `../site/`.
  2. **Your GitHub username.** A text input, saved in meta, required, pattern `^[A-Za-z0-9-]{1,39}$`.
  3. **Threads.** A range input from 1 to `navigator.hardwareConcurrency`.
  4. **Start / Stop.**
  5. **Progress.** WU number, a parts bar, the elapsed time, and a log of the last 20 events.
  6. **When sealed.** A "Download result file" button (a Blob URL with `download=filename`) and an "Open
     GitHub issue" link (`issueUrl`, `target=_blank`). Then a "I have submitted it" button: `clearWu`,
     and start the next WU.
  7. **Campaign status.** Accepted / total WUs, and the top 20 `credit` entries.
* The CSS is light and dark aware (`prefers-color-scheme`), readable at 360 px width, with no external
  fonts.
* `ui.js` connects the DOM to `App` events. It holds no logic beyond display.

### 4.10 Tests (all must pass)

**Unit tests:** `node --test web/tests/` (Node's test runner; files `*.test.mjs`).
* **`contract.test.mjs`:**
  * `canonPart` and `canonWu` of `spec/vectors/part_n24.json` equal the stored hashes;
  * `seal` of `spec/vectors/submission_n24.json` with the TEST key, written to a temporary file, is opened
    by
    `python3 -c "import sys,json; sys.path.insert(0,'../py'); from volunteer.crypto import open_envelope; ..."`
    via `child_process.execFileSync`, and the decrypted JSON equals the input.
* **`chooser.test.mjs`:** the probabilities with a seeded `rand`, own-WU exclusion, empty lists give
  null, the range bounds.
* **`mock.test.mjs`:** for N = 24 and R from 0 to 5, `mockRun` output passes the Python `check_part`.
  Call Python by `execFileSync` with a small script under `web/tests/fixtures/check_part.py` that imports
  `volunteer.checks` from `../py`. Until agent P's `checks.py` exists, the test is skipped with a clear
  message.
* **`formats.test.mjs`:** `buildSubmission` sorts the parts by R and has exactly the fields of 2.2.

**End to end:** `node web/tests/e2e.cjs` (Playwright; `require("playwright")` works anywhere;
`chromium.launch()` needs no options; do not run `playwright install`).
* Start `python3 -m http.server <free port>` in `volunteer/web`. Serve the fixtures:
  * `tests/fixtures/campaign_test.json`: the TEST-N24 campaign, with `public_key` = the TEST key and
    `engine.sha256_wasm` = the hash of the engine used;
  * `tests/fixtures/status_test.json`: `need0 = [0]`.
* **Run 1, mock:** `index.html?campaign=tests/fixtures/campaign_test.json&status=tests/fixtures/status_test.json&mock=1&threads=1`.
  * Fill the username `test-user`, then Start.
  * Wait for the download button.
  * Read the sealed text through `page.evaluate` on a test hook (`window.__lastSealed`, set by
    `ui.js`).
  * Decrypt with the Python one-liner and check: account, wu 0, 1 part, and `check_part` OK when
    `checks.py` exists.
* **Run 2, real engine**, only if `engine/dist/check42.wasm` exists: the same without `mock=1`, with
  `engine=../engine/dist/`.
  * The decrypted part must be **byte-identical** to native `check42 24 0`. The native binary is
    `research/exact/lean44/ci/.lake/build/bin/check42`.
* **Run 3, tamper:** change one base64 character of the sealed text. Python `open_envelope` must raise.
* **Run 4, resume:**
  * campaign `wu_size = 2`, `M = 2`, mock;
  * stop after the first part, reload the page, Start again;
  * only the missing part runs (check through the event log), and the sealed submission has 2 parts.
* Print `E2E PASS` or the failing step, and exit with code 0 or 1.

## 5. Gates and the order of work

* **Agent P is done when:** all of 3.11 passes; `python3 -m volunteer verify-vectors` exits 0; the three
  workflow YAML files parse (`python3 -c "import yaml"` is not available, so check them with a minimal
  hand-written loader or by inspection); README written.
* **Agent W is done when:**
  * `node --test web/tests/` passes. The mock test may be skipped only if `checks.py` does not exist yet.
  * `node web/tests/e2e.cjs` prints `E2E PASS`, with run 2 included if `engine/dist` exists. The main
    session builds `engine/dist` with `engine/build.sh` before the agents start.
* **Main session after both:**
  * re-run every test;
  * `engine/compare.sh` (IDENTICAL 25/25);
  * a manual look at the page;
  * then commit;
  * then report to the user.
  * Creating the `vol/ledger` branch, the secrets, the pilot campaign, and moving the workflows into
    `.github/workflows/` are for the user to approve.
