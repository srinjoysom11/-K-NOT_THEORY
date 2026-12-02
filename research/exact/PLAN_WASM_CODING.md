# Coding plan: the WebAssembly volunteer client (first version)

Written 2 Dec 2026. Parent plans: `PLAN_VOLUNTEER.md` (architecture), `PLAN_LEN50.md` (why). This file
is the work order for the coding agents. It records what the prior-art research of 2 Dec taught us and turns
the architecture into files, interfaces and tests.

## 0. What we learned, and the decisions it forces

| finding | consequence for the code |
|---|---|
| No maintained browser volunteer framework exists. Pando has no result validation; boincjs has no licence | We write the client, but copy designs: BOINC quorum and adaptive replication, GIMPS lease expiry, distributed.net ringers |
| Lean 4 has no supported WebAssembly target. Its runtime uses mmap, threads and libuv | Track A compiles the Lean-generated C, plus the Lean runtime built from source for v4.25.2, with Emscripten. Unused pieces (libuv, threads, the task manager) get a single-threaded build or stubs |
| A static page cannot finish a GitHub sign-in: the OAuth token endpoint has no CORS | First version uses **Mode A**: the page saves a result file, and the volunteer attaches it to a prefilled issue. The relay (Mode B) comes later |
| The Equational Theories Project used one issue per task, PRs and a ledger rebuilt by CI | Results arrive as issues, CI validates and writes the ledger, and the status is regenerated from the ledger |
| Fork code must never run in a privileged workflow ("pwn request") | Intake runs only our Python on submitted *data*. Workflow files stay inactive in `volunteer/workflows/` until the user turns them on |
| **New issue the research exposed: copying.** Issue attachments are public, so a second account could copy the first account's result and fake the quorum | Results are **encrypted to the project's public key** in the browser (WebCrypto ECDH P-256 + AES-GCM). The plaintext names the submitting account. The intake workflow decrypts with a secret key. Identical ciphertexts are rejected. The ledger publishes only hashes until a WU is accepted |
| Ringers only work if hidden. The ledger is public, so known parts are visible | **Hidden ringers**: Actions computes a random 1 % of parts in advance and keeps their results secret (only a salted hash in the repository) until the campaign ends. They still show as "needed" in the public status |

## 1. Directories and ownership

* `research/exact/wasm/`: **Track A, the engine.** Builds `check42.mjs` + `check42.wasm`.
* `research/exact/volunteer/`: **Track B, the platform.** Specs, Python tools, web page, inactive
  workflows.

Agents write only inside their own directory, plus `/tmp/...scratchpad/`. They never commit, push, or edit
other files.

## 2. The interface between the tracks (fixed now)

### 2.1 Engine module (Track A produces it, Track B consumes it)

* Emscripten flags: `-sMODULARIZE=1 -sEXPORT_ES6=1 -sEXPORT_NAME=createCheck42 -sENVIRONMENT=web,worker,node`
  `-sINVOKE_RUN=0 -sEXIT_RUNTIME=0 -sALLOW_MEMORY_GROWTH=1 -sMAXIMUM_MEMORY=4GB`
  `-sEXPORTED_RUNTIME_METHODS=callMain`.
* Use:
  ```js
  import createCheck42 from './check42.mjs';
  const out = [], err = [];
  const m = await createCheck42({ print: s => out.push(s), printErr: s => err.push(s),
                                  wasmBinary /* optional ArrayBuffer, to compile once */ });
  const code = m.callMain(['36', '17']);   // N, R  (optional third arg '1' = rcPlane)
  ```
* **One fresh module instance per part.** The Lean runtime keeps global state, so `callMain` is called
  exactly once per instance.
* **The output is exactly the native output.**
  * stdout: the returned words, one per line.
  * stderr: the `CFG ...` line, the `RESULT ...` lines, and the final
    `N=... part=.../... nodes=... words=... gwCalls=... gwDead=... gwStates=...` line.
  * check42 prints no timing, so the whole text is canonical.

### 2.2 Part result (Track B), the unit of comparison

```json
{"N":36,"R":17,"P":0,"exit":0,
 "stdout_sha256":"<hex of stdout bytes, lines joined by \n with trailing \n>",
 "stderr":"<full stderr text, lines joined by \n with trailing \n>",
 "words_gz_b64":"<gzip+base64 of stdout>"}
```

The **canonical hash** of a part is
`sha256("N R P\n" + stdout_sha256 + "\n" + stderr)`. Two results agree when their canonical hashes are
equal.

## 3. Track A: the engine (agent A)

**Goal.** Build `check42` (sources `research/exact/lean44/L42Check.lean` and `L42/**`, built through
`research/exact/lean44/ci/lakefile.toml`, no Mathlib) to WebAssembly. Its output must be byte-identical to
the native build.

**Steps.**
1. `wasm/env.sh`: the toolchain.
   * Install the Emscripten SDK by `git clone https://github.com/emscripten-core/emsdk` into
     `/tmp/.../scratchpad/emsdk`, then `./emsdk install 3.1.74 && ./emsdk activate 3.1.74`. Pin the
     version and record it.
   * Lean is `~/.elan/toolchains/leanprover--lean4---v4.25.2`. Its `bin` directory must be on PATH.
2. `wasm/native_ref.sh`: the reference.
   * `cd ../lean44/ci && lake build check42`.
   * Run `check42 N R` for every (N, R) in `wasm/ref_parts.txt`. Store stdout and stderr in
     `/tmp/.../scratchpad/wasm_ref/`.
   * `ref_parts.txt`: all parts for N = 4 to 28, all 4 parts of N = 30, and 8 parts of N = 32.
   * Look up M(N) in `L42/Targets.lean` (`rcMain`).
3. `wasm/gen_c.sh`: the C files.
   * Our modules: the `.c` files lake writes under `../lean44/ci/.lake/build/ir/`.
   * Init and Std: generate C with `lean -c out.c path/Module.lean`, with `LEAN_PATH` set to the
     toolchain's `lib/lean`. Do this only for the **import closure** of `L42Check`; get the closure by
     reading the `import` lines recursively.
   * Put everything under `/tmp/.../scratchpad/wasm_build/c/`.
4. `wasm/build_runtime.sh`: the Lean runtime.
   * `git clone --depth 1 --branch v4.25.2 https://github.com/leanprover/lean4` with a sparse checkout of
     `src/runtime`, `src/include` and `src/cmake`.
   * Compile `src/runtime/*.cpp` with `em++ -O3 -DLEAN_EMSCRIPTEN -DNDEBUG`. Turn off threads, libuv and
     GMP, so Lean uses its own bignum code: find the macros in `src/runtime` (`LEAN_MULTI_THREAD`,
     `LEAN_USE_GMP`, `LEAN_EMSCRIPTEN`, the `uv` use).
   * Where a file cannot build without libuv or pthreads, compile a stub file
     `wasm/stubs/uv_stubs.c` that defines the referenced symbols to abort. check42 does no async IO.
   * Record every stub and every macro in `wasm/NOTES.md`.
5. `wasm/build.sh`: compile all C from step 3 with `emcc -O3 -I<toolchain>/include`, link with the
   runtime and the flags of 2.1. Output: `wasm/dist/check42.mjs`, `wasm/dist/check42.wasm`, and
   `wasm/dist/SHA256SUMS`.
6. `wasm/run_node.mjs`: usage `node run_node.mjs N R [P]`. It prints the module's stdout and stderr
   exactly like the native program.
7. `wasm/compare.sh`: runs the parts of `ref_parts.txt` through `run_node.mjs` and compares with the
   reference byte for byte. It prints `IDENTICAL k/k` or the first difference.
8. `wasm/REPORT.md`:
   * the Emscripten and Lean versions;
   * wasm size;
   * time and peak memory against native for N = 28 (one part) and one N = 30 part;
   * the result of `compare.sh`;
   * every stub and patch.

**Gate A.**
* `compare.sh` prints IDENTICAL for every reference part.
* WebAssembly runs at no less than 0.4x native speed in Node.
* Peak memory is below 2 GB for the N = 30 part.

**Fallback.** If the Emscripten build of the runtime cannot be made to work, try wasi-sdk 24 (download from
the GitHub release `WebAssembly/wasi-sdk`, run with `node:wasi`). Report which way worked.

## 4. Track B: the platform (agent B)

Plain files only: Python standard library, plain JavaScript (ES modules, no bundler, no npm runtime
dependencies). Every Python tool has tests (`unittest`), run with `python3 -m unittest discover
volunteer/tests`.

1. `volunteer/spec/`, with a JSON schema each plus a short markdown explanation:
   * `campaign.json`: campaign id, N, M, P, parts per WU (64), engine sha256 (`check42.wasm`),
     source commit, quorum (2), audit rate, ringer rate, the project's public key (JWK), the minimum
     account age in days (30), and whether the campaign is open.
   * `wu.json`: WU i = parts [64i, 64i+64) of length N, with the last WU shorter.
   * the part result (2.2);
   * the **submission**: `{campaign, wu, account, client:"wasm"|"native", engine_sha256, started, finished,
     parts:[part results]}`. It is gzipped, then encrypted, then wrapped as
     `{"v":1,"alg":"ECDH-P256+A256GCM","epk":JWK,"iv":b64,"ct":b64}` in a file `*.vres`.
   * the **ledger lines** (NDJSON):
     * `results`: `{campaign,wu,account,issue,ct_sha256,canon:[part canonical hashes],time}`;
     * `accepted`: `{campaign,wu,how:"quorum"|"trusted"|"ringer-checked",results:[...],time}`;
     * `audits`, `ringers` (salted hashes only), `strikes`.
2. `volunteer/tools/`:
   * `make_campaign.py` writes `campaign.json` and the WU list. It also generates a P-256 key pair: the
     public JWK goes into campaign.json, and the private JWK is printed **once** to stdout, for the
     Actions secret. It is never written to the repository.
   * `crypto_box.py`: ECDH P-256 + HKDF-SHA256 + AES-256-GCM, interoperable with WebCrypto.
     * Python's standard library has no AES-GCM or ECDH. So implement the pure-Python P-256 point
       multiplication, AES and GCM from the standards (FIPS 197, SP 800-38D, SEC 1).
     * Test them against the published test vectors.
     * It is slow but fine for intake volumes.
     * If `cryptography` is importable, use it instead, but the tests must pass with both.
   * `validate.py SUBMISSION.vres --campaign C --key PRIVATE_JWK_FILE`. Steps:
     * decrypt;
     * check the schema;
     * check `engine_sha256` against the campaign;
     * check the WU number and that the parts are exactly the WU's parts;
     * check each part: `exit == 0`; stderr has the expected line shapes and its `n=` and `r=` values
       match; the RESULT targets are exactly those with N < L (target list passed in as JSON); the
       stdout sha matches the words;
     * check each word: length N, letters in `ewnsud`, closed (the step sum is 0), self-avoiding;
     * a size limit.

     It prints a JSON verdict and never executes submitted content.
   * `transition.py`: reads the ledger and decides accepted WUs.
     * Rule: 2 distinct accounts with equal canonical hashes for every part, or 1 trusted result.
     * Disagreements are flagged.
     * Audits are chosen from `sha256(commit_sha + wu)` against the audit rate.
     * Ringer parts are checked against the hidden hashes. On a mismatch the account gets a strike, and
       all its results are invalidated.
   * `build_status.py`: writes `status/<campaign>.json`: the WUs that need results (none, or one, from
     whom), and the counts. It never reveals which parts are ringers.
   * `tests/`, with synthetic campaigns:
     * an honest pair;
     * a duplicate account;
     * a copied ciphertext;
     * a forged word (not closed);
     * a missing part;
     * a wrong engine hash;
     * a wrong ringer;
     * a disagreement;
     * an oversized submission.
3. `volunteer/web/`, a static page.
   * `index.html`: explanation, consent text, start and stop, a threads slider, progress, and a GitHub
     username field (Mode A uses the issue author; this field is only for display).
   * `app.js`:
     * fetches `campaign.json` and `status/<campaign>.json`;
     * chooses a WU at random, preferring WUs with one result;
     * keeps a pool of `worker.js` workers, finished parts in IndexedDB, and resume.
   * `worker.js`: loads the engine (2.1) and runs one part per message, with a fresh instance each time.
     With `?mock=1` it uses `mock_engine.js`, which gives deterministic fake output in the right format,
     so the page can be tested before Track A is done.
   * `submit.js`:
     * builds the submission, gzips it (`CompressionStream`), and encrypts it with WebCrypto to the
       campaign key;
     * offers the file for download;
     * opens `https://github.com/<repo>/issues/new?labels=vol-result&title=vol-result+<campaign>+wu+<i>&body=<instructions>`.
   * `tests/web_test.mjs`, a Node test of the pieces that run in Node 22:
     * the submission build and encryption;
     * decryption by `crypto_box.py`, through a subprocess (the round-trip test of the crypto);
     * WU choice;
     * the mock engine.
4. `volunteer/workflows/`: inactive copies. They go under `.github/workflows/` only with the user's
   approval.
   * `vol-intake.yml`:
     * schedule hourly and `workflow_dispatch`;
     * list open issues labelled `vol-result`;
     * download each attachment;
     * run `validate.py` with the key from secrets;
     * append ledger lines, using only parsed and checked fields;
     * comment on and close the issue;
     * permissions `issues: write, contents: write`;
     * no issue text ever in `${{ }}` or a shell string.
   * `vol-transition.yml`: on push to `vol/ledger`. Runs `transition.py`, `build_status.py`, then deploys
     status to Pages.
   * `vol-audit.yml`: runs the native `check42` on the audit parts, and on ringer parts at campaign
     creation.
   * `vol-build-wasm.yml`: runs `wasm/build.sh` on a tag and publishes `dist/` with its SHA256SUMS.
5. `volunteer/README.md`: how the pieces fit, and how to run the tests and the page locally
   (`python3 -m http.server` in `volunteer/web`).

**Gate B.**
* All unittest and node tests pass.
* The mock page completes a WU in Chromium (Playwright is installed) and produces a `.vres` file that
  `validate.py` accepts.
* A tampered `.vres` file is rejected.

## 5. Integration (main session, after both gates)

* Copy `wasm/dist/` into `volunteer/web/engine/`.
* Run one real WU of N = 30 in Chromium.
* Validate it.
* Compare its canonical hashes with the native reference.

Then report to the user. Activating the workflows, creating the GitHub App and the key secret, and
deploying to Pages are the user's decisions.
