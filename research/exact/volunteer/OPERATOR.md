# PanDMONium: hand-off to the operator

This file is the operator's checklist. It says what to do, in what order, and what to check after each
step. The detailed instructions for each step are in `controller/SETUP.md`; the design is in
`spec/FORKS.md`. Nothing here is deployed yet.

**What PanDMONium is.** Volunteers fork the repository and install a GitHub App. A controller (a
Cloudflare Worker) starts our search workflow `vol-run.yml` in their forks. Each run computes some parts
of an exhaustive search, GitHub signs the result, and `vol-collect.yml` in our repository checks the
signature and records the result in a ledger on the branch `vol/ledger`. The public page `/compute/`
shows it live.

## 0. Access you need from the owner

| What | Why |
|---|---|
| Admin on the GitHub repository `srinjoysom11/-K-NOT_THEORY` | repository settings, workflows, the App |
| The GitHub account that will own the App (the repository owner's) | creating the App |
| A Cloudflare account (free plan) | Worker, D1 database, Access login |
| Your e-mail on the panel's allow-list | logging in to `/admin` |

Secrets (the App key, the webhook secret, the collector token) are typed only into the GitHub and
Cloudflare dashboards. Never put them in the repository, in an issue, or in a chat.

## 1. One-time setup (about an hour)

Do the steps in this order. Section numbers refer to `controller/SETUP.md`.

| # | Step | SETUP.md | Check that it worked |
|---|---|---|---|
| 1 | Create the GitHub App **PanDMONium** (or **PanDMONium Runner** if the name is taken). Write down the App ID and the slug, and download the private key. | 1 | The App page shows the App ID. |
| 2 | Install the App on our repository only. | 2 | The App's "Install App" page lists the repository. |
| 3 | Create the D1 database `pandmonium` and run `controller/schema.sql` in its console. | 3.1 | The console lists the tables. |
| 4 | Create the Worker `pandmonium-controller`, paste `controller/dist/pandmonium-worker.mjs`, deploy. Note its URL. | 3.2 | Opening `<Worker URL>/status` returns JSON. |
| 5 | Put `<Worker URL>/webhook` into the App's webhook URL. | 1 | |
| 6 | Bind the database as `DB`; add the variables `REPO`, `APP_ID`, `CONTROLLER_URL`, `CAMPAIGN_URL`, `STATUS_URL` and the secrets `APP_PRIVATE_KEY`, `WEBHOOK_SECRET`, `COLLECTOR_TOKEN`. | 3.3, 3.4 | |
| 7 | Add the cron trigger `*/5 * * * *` to the Worker. | 3.5 | |
| 8 | In the repository settings: variables `VOL_APP_ID`, `VOL_CONTROLLER_URL`; secrets `VOL_APP_KEY`, `VOL_CONTROLLER_TOKEN` (= `COLLECTOR_TOKEN`). | 4 | |
| 9 | Lock `/admin` with Cloudflare Access (path rule `admin` only), then set `ACCESS_TEAM`, `ACCESS_AUD`, `ADMIN_EMAILS` on the Worker. | 6 | `/admin` asks for a login; `/status` does not. **Not tried yet:** whether Access accepts a path rule on a `workers.dev` host. If it does not, stop and tell the owner. |
| 10 | Open `/admin`. Read the **Setup check** at the top and fix every red line it shows. | 6 | The summary reads "Everything is set up" (lines marked "?" cannot be checked from the Worker). |
| 11 | In `web/js/config.js`: check `CONTROLLER_URL` (the current value is a guess); set `APP_SLUG` to `pandmonium-runner` if the App took that name. Commit to `main`. | 8 | The page `/compute/` shows "Forks on course" with live numbers. |
| 12 | Optional: the secret `ALERT_WEBHOOK` (a Discord or Slack webhook URL) for alerts. | 6 | |

## 2. Before the first real work

| # | Step | Where | Check |
|---|---|---|---|
| 1 | Run the workflow **vol-build** (Actions tab) with the campaign's `source_commit`. It builds the search program `check42` once and prints a `check42` block (url, sha256). | Actions | The run's summary shows the block. |
| 2 | On the panel, section "Campaign files": **Pin check42** with that url and sha256, then **Move min_commit to main**. | `/admin` | The Setup check's campaign line turns green. Each button starts the workflow `vol-campaign`; it takes about a minute. |
| 3 | **Make the dry-run campaign** (`DRYRUN-N24`), and pin check42 for it too (same binary if the source commit is the same). | `/admin` | |
| 4 | Test with a second GitHub account: fork, enable Actions in the fork, install the App on the fork only. | GitHub | Within a minute the fork appears under **Forks** on the panel. |
| 5 | On the panel: **Check** on that fork, then **Dry run** on it. | `/admin` | The assignment goes `dispatched`, `running`, `collecting`, `done`; `vol-collect` runs in our Actions tab; the page shows the run on the course and then in the classification. |
| 6 | Open the real campaign on the panel (**Open**) and let the scheduler run. | `/admin` | Work units start turning "recorded" on the page. |

If a run fails, read in this order: the panel's **Log**, the run in the fork's Actions tab, the
`vol-collect` run in our Actions tab, and the App's webhook deliveries (App page, Advanced).

## 3. Routine operation

| When | What to do |
|---|---|
| Daily | Open the panel. Look at the Setup check, the **Log**, and the **Forks** table (a fork with many failed or expired runs stands out). |
| A fork keeps failing | **Check** it. Most often Actions are off in the fork or the fork is out of date; the page tells its owner what to do. **Suspend** it if it keeps failing. |
| A result is refused (alert, or a "refused" line in the Log) | Do not override it. Note the run link and tell the owner. A refusal means the signature, the workflow commit or the program hash was not the expected one. |
| `vol-run.yml` changes on `main` | Press **Move min_commit to main** on the panel. Forks that are older are held until their owners sync; the page tells them. |
| The search program (`check42`) changes | Run **vol-build** again with the new commit and **Pin check42** again. Work done with the old program is refused for the new commit. |
| A new campaign (a new length N) | Panel, **New campaign**. Then vol-build and Pin check42 for it. Only campaigns with a runner block can be chosen in the Scheduler. |
| To stop everything at once | Panel, Scheduler, **Paused**. Runs already started finish and are still collected. |
| After a controller code change | Run `node controller/bundle.mjs`, paste the new `dist/pandmonium-worker.mjs` into the Worker, deploy. If the change note says so, run `schema.sql` again (it only adds tables). |

Limits to keep in mind: the GitHub account runs about 20 jobs at a time; a job that waits 24 hours is
cancelled by GitHub; a job may run at most 6 hours.

## 4. What is not done yet (do not try to fix these yourself)

- **Campaigns for n = 44, 46, 48.** They need new targets in `research/exact/lean44/L42/Targets.lean`
  (knots with L = 46, 48, 50) and part counts for those lengths. The owner is preparing them.
- **Several campaigns at once.** The scheduler gives out work from one chosen campaign at a time.
- **A faster search program.** A Rust version of the search is being written and benchmarked. Until it is
  adopted, the campaigns use the current program.
- **Not yet tried on real GitHub runs:** the artifact name filter and the sparse checkouts in the
  workflows, and the Cloudflare Access path rule (step 9 above).

## 5. Who to tell

Report problems to the owner (the repository owner, through GitHub issues on the repository). Include
the panel's Log lines and the run links. Never paste a secret, a private key or a token.
