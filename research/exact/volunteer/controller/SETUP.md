# Setting up the PanDMONium controller (the owner does this once)

Every step can be done from a phone. The whole system is described in `../spec/FORKS.md`.

What you will have at the end:

- A GitHub App called **PanDMONium**. Volunteers install it on their fork. It lets the controller
  start our workflow in that fork and read the result.
- A Cloudflare Worker `pandmonium-controller` with a D1 database `pandmonium`. It hands out work and
  shows live progress.
- Three settings in this repository, so that `vol-collect.yml` can read a fork's result and tell the
  controller the outcome.
- A control panel at `<Worker URL>/admin`, behind a Cloudflare login. It checks every step of this
  file and shows a green tick or a red cross with the fix (step 6). It is also where you pause the
  scheduler, set its interval, choose the campaign (and so N), and send work to a fork by hand.

Order: do steps 1 to 4, then step 6 (the panel), then open the panel. From then on the panel tells
you what is still missing. Step 5 can be done at any time before the first fork.

Nothing secret goes into the repository. Secrets are typed into the GitHub and Cloudflare dashboards.

## 1. Create the GitHub App

On the account that owns the repository: Settings, Developer settings, GitHub Apps, **New GitHub App**.

GitHub App names are unique on all of GitHub. If **PanDMONium** is taken, use **PanDMONium Runner**.
The App's "slug" is the name in lower case, so it is `pandmonium` or `pandmonium-runner`. Write the
slug down. The page needs it (step 8).

| Field | Value |
|---|---|
| GitHub App name | `PanDMONium` (or `PanDMONium Runner`) |
| Homepage URL | `https://srinjoysom11.github.io/-K-NOT_THEORY/compute/` |
| Callback URL | leave empty |
| Setup URL | `https://srinjoysom11.github.io/-K-NOT_THEORY/compute/?installed=1`, and tick **Redirect on update**. After installing, the volunteer lands on the page, which thanks them and shows their fork joining. |
| Request user authorization (OAuth) during installation | unticked |
| Webhook, Active | ticked |
| Webhook URL | the Worker URL from step 3, followed by `/webhook` |
| Webhook secret | a long random string. Write it down for step 3. |
| Repository permissions | **Actions: Read and write**. **Metadata: Read-only**. Nothing else. |
| Subscribe to events | **Workflow run**, **Workflow job** |
| Where can this App be installed | **Any account** |

Why these permissions: Actions write lets the controller start `vol-run.yml` in a fork and cancel a
run that is too late. Actions read lets `vol-collect.yml` download the result. Metadata read is
required by GitHub. The App cannot read or change any code.

After you press Create:

1. Note the **App ID** (a number at the top of the App page).
2. Under "Private keys" press **Generate a private key**. A `.pem` file downloads.
3. The key file GitHub gives is in PKCS#1 format ("BEGIN RSA PRIVATE KEY"). The Worker accepts both
   that and PKCS#8 ("BEGIN PRIVATE KEY"). Choose one of two ways.
   - With a terminal, convert it:
     `openssl pkcs8 -topk8 -nocrypt -in key.pem -out key8.pem`
     and use the contents of `key8.pem` in step 3.
   - Without a terminal: open the `.pem` file in any text editor and paste its whole contents into
     the `APP_PRIVATE_KEY` secret in step 3. The Worker converts it itself.
   Do not use an online converter. It would see your private key.

## 2. Install the App on our repository

On the App page: **Install App**, choose `srinjoysom11/-K-NOT_THEORY`, select **Only select
repositories**, and pick that one repository. The controller uses this installation to start
`vol-collect.yml` here. Do not install it on other repositories.

## 3. Cloudflare: database and Worker

1. Cloudflare dashboard, Storage and databases, D1, **Create database**. Name: `pandmonium`.
   Open it, go to the Console tab, paste the whole of `schema.sql` and run it.
2. Workers and Pages, **Create**, Worker. Name: `pandmonium-controller`. Deploy the template, then
   Edit code, replace the code with the contents of **`dist/pandmonium-worker.mjs`** and deploy.
   That file is `worker.mjs`, `admin.mjs` and `admin_page.mjs` joined into one, so the dashboard
   editor needs a single file. After any change to those three, run `node bundle.mjs` and paste the
   new file. (With `wrangler deploy` from this folder you can skip the bundle: wrangler joins them.) Note the URL it gets,
   for example `https://pandmonium-controller.YOURNAME.workers.dev`.
   Go back to step 1 and put this URL, plus `/webhook`, in the App's webhook URL if you have not yet.
3. Worker, Settings, Bindings, **Add**, D1 database. Variable name `DB`, database `pandmonium`.
4. Worker, Settings, Variables and Secrets. Add these as **plain text variables**:

   | Name | Value |
   |---|---|
   | `REPO` | `srinjoysom11/-K-NOT_THEORY` |
   | `APP_ID` | the App ID from step 1 |
   | `CONTROLLER_URL` | the Worker URL, without a final `/` |
   | `CAMPAIGN_URL` | the raw URL of `campaign.json` on the `vol/ledger` branch (see `wrangler.toml`) |
   | `STATUS_URL` | the raw URL of the campaign's `status.json` on the `vol/ledger` branch (see `wrangler.toml`) |

   and these as **Secrets**:

   | Name | Value |
   |---|---|
   | `APP_PRIVATE_KEY` | the whole contents of `key8.pem` (or of the original `.pem`), including the BEGIN and END lines |
   | `WEBHOOK_SECRET` | the webhook secret from step 1 |
   | `COLLECTOR_TOKEN` | a new long random string. You use the same string in step 4. |

5. Worker, Settings, Trigger Events, **Add Cron Trigger**: `*/5 * * * *` (every 5 minutes).
   This is only a clock tick. The scheduler runs at the interval set on the panel (5 minutes until
   you change it), so you change the pace on the panel and never here.

If you use the command line instead, `wrangler.toml` holds the plain values, and
`wrangler secret put APP_PRIVATE_KEY` (and the other two) stores the secrets.

## 4. Repository settings

Repository, Settings, Secrets and variables, Actions.

| Kind | Name | Value |
|---|---|---|
| Variable | `VOL_APP_ID` | the App ID from step 1 |
| Variable | `VOL_CONTROLLER_URL` | the Worker URL, without a final `/` |
| Secret | `VOL_APP_KEY` | the private key (the contents of the `.pem`; either format works here) |
| Secret | `VOL_CONTROLLER_TOKEN` | the same string as `COLLECTOR_TOKEN` in step 3 |

`vol-collect.yml` also uses the secret `VOL_SECRET` that the audit workflow already uses.

## 5. Add the runner block to the campaign

**From the panel (easiest).** Section "Campaign files" of the panel starts the workflow `vol-campaign` in
our repository, which edits the campaign file on `vol/ledger`, checks it, writes its `status.json` and
pushes. The buttons:
- **Move min_commit to main**: sets `min_commit` to the current commit of `main`;
- **Pin check42**: paste the `url` and `sha256` that vol-build printed;
- **Open** and **Close**: whether the scheduler may give out the campaign's work;
- **New campaign**: id, N, P, work-unit size and work units per assignment; `source_commit` and
  `min_commit` are the current `main`. The targets come from `L42/Targets.lean`;
- **Make the dry-run campaign**: makes `DRYRUN-N24` (see "Dry run" below).
Each takes a minute; the log shows the dispatch, and the Actions tab of our repository shows the run.

**By hand.** On the `vol/ledger` branch, edit `research/exact/volunteer/campaigns/<campaign>/campaign.json` and
add:

```json
"runner": {
  "source_commit": "<the 40-digit hash of the current main>",
  "min_commit": "<the 40-digit hash of the commit that holds the final vol-run.yml>",
  "max_jobs": 20,
  "assignment_wus": 8,
  "deadline_hours": 6,
  "check42": { "url": "<from vol-build>", "sha256": "<from vol-build>" }
}
```

**First build `check42` once.** Run the workflow **vol-build** in our repository (Actions, vol-build,
Run workflow) with the same `source_commit`. It takes 5 to 10 minutes. Its summary page prints the
`check42` block; paste it into the runner block. Then the forks download this binary instead of
building it, and results made with any other binary are refused. If you leave the block out, each fork
builds `check42` itself, which is slower but works. After a new `source_commit`, run vol-build again
and replace the block.

`"parts_per_job"` (optional, default 4) is how many parts run side by side in one job. Leave it at 4:
a hosted runner has 4 cores.

`source_commit` is the commit of `main` that `check42` is built from. A result built from any other
commit is refused. The commit must contain the `check42` that was audited. If you later change it,
work that was done for the old commit is refused.

`min_commit` is the oldest version of `vol-run.yml` that you still trust. `vol-collect` accepts a run
only if the fork's workflow commit is between `min_commit` and `main`. Without this, a volunteer
could pin the fork to an early version of the workflow that had a bug. Set it to the commit that
adds the final `vol-run.yml`. After any later fix to `vol-run.yml`, move it forward to the fix.

Campaigns for prime targets use the plane test (`"P": 1`). Composite targets (names with `#`) must
keep `"P": 0`, so they are a separate campaign. The campaign loader refuses the mix.

## 6. The control panel: lock it, then open it

The panel is served by the Worker at `/admin`. It is locked with **Cloudflare Access**, Cloudflare's
login service (free for up to 50 users). Why this instead of a username and password of our own: no
password is stored anywhere in our code or database, the login is a one-time code sent to your e-mail
(or your GitHub login), and Cloudflare handles the login page, its rate limits and its sessions. The
Worker also checks Access's signed token itself, so if the Access rule is ever removed, the panel
refuses everyone instead of opening.

1. Cloudflare dashboard, **Zero Trust**. The first time, it asks for a team name; pick any (for
   example `pandmonium`). Your team domain is then `<team>.cloudflareaccess.com`. The free plan is
   enough; it may ask for a card but does not charge.
2. Zero Trust, Access, Applications, **Add an application**, **Self-hosted**.
   - Application name: `PanDMONium control`.
   - Domain: the Worker's host (`pandmonium-controller.YOURNAME.workers.dev`), **Path: `admin`**.
     The path matters. Only `/admin` is locked; `/webhook`, `/status`, `/progress` and `/collected`
     must stay open, because GitHub and the volunteers' runs call them.
   - Policy: name `operators`, action **Allow**, include **Emails**, and list your e-mail (and the
     professor's, if wanted).
   - Login methods: **One-time PIN** is on by default. GitHub login can be added under Zero Trust,
     Settings, Authentication.
   - Save. Open the application again and copy its **Application Audience (AUD) Tag**.
3. Worker, Settings, Variables and Secrets, add three plain text variables:

   | Name | Value |
   |---|---|
   | `ACCESS_TEAM` | the team name only, e.g. `pandmonium` (not the full domain) |
   | `ACCESS_AUD` | the AUD tag from 2 |
   | `ADMIN_EMAILS` | the same e-mails as the policy, separated by commas |

   Until all three are set, `/admin` answers "The control panel is off".

   Optional, for alerts: add a **Secret** `ALERT_WEBHOOK` holding a Discord or Slack incoming-webhook
   URL (Discord: channel settings, Integrations, Webhooks, New Webhook, Copy Webhook URL; Slack: an
   app with Incoming Webhooks). The controller then posts there when a result is refused, a fork is
   paused or needs a sync, an assignment expires, the scheduler hits an error, or the campaign is
   finished. At most one message per kind every 15 minutes; the next one says how many were held
   back. The panel's **Send a test alert** button checks it.
4. Check the lock: in a private browser window open `<Worker URL>/admin`. You should get the
   Cloudflare login page; after the e-mail code, the panel. Then open `<Worker URL>/status` in the
   same private window: it must show JSON without a login. If it asks for a login, the Access path is
   wrong (step 2) and GitHub cannot reach the Worker either.

### What the panel shows

**Setup check**, at the top, runs as soon as the page opens. One line per item, with the step of this
file it belongs to, a mark, what it found, and the fix:

| Mark | Meaning |
|---|---|
| ✓ | checked and right |
| ✗ | checked and wrong. The line says what to change and where. |
| ? | cannot be checked from the Worker (for example repository secrets cannot be read back) |

It checks: the Worker's secrets and variables; that `CONTROLLER_URL` is the Worker itself; the
database tables; that the App key signs in as the App (and the App's name); the App's permissions and
events; the App's webhook URL, content type and secret; **the last webhook delivery and the status
code the Worker gave it** (a 401 means the two webhook secrets differ); that the App is installed on
our repository; that `vol-collect.yml` is on `main` and enabled; the repository variables (if the
App may read them); the campaign and its `runner` block; the status file; when the scheduler last ran;
and how many forks have joined. Press **Check again** after each fix. When the summary reads
"Everything is set up", the controller side is done.

**Scheduler**: the campaign (a list of the campaigns on `vol/ledger`, with N, P and M of each), the
interval in minutes, the work units per assignment and the deadline (empty means the campaign's own
value), and Paused. **Run the scheduler now** runs one pass at once, also while paused.

How N is chosen: each campaign has one N (and its P, targets and engine), fixed when the campaign is
made, because results for different N are different searches. To run another N, make a campaign for
it on `vol/ledger` (with `python3 -m volunteer.cli campaign-new --id N38 --N 38 ...`, plus its
`runner` block), then pick it in the list. Only campaigns with a runner block can be picked.

**Send work to one fork**: dispatches `vol-run.yml` in that fork now, with the next open work units,
or with the ones you type (only open, unassigned ones are sent). It ignores the fork's daily budget,
but a fork still runs one assignment at a time.

**Campaign**: work units accepted and open, how many were accepted in the last 24 hours, and the
estimated time to finish at that pace.

**Forks**: each fork's state, runs today, and its record over 7 days (done, failed, expired, and the
mean minutes a run takes), so an unreliable fork stands out. **Check** reads the fork through the App and says whether
it is a public fork and whether its `vol-run.yml` is enabled (Actions off in a fork is the usual
problem). **Pause**, **Resume**, **Suspend** (no work until resumed) and **Budget** (runs a day).

**Assignments**: **Cancel** cancels the run in the fork and returns its work units. **Collect again**
starts `vol-collect.yml` for that run once more (for example after fixing a repository secret).

**Out-of-date forks.** When `vol-run.yml` changes and you move `min_commit` forward, forks that have
not synced would run a workflow that `vol-collect` refuses. Before giving a fork work, the scheduler
compares the fork with `min_commit`. A fork that is older gets state `needs_sync` and no work; its
owner sees "press Sync fork" on the page (in "Your fork", under step 02). The scheduler checks it again
at every pass and makes it active as soon as it is synced. A fork whose Actions are off is shown to
its owner the same way, with a link to its Actions page.

**Dry run**: sends work unit 0 of the campaign `DRYRUN-N24` (N = 24, one part, about one minute of
compute) to the fork you type, through the normal path: dispatch, run, attestation, vol-collect, ledger.
Use it after setting up, for a new fork, or after a change to a workflow. Make the campaign once with
**Make the dry-run campaign**, and pin its check42 like any other campaign. It ignores whether the work
unit is done already, and does not touch the main campaign.

**Forks with commits of their own** are held as `needs_sync` too: their owner is told to press "Sync
fork", then "Discard commits". **A fork whose owner disabled vol-run** (the volunteer's pause) shows as
`owner_paused`; it gets no work and comes back by itself when the owner enables the workflow again.

**Webhook deliveries**: what GitHub sent the Worker, with the status code. A failed one can be sent
again with **Send again**.

**Log**: the controller's events, newest first. Every action on the panel is logged with the
operator's e-mail.

## 7. Test with your own fork

1. Fork the repository with a second GitHub account (or ask a friend). Enable Actions in the fork.
2. Install the App on that fork only. Within seconds the fork appears under **Forks** on the panel,
   and the setup check's "Last webhook delivery" turns ✓.
3. On the panel, press **Check** on the fork, then **Send work to one fork** (or wait for the
   scheduler). The assignment appears with state `dispatched`, then `running`.
4. Open `https://srinjoysom11.github.io/-K-NOT_THEORY/compute/`. The fork should show on the live
   board, with squares that turn from grey to running to done.
5. When the run ends, `vol-collect` starts in our Actions tab. After it finishes, the leaderboard
   shows the fork's owner.

If nothing happens: Worker, Logs shows errors (never tokens). The App page, Advanced, shows each
webhook delivery and the Worker's answer.

## 8. The page

The page builds the install link from one constant, `APP_SLUG`, in `web/js/config.js`. It is
`pandmonium`. If you had to use the fallback name, change that constant to `pandmonium-runner` and
publish. Nothing else on the page mentions the App's slug. The page also needs the Worker's URL in
`CONTROLLER_URL`, in the same file.

**Badge.** A volunteer can show `<Worker URL>/badge/<github user>.svg` in their profile: it gives the work
units recorded for them in the current campaign. The page's "Your fork" offers the Markdown. Nothing to set up.
