# PanDMONium: deployment steps for the operator

PanDMONium runs our knot search in volunteers' forks of this repository. You deploy three things: a
GitHub App, a Cloudflare Worker with a D1 database (the controller), and a few repository settings. Then
you build the search program once, pin it, and run one end-to-end test. About 60 to 90 minutes.

Everything in the repository is ready: the Worker code, the database schema, the workflows, and the two
campaigns on the branch `vol/ledger` (`N36-pilot`, the real one, and `DRYRUN-N24`, a one-minute test).

**Rules.**
- Secrets go only into the GitHub and Cloudflare dashboards (or `wrangler secret` / `gh secret`). Never
  commit them, paste them in an issue or chat, or use an online key converter.
- Do not edit anything on the branch `vol/ledger` by hand. The workflows write it.

**You need.**
- Admin rights on `srinjoysom11/-K-NOT_THEORY` (to install the App and set Actions secrets).
- A Cloudflare account (the free plan is enough).
- Node 18 or later (for `npx wrangler`), `openssl`, and optionally the `gh` CLI.
- A second GitHub account that you control, for the test fork in step 8.

Keep a scratch note (not in the repository) for the values below: the App ID, the App slug, the Worker
URL, `WEBHOOK_SECRET`, `COLLECTOR_TOKEN`. Make the two random strings now:

```sh
openssl rand -hex 32   # WEBHOOK_SECRET
openssl rand -hex 32   # COLLECTOR_TOKEN
openssl rand -hex 32   # VOL_SECRET (step 4; only if the repository does not have it yet)
```

---

## 1. Create the GitHub App

Create it on the account that owns the repository: GitHub, your avatar, **Settings**, **Developer
settings**, **GitHub Apps**, **New GitHub App**.

The Worker URL is not known yet. Put a placeholder in the webhook URL now (for example
`https://example.com/webhook`); you replace it in step 3.

| Field | Value |
|---|---|
| GitHub App name | `PanDMONium`. If GitHub says the name is taken, use `PanDMONium Runner`. |
| Homepage URL | `https://srinjoysom11.github.io/-K-NOT_THEORY/compute/` |
| Callback URL | leave empty |
| Request user authorization (OAuth) during installation | unticked |
| Setup URL | `https://srinjoysom11.github.io/-K-NOT_THEORY/compute/?installed=1` |
| Redirect on update | ticked |
| Webhook: Active | ticked |
| Webhook URL | placeholder for now (step 3 sets `<Worker URL>/webhook`) |
| Webhook secret | `WEBHOOK_SECRET` from your note |
| Repository permissions | **Actions: Read and write**, **Metadata: Read-only**. Leave every other permission at "No access". |
| Organization and account permissions | none |
| Subscribe to events | **Workflow run** and **Workflow job** (both appear after you set the Actions permission) |
| Where can this GitHub App be installed? | **Any account** (volunteers install it on their own forks) |

Press **Create GitHub App**. Then on the App's page:
1. Copy the **App ID** (a number near the top) into your note.
2. Copy the **slug**: the last part of the App's public URL `https://github.com/apps/<slug>`. It is
   `pandmonium` or `pandmonium-runner`.
3. Scroll to **Private keys**, press **Generate a private key**. A `.pem` file downloads. Keep it on your
   machine only; you use the file itself in steps 3 and 4. It is in PKCS#1 form ("BEGIN RSA PRIVATE
   KEY"); both the Worker and the workflows accept it as it is.

## 2. Install the App on our repository

On the App's page: **Install App**, choose the account `srinjoysom11`, select **Only select
repositories**, pick `-K-NOT_THEORY`, press **Install**. (The controller uses this installation to start
`vol-collect.yml` in our repository.) Do not install it anywhere else.

## 3. Deploy the controller on Cloudflare

All commands run from `research/exact/volunteer/controller/` in a clone of the repository's `main`.

```sh
cd research/exact/volunteer/controller
npx wrangler login
npx wrangler d1 create pandmonium
```

`d1 create` prints a `database_id`. Edit `wrangler.toml` (locally; do not commit it):

| Line in `wrangler.toml` | Set it to |
|---|---|
| `database_id` | the id printed by `d1 create` |
| `APP_ID` | the App ID from step 1 (as a string) |
| `CONTROLLER_URL` | `https://pandmonium-controller.<your-subdomain>.workers.dev`. Your workers.dev subdomain is shown in the Cloudflare dashboard under **Workers & Pages**, on the right ("Subdomain"). No final `/`. |
| `REPO`, `CAMPAIGN_URL`, `STATUS_URL` | leave as they are |
| `ACCESS_TEAM`, `ACCESS_AUD`, `ADMIN_EMAILS` | leave empty for now (step 5) |

Create the tables, store the secrets, and deploy:

```sh
npx wrangler d1 execute pandmonium --remote --file schema.sql
npx wrangler secret put APP_PRIVATE_KEY < /path/to/the-app.private-key.pem
npx wrangler secret put WEBHOOK_SECRET      # paste WEBHOOK_SECRET from your note
npx wrangler secret put COLLECTOR_TOKEN     # paste COLLECTOR_TOKEN from your note
npx wrangler deploy
```

`wrangler deploy` prints the Worker URL. It must equal `CONTROLLER_URL`; if it does not, fix
`CONTROLLER_URL` in `wrangler.toml` and deploy again. The cron trigger (`*/5 * * * *`) is in
`wrangler.toml` and is set by the deploy.

Check: `curl -s <Worker URL>/status | head -c 300` prints JSON that starts with `{`.

Now go back to the App's settings page (step 1), **General**, and set **Webhook URL** to
`<Worker URL>/webhook`. Press **Save changes**.

Optional, alerts: create an incoming webhook in Discord (channel settings, **Integrations**,
**Webhooks**, **New Webhook**, **Copy Webhook URL**) or Slack, then
`npx wrangler secret put ALERT_WEBHOOK` and paste that URL. The controller posts there when a result is
refused, a fork needs action, a run expires, or the scheduler fails.

## 4. Repository settings for the workflows

Repository **Settings**, **Secrets and variables**, **Actions**.

| Tab | Name | Value |
|---|---|---|
| Variables | `VOL_APP_ID` | the App ID |
| Variables | `VOL_CONTROLLER_URL` | the Worker URL, no final `/` |
| Secrets | `VOL_APP_KEY` | the whole contents of the `.pem` file, including the BEGIN and END lines |
| Secrets | `VOL_CONTROLLER_TOKEN` | the same value as `COLLECTOR_TOKEN` |
| Secrets | `VOL_SECRET` | only if it is not in the list already: the third `openssl rand -hex 32` value. If it exists, do not change it. |

With the `gh` CLI, from the repository clone:

```sh
gh variable set VOL_APP_ID --body "<App ID>"
gh variable set VOL_CONTROLLER_URL --body "<Worker URL>"
gh secret set VOL_APP_KEY < /path/to/the-app.private-key.pem
gh secret set VOL_CONTROLLER_TOKEN --body "<COLLECTOR_TOKEN>"
gh secret list    # VOL_SECRET must be listed; if not: gh secret set VOL_SECRET --body "<hex>"
```

## 5. Lock the control panel `/admin` with Cloudflare Access

The panel is served by the same Worker at `/admin`. Only that path is locked. `/status`, `/webhook`,
`/progress`, `/collected` and `/badge/` must stay public, because GitHub, the forks' runs and the page
call them.

1. Cloudflare dashboard, **Zero Trust**. The first time, choose a team name (for example `pandmonium`)
   and the Free plan (it may ask for a card; it does not charge).
2. **Access**, **Applications**, **Add an application**, **Self-hosted**:
   - Application name: `PanDMONium control`.
   - Application domain: subdomain `pandmonium-controller`, domain `<your-subdomain>.workers.dev`,
     **Path: `admin`**.
   - Add a policy: name `operators`, action **Allow**, rule **Include**, selector **Emails**, and the
     e-mail addresses that may use the panel (yours and the repository owner's).
   - Save. Open the application again, **Overview**, and copy the **Application Audience (AUD) Tag**.
3. In `wrangler.toml` set:
   - `ACCESS_TEAM` = the team name only (e.g. `pandmonium`, not the full domain);
   - `ACCESS_AUD` = the AUD tag;
   - `ADMIN_EMAILS` = the same e-mail addresses, separated by commas.

   Then `npx wrangler deploy`.
4. Test in a private browser window:
   - `<Worker URL>/admin` must show the Cloudflare login, then (after the e-mailed code) the panel;
   - `<Worker URL>/status` must show JSON with no login.

**If the domain field does not accept the workers.dev host,** or `/status` also asks for a login, stop
here and tell the repository owner. This combination has not been tried. Do not open Access for the
whole host: GitHub's webhooks would then be refused.

On the panel, the **Setup check** at the top lists every item with a tick, a cross (with the fix), or a
question mark (items the Worker cannot read, such as repository secrets). Fix every cross before you go on.

## 6. Build the search program once and pin it

The campaign `N36-pilot` already names the commit to build from:
`14e099e8ae8ba220b2d8596e15a888cfa100d886`.

1. Repository, **Actions**, workflow **vol-build**, **Run workflow**, branch `main`, `source_commit` =
   `14e099e8ae8ba220b2d8596e15a888cfa100d886`. It takes 10 to 40 minutes (it builds a Lean program).
2. Open the finished run. Its summary shows a block like
   `"check42": { "url": "https://github.com/.../check42-14e099e8ae8b", "sha256": "..." }`.
3. On the panel, **Scheduler**: set **Campaign** to `N36-pilot`, press **Save**.
4. On the panel, **Campaign files**: paste the url into **check42 URL** and the sha256 into **sha256**,
   press **Pin check42**. This starts the workflow `vol-campaign` in our repository; it finishes in about
   a minute. Reload the panel: the Setup check's campaign line shows the pinned binary.

## 7. Point the public page at the Worker

Edit `research/exact/volunteer/web/js/config.js` on `main`:

| Constant | Value |
|---|---|
| `CONTROLLER_URL` | the Worker URL |
| `APP_SLUG` | the App slug from step 1 (`pandmonium` or `pandmonium-runner`) |

Commit and push to `main`. The Pages workflow publishes the page within a few minutes. Check: open
`https://srinjoysom11.github.io/-K-NOT_THEORY/compute/`. The top bar must not say "Controller not
reachable".

## 8. End-to-end test with a second account

1. Signed in as the second account, open `https://github.com/srinjoysom11/-K-NOT_THEORY/fork` and
   create the fork (public, default branch only).
2. In the fork, open **Actions** and press **I understand my workflows, go ahead and enable them**.
3. Open `https://github.com/apps/<slug>/installations/new`, choose the second account, **Only select
   repositories**, pick the fork, **Install**. GitHub redirects to the page with a thank-you note.
4. On the panel (as yourself): within a minute the fork appears under **Forks**. Press **Check** on it.
   It must say the fork is public and `vol-run.yml` is enabled.
5. Panel, **Send work to one fork**: choose the fork, press **Dry run**. This sends one part of the
   test campaign `DRYRUN-N24`. That campaign has no pinned binary, so the run builds the program itself
   (about 10 minutes, then about a minute of search).
6. Watch the assignment under **Assignments**: `dispatched`, `running`, `collecting`, `done`. When the
   fork's run ends, the workflow `vol-collect` runs in our repository's Actions tab, and the
   leaderboard on the page shows the second account.

If it stops somewhere, look in this order:
- the panel's **Log** (newest first);
- the run in the fork's Actions tab;
- the `vol-collect` run in our Actions tab;
- the App's **Advanced** tab (webhook deliveries; a 401 means the two webhook secrets differ).

## 9. Go live

On the panel, **Scheduler**: **Campaign** `N36-pilot`, **Every (minutes)** `5`, **Paused** `no`,
**Save**. From now on every active fork gets work at each hand-out. Uninstall the App from the test
fork if you do not want it to take real work.

Tell the repository owner:
- the Worker URL and the App slug;
- the result of the dry run (the assignment's final state and the `vol-collect` run link);
- anything that did not match this file.
