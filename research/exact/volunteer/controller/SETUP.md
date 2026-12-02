# Setting up the PanDMONium controller (the owner does this once)

Every step can be done from a phone. The whole system is described in `../spec/FORKS.md`.

What you will have at the end:

- A GitHub App called **PanDMONium**. Volunteers install it on their fork. It lets the controller
  start our workflow in that fork and read the result.
- A Cloudflare Worker `pandmonium-controller` with a D1 database `pandmonium`. It hands out work and
  shows live progress.
- Three settings in this repository, so that `vol-collect.yml` can read a fork's result and tell the
  controller the outcome.

Nothing secret goes into the repository. Secrets are typed into the GitHub and Cloudflare dashboards.

## 1. Create the GitHub App

On the account that owns the repository: Settings, Developer settings, GitHub Apps, **New GitHub App**.

GitHub App names are unique on all of GitHub. If **PanDMONium** is taken, use **PanDMONium Runner**.
The App's "slug" is the name in lower case, so it is `pandmonium` or `pandmonium-runner`. Write the
slug down. The page needs it (step 7).

| Field | Value |
|---|---|
| GitHub App name | `PanDMONium` (or `PanDMONium Runner`) |
| Homepage URL | `https://srinjoysom11.github.io/-K-NOT_THEORY/compute/` |
| Callback URL | leave empty |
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
   Edit code, replace the code with the contents of `worker.mjs` and deploy. Note the URL it gets,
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

5. Worker, Settings, Trigger Events, **Add Cron Trigger**: `*/30 * * * *` (every 30 minutes).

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

On the `vol/ledger` branch, edit `research/exact/volunteer/campaigns/<campaign>/campaign.json` and
add:

```json
"runner": {
  "source_commit": "<the 40-digit hash of the current main>",
  "min_commit": "<the 40-digit hash of the commit that holds the final vol-run.yml>",
  "max_jobs": 20,
  "assignment_wus": 3,
  "deadline_hours": 6
}
```

`source_commit` is the commit of `main` that `check42` is built from. A result built from any other
commit is refused. The commit must contain the `check42` that was audited. If you later change it,
work that was done for the old commit is refused.

`min_commit` is the oldest version of `vol-run.yml` that you still trust. `vol-collect` accepts a run
only if the fork's workflow commit is between `min_commit` and `main`. Without this, a volunteer
could pin the fork to an early version of the workflow that had a bug. Set it to the commit that
adds the final `vol-run.yml`. After any later fix to `vol-run.yml`, move it forward to the fix.

Campaigns for prime targets use the plane test (`"P": 1`). Composite targets (names with `#`) must
keep `"P": 0`, so they are a separate campaign. The campaign loader refuses the mix.

## 6. Test with your own fork

1. Fork the repository with a second GitHub account (or ask a friend). Enable Actions in the fork.
2. Install the App on that fork only.
3. In Cloudflare, Worker, Settings, Trigger Events, press **Trigger** (or wait up to 30 minutes).
4. Open `https://srinjoysom11.github.io/-K-NOT_THEORY/compute/`. The fork should show on the live
   board, with squares that turn from grey to running to done.
5. When the run ends, `vol-collect` starts in our Actions tab. After it finishes, the leaderboard
   shows the fork's owner.

If nothing happens: Worker, Logs shows errors (never tokens). The App page, Advanced, shows each
webhook delivery and the Worker's answer.

## 7. The page

The page builds the install link from one constant, `APP_SLUG`, in `web/js/config.js`. It is
`pandmonium`. If you had to use the fallback name, change that constant to `pandmonium-runner` and
publish. Nothing else on the page mentions the App's slug. The page also needs the Worker's URL in
`CONTROLLER_URL`, in the same file.
