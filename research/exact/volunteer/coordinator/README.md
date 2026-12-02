# Volunteer coordinator deployment

The coordinator is an optional Cloudflare Worker backed by one SQLite Durable Object per
campaign. It makes work-unit assignment exclusive; `status.json` on the `vol/ledger` branch
continues to decide which units are open.

## Deploy

1. Install Wrangler and authenticate to the Cloudflare account that owns the Worker:

   ```sh
   npm install --global wrangler
   wrangler login
   ```

2. From this directory, set a randomly generated shared token as the Worker secret, then deploy:

   ```sh
   wrangler secret put ACTIONS_TOKEN
   wrangler deploy
   ```

   Use a high-entropy token (at least 32 URL-safe characters). Do not put its value in this
   repository. Keep the Worker URL printed by Wrangler.

3. Configure the repository's Actions settings:
   - Repository variable `VOL_COORDINATOR_URL`: the Worker URL, without a trailing slash.
   - Repository secret `VOL_COORDINATOR_TOKEN`: the same token configured as `ACTIONS_TOKEN`.
   - Optional repository variable `VOL_GOLDEN_MAX_WUS`: daily work-unit limit, from 1 to 32
     (default 4).

4. Set `DEFAULT_COORDINATOR_URL` in `web/js/config.js` to the Worker URL and publish the page.
   For a one-off test, pass `?coordinator=https%3A%2F%2F<worker-host>` in the page URL instead.
   `ALLOWED_ORIGINS` in `wrangler.toml` must include the exact published page origin.
   `SOURCE_BASE_URL` must point to the public volunteer files on `vol/ledger`.
5. To let the coordinator exclude returning contributors from their own double-check WUs, configure
   the existing GitHub sign-in worker and `web/auth.json`. Anonymous page users still receive
   pseudonyms; the ledger rejects duplicate-account results from counting toward quorum.

The `vol-golden` queue runs once in each 24-hour schedule window at 02:17 UTC;
`workflow_dispatch` can start it on demand.
Workflow concurrency is shared with `vol-audit`, so ledger commits are serialized. Actions claims
are first-pass only. A WU becomes eligible to volunteers for a second result only after every
first-pass WU is covered in the authoritative ledger status.

## Lease and visibility rules

- Claim creation, expiry cleanup and selection run in the campaign's Durable Object. A unique
  `(campaign, WU)` key prevents concurrent active leases for the same unit.
- Leases last five minutes and clients heartbeat every minute. A crash or lost client leaves no
  permanent reservation; after expiry the next claim can take the work.
- First-result (`need0`) units are always selected before second-result (`need1`) units. When any
  first-result unit remains, existing second-result leases are invalidated. Double-checks are only
  excluded for the same account when its GitHub login is verified by `api.github.com/user`.
  Anonymous users can claim either phase and appear under a pseudonym; the ledger's distinct-account
  quorum remains the final check.
- A live roster request must present the active lease ID and its secret token. The public history
  endpoint returns only completed session and Actions records. The Durable Object stores no IP
  address, hardware details, or raw GitHub access token.

## Actions golden records

The workflow builds native `check42`, claims a first-pass WU, and runs its parts. Trusted records
include the Actions run ID, the repository commit running the workflow, the input `vol/ledger`
commit, the pinned engine digest and the native executable digest. The ledger appends a trusted
part only if its canonical result is new. An identical retry is recorded as a duplicate run but
does not add another trusted part. A conflicting canonical result is preserved in
`golden-conflicts.ndjson`, leaves the existing trusted value unchanged, marks the WU disputed, and
fails the workflow.

The regular `vol-audit` workflow reports its current part/WU and status to the same coordinator.
These activity records are separate from trusted golden evidence: the audit queue remains secret
and is never returned by the coordinator.

## Focused tests

From the repository root, run:

```sh
node --test research/exact/volunteer/coordinator/worker.test.mjs
cd research/exact/volunteer/coordinator
python -m unittest test_actions_worker.py
```
