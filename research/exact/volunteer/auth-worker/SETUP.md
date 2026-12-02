# Setting up "Sign in with GitHub" for the compute page

With sign-in, the page sends every finished part to GitHub by itself, in the volunteer's name. Without
it, the volunteer downloads a result file and attaches it to an issue by hand. The page offers
sign-in only when `web/auth.json` is filled in, so nothing breaks before the setup below is done.

Two pieces are needed. Both are free.

- **A GitHub App.** It defines what the volunteer's token may do: read and write Issues, on this
  repository only. That is all the page needs. An OAuth App was not used because its smallest
  scope that can open issues (`public_repo`) can write to every public repository of the volunteer.
- **A Cloudflare Worker** (`worker.js` in this folder, about 60 lines). When a volunteer signs in,
  GitHub sends the page a one-time code. Turning that code into a token needs the App's client
  secret, which cannot be put in a public page, and GitHub's token endpoint refuses calls from
  browsers. The worker makes that one call (and the renewal of a token every 8 hours) and stores
  nothing. The Workers free plan allows 100,000 requests a day; the page makes one request per
  sign-in and one per renewal.

## 1. Create the GitHub App (about 5 minutes)

On the account that owns the repository (srinjoysom11): Settings, Developer settings, GitHub Apps,
**New GitHub App**.

| Field | Value |
|---|---|
| GitHub App name | any free name, e.g. `Knot search volunteer` (volunteers see it when they sign in) |
| Homepage URL | `https://srinjoysom11.github.io/-K-NOT_THEORY/compute/` |
| Callback URL | `https://srinjoysom11.github.io/-K-NOT_THEORY/compute/` (exactly this, with the final `/`) |
| Expire user authorization tokens | leave ticked |
| Request user authorization (OAuth) during installation | leave unticked |
| Enable Device Flow | leave unticked |
| Webhook, Active | **untick** (the App needs no webhook) |
| Repository permissions, Issues | **Read and write** (leave every other permission at No access) |
| Where can this GitHub App be installed? | Only on this account |

Press **Create GitHub App**. On the App's page:

1. Copy the **Client ID** (it starts with `Iv`). It is not secret.
2. Press **Generate a new client secret** and copy it. It is shown once. It goes only into the
   Cloudflare worker (step 2), never into the repository.
3. In the left menu, **Install App**, install it on srinjoysom11, **Only select repositories**,
   `-K-NOT_THEORY`.

If the App is created on another account than the repository owner's, choose "Any account" under
"Where can this GitHub App be installed?", and the owner installs it as in point 3.

## 2. Create the Cloudflare Worker (about 5 minutes)

1. Sign up at dash.cloudflare.com (free plan; no card is needed for Workers Free).
2. **Workers & Pages**, **Create**, **Create Worker**. Name it `knot-volunteer-auth`. **Deploy**.
3. **Edit code**. Replace everything with the contents of `worker.js` from this folder. **Deploy**.
4. The worker's **Settings**, **Variables and Secrets**, add:

   | Name | Type | Value |
   |---|---|---|
   | `GITHUB_CLIENT_ID` | Text | the Client ID from step 1 |
   | `GITHUB_CLIENT_SECRET` | **Secret** | the client secret from step 1 |
   | `ALLOWED_ORIGINS` | Text | `https://srinjoysom11.github.io` |

5. Copy the worker's address, e.g. `https://knot-volunteer-auth.<your-name>.workers.dev`.

## 3. Turn sign-in on

Put the two non-secret values in `research/exact/volunteer/web/auth.json` and push to `main`:

```json
{"client_id": "Iv23li...", "token_url": "https://knot-volunteer-auth.<your-name>.workers.dev"}
```

The Pages workflow republishes the page, which now shows **Sign in with GitHub**.

## How to check it

- Open the page, press **Sign in with GitHub**, approve. The page should say "Signed in as @you".
- Start. When the first part finishes, an issue titled `vol-result N36-pilot WU <n>` appears in your
  name, with one comment per finished part (each holds an encrypted part).
- The intake workflow (hourly, or run it by hand: Actions, vol-intake, Run workflow) accepts the
  batch when all its parts are there, merges it into the ledger and closes the issue.

## Security notes

- The worker never sees anything but the one-time code and the tokens it hands to the page. It keeps
  no logs or storage of its own. Cloudflare's own request logs are off unless enabled.
- The token is kept in the volunteer's browser (IndexedDB) and can only read and write Issues of
  this repository. It expires after 8 hours and is renewed through the worker. "Sign out" deletes
  it; volunteers can also revoke the App under GitHub Settings, Applications.
- `ALLOWED_ORIGINS` makes the worker refuse calls from other web pages. A code is useless without
  the App's secret, and the secret stays in Cloudflare.
- The worker's tests: `node --test research/exact/volunteer/auth-worker/worker.test.mjs`.
