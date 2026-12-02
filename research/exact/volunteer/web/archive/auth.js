// "Sign in with GitHub" for the volunteer page (a GitHub App, web flow).  No DOM code.
//
// 1. beginSignIn sends the browser to github.com, which asks the volunteer to authorize the App.
// 2. GitHub sends the browser back to this page with ?code=...&state=...
// 3. completeSignIn checks state (it must be the value we stored, so another site cannot inject a
//    code), sends the code to the sign-in worker (auth-worker/worker.js), and stores the token.
// The token can only do what the App may do (Issues on this repository), as the volunteer.
// It expires after 8 hours; getToken renews it through the worker with the refresh token.
//
// auth.json (next to index.html): {"client_id": "...", "token_url": "https://....workers.dev"}.
// While either is empty, sign-in is not offered and the page uses the download flow.

const API = 'https://api.github.com';

export async function loadAuthConfig(base) {
  try {
    const r = await fetch(new URL('auth.json', base).href, { cache: 'no-cache' });
    if (!r.ok) return null;
    const c = await r.json();
    return c && c.client_id && c.token_url ? { clientId: String(c.client_id), tokenUrl: String(c.token_url).replace(/\/$/, '') } : null;
  } catch {
    return null;
  }
}

function pageUrl() {
  return location.origin + location.pathname;
}

function randomHex(n) {
  return Array.from(crypto.getRandomValues(new Uint8Array(n)), b => b.toString(16).padStart(2, '0')).join('');
}

export async function beginSignIn(cfg, store) {
  const state = randomHex(16);
  await store.setMeta('oauth-state', state);
  const q = new URLSearchParams({ client_id: cfg.clientId, redirect_uri: pageUrl(), state });
  location.assign(`https://github.com/login/oauth/authorize?${q}`);
}

async function callWorker(cfg, path, body) {
  const r = await fetch(cfg.tokenUrl + path, {
    method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body),
  });
  const d = await r.json().catch(() => ({}));
  if (!r.ok || !d.access_token) throw new Error(d.error_description || d.error || `sign-in service: HTTP ${r.status}`);
  return d;
}

function record(d, login) {
  const now = Date.now();
  return {
    access_token: d.access_token,
    expires_at: d.expires_in ? now + d.expires_in * 1000 : now + 8 * 3600 * 1000,
    refresh_token: d.refresh_token || null,
    refresh_expires_at: d.refresh_token_expires_in ? now + d.refresh_token_expires_in * 1000 : null,
    login,
  };
}

/**
 * If the page was opened by GitHub's redirect, finish the sign-in.  Returns the stored auth
 * ({login, ...}) or null.  Throws with a readable message when the sign-in fails.
 */
export async function completeSignIn(cfg, store) {
  const q = new URLSearchParams(location.search);
  const code = q.get('code');
  const state = q.get('state');
  if (!code) return null;
  history.replaceState(null, '', pageUrl() + location.hash);   // the code is single-use; hide it
  const expected = await store.getMeta('oauth-state');
  await store.setMeta('oauth-state', null);
  if (!state || state !== expected) throw new Error('the sign-in answer did not match this browser; please try again');
  const d = await callWorker(cfg, '/token', { code });
  const u = await fetch(`${API}/user`, { headers: { Authorization: `Bearer ${d.access_token}`, Accept: 'application/vnd.github+json' } });
  if (!u.ok) throw new Error(`GitHub did not accept the new sign-in (HTTP ${u.status})`);
  const auth = record(d, (await u.json()).login);
  await store.setMeta('auth', auth);
  return auth;
}

export async function currentAuth(store) {
  const a = await store.getMeta('auth');
  return a && a.access_token ? a : null;
}

export async function signOut(store) {
  await store.setMeta('auth', null);
}

/** A valid access token, renewed if it expires within 5 minutes; null when signed out or expired. */
export async function getToken(cfg, store) {
  const a = await currentAuth(store);
  if (!a) return null;
  if (a.expires_at - Date.now() > 5 * 60 * 1000) return a.access_token;
  if (!a.refresh_token || (a.refresh_expires_at && a.refresh_expires_at < Date.now())) {
    await signOut(store);
    return null;
  }
  try {
    const d = await callWorker(cfg, '/refresh', { refresh_token: a.refresh_token });
    const fresh = record(d, a.login);
    await store.setMeta('auth', fresh);
    return fresh.access_token;
  } catch {
    await signOut(store);
    return null;
  }
}
