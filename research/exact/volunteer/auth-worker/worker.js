// Sign-in helper for the volunteer page (a Cloudflare Worker).
//
// Why it exists: "Sign in with GitHub" ends with GitHub sending the page a one-time code. Turning the
// code into a token needs the GitHub App's client secret, which must not be in a public web page,
// and GitHub's token endpoint does not allow calls from browsers (no CORS). This worker does that
// one exchange (and the refresh of an expired token) and nothing else. It stores nothing.
//
//   POST /token    {"code": "..."}           -> {access_token, expires_in, refresh_token, refresh_token_expires_in}
//   POST /refresh  {"refresh_token": "..."}  -> the same fields
//
// Settings (Cloudflare dashboard -> the worker -> Settings -> Variables and Secrets):
//   GITHUB_CLIENT_ID      the GitHub App's client ID (plain text)
//   GITHUB_CLIENT_SECRET  the GitHub App's client secret (type: Secret)
//   ALLOWED_ORIGINS       comma-separated page origins, e.g. https://srinjoysom11.github.io

const TOKEN_URL = 'https://github.com/login/oauth/access_token';

function reply(obj, status, cors) {
  return new Response(JSON.stringify(obj), { status, headers: { 'Content-Type': 'application/json', ...cors } });
}

export default {
  async fetch(request, env) {
    const origin = request.headers.get('Origin') || '';
    const allowed = String(env.ALLOWED_ORIGINS || '').split(',').map(s => s.trim()).filter(Boolean);
    if (!allowed.includes(origin)) return new Response('origin not allowed', { status: 403 });
    const cors = {
      'Access-Control-Allow-Origin': origin, Vary: 'Origin',
      'Access-Control-Allow-Methods': 'POST, OPTIONS', 'Access-Control-Allow-Headers': 'Content-Type',
      'Access-Control-Max-Age': '86400',
    };
    if (request.method === 'OPTIONS') return new Response(null, { status: 204, headers: cors });
    if (request.method !== 'POST') return reply({ error: 'method not allowed' }, 405, cors);

    let body;
    try { body = await request.json(); } catch { return reply({ error: 'body is not JSON' }, 400, cors); }
    const params = { client_id: env.GITHUB_CLIENT_ID, client_secret: env.GITHUB_CLIENT_SECRET };
    const path = new URL(request.url).pathname;
    if (path === '/token' && typeof body.code === 'string' && /^[A-Za-z0-9_-]{1,200}$/.test(body.code)) {
      params.code = body.code;
    } else if (path === '/refresh' && typeof body.refresh_token === 'string' && /^[A-Za-z0-9_-]{1,500}$/.test(body.refresh_token)) {
      params.grant_type = 'refresh_token';
      params.refresh_token = body.refresh_token;
    } else {
      return reply({ error: 'bad request' }, 400, cors);
    }

    const r = await fetch(TOKEN_URL, {
      method: 'POST',
      headers: { Accept: 'application/json', 'Content-Type': 'application/json', 'User-Agent': 'knot-volunteer-auth' },
      body: JSON.stringify(params),
    });
    let d;
    try { d = await r.json(); } catch { return reply({ error: 'GitHub answered with something that is not JSON' }, 502, cors); }
    if (!r.ok || d.error || !d.access_token) {
      return reply({ error: d.error || `GitHub status ${r.status}`, error_description: d.error_description || '' }, 400, cors);
    }
    return reply({
      access_token: d.access_token, expires_in: d.expires_in,
      refresh_token: d.refresh_token, refresh_token_expires_in: d.refresh_token_expires_in,
    }, 200, cors);
  },
};
