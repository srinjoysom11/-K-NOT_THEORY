function randomId() {
  return Array.from(crypto.getRandomValues(new Uint8Array(24)), b => b.toString(16).padStart(2, '0')).join('');
}

export class Coordinator {
  constructor(base, getAccessToken = async () => null) {
    this.base = String(base).replace(/\/+$/, '');
    this.getAccessToken = getAccessToken;
    this.clientId = randomId();
  }

  url(campaign, route) {
    return `${this.base}/${encodeURIComponent(campaign)}/${route}`;
  }

  async request(campaign, route, { method = 'GET', body, lease, auth = true } = {}) {
    const headers = {};
    if (body !== undefined) headers['Content-Type'] = 'application/json';
    if (auth) {
      const token = await this.getAccessToken();
      if (token) headers.Authorization = `Bearer ${token}`;
    }
    if (lease) {
      headers['X-Compute-Lease'] = lease.id;
      headers['X-Compute-Token'] = lease.token;
    }
    const response = await fetch(this.url(campaign, route), {
      method, headers, cache: 'no-store',
      body: body === undefined ? undefined : JSON.stringify(body),
    });
    const data = await response.json().catch(() => ({}));
    if (!response.ok) throw new Error(data.error || `coordinator HTTP ${response.status}`);
    return data;
  }

  async claim(campaign, wu = null) {
    const data = await this.request(campaign, 'claim', {
      method: 'POST', body: { clientId: this.clientId, ...(wu === null ? {} : { wu }) },
    });
    return data.lease;
  }

  async resume(campaign, lease) {
    const data = await this.request(campaign, 'resume', {
      method: 'POST', auth: false,
      body: { clientId: this.clientId, leaseId: lease.id, token: lease.token },
    });
    return data.lease;
  }

  heartbeat(campaign, lease, progress = {}) {
    return this.request(campaign, 'heartbeat', {
      method: 'POST', auth: false,
      body: { clientId: this.clientId, leaseId: lease.id, token: lease.token, ...progress },
    });
  }

  complete(campaign, lease, total) {
    return this.request(campaign, 'complete', {
      method: 'POST', auth: false,
      body: { clientId: this.clientId, leaseId: lease.id, token: lease.token, total },
    });
  }

  release(campaign, lease) {
    return this.request(campaign, 'release', {
      method: 'POST', auth: false,
      body: { clientId: this.clientId, leaseId: lease.id, token: lease.token },
    });
  }

  live(campaign, lease) {
    return this.request(campaign, 'live', { lease, auth: false });
  }

  history(campaign) {
    return this.request(campaign, 'history', { auth: false });
  }
}
