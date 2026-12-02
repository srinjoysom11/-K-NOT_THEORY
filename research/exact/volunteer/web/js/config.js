// Page configuration from the query string (spec 4.1).
// Query parameters: ?campaign=URL&status=URL&engine=URL&coordinator=URL&mock=1&threads=N

export const DEFAULT_REPO = 'srinjoysom11/-K-NOT_THEORY';
export const DEFAULT_COORDINATOR_URL = '';
const RAW = `https://raw.githubusercontent.com/${DEFAULT_REPO}/vol/ledger/research/exact/volunteer`;
export const DEFAULT_CAMPAIGN_URL = `${RAW}/campaigns/N36-pilot/campaign.json`;
export const DEFAULT_STATUS_URL = `${RAW}/ledger/N36-pilot/status.json`;

/**
 * Read the configuration.  `location` is window.location (or any object with an href).
 * The engine base is resolved against the page URL here, because a module worker resolves
 * relative URLs against the worker script, not against the page.
 */
export function readConfig(location) {
  const page = new URL(location.href);
  const q = page.searchParams;
  const campaignUrl = q.get('campaign') ? new URL(q.get('campaign'), page).href : DEFAULT_CAMPAIGN_URL;
  const statusUrl = q.get('status') ? new URL(q.get('status'), page).href : DEFAULT_STATUS_URL;
  const coordinatorUrl = q.get('coordinator')
    ? new URL(q.get('coordinator'), page).href.replace(/\/$/, '')
    : DEFAULT_COORDINATOR_URL.replace(/\/$/, '');
  const engineBase = new URL(q.get('engine') || 'engine/', page).href;
  const mock = q.get('mock') === '1';
  const hw = (typeof navigator !== 'undefined' && navigator.hardwareConcurrency) || 2;
  const defaultThreads = Math.max(1, Math.floor(hw / 2));
  const parsed = parseInt(q.get('threads') || '', 10);
  const threads = Number.isFinite(parsed) && parsed >= 1 ? parsed : defaultThreads;
  return { campaignUrl, statusUrl, coordinatorUrl, engineBase, mock, repo: DEFAULT_REPO, threads };
}
