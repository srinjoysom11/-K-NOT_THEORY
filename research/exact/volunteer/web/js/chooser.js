// Choose the next work unit (spec 4.3).  Pure: all randomness comes from `rand`.

/**
 * status: the public view (2.4) with need0 = [wu, ...] and need1 = [[wu, account], ...].
 * Rules:
 *  1. With probability 0.7 (rand() < 0.7) pick uniformly from need1 entries of other accounts.
 *  2. Otherwise pick uniformly from need0.
 *  3. If need0 is empty, pick from the other-account need1 entries.
 *  4. Otherwise return null.
 * A WU named in need1 for `account` is never returned, and nothing outside [0, nWus) is returned.
 */
export function chooseWu(status, account, nWus, rand = Math.random) {
  const me = String(account || '').toLowerCase();
  const inRange = wu => Number.isInteger(wu) && wu >= 0 && wu < nWus;
  const need0 = (status?.need0 || []).filter(inRange);
  const need1 = (status?.need1 || []).filter(e => inRange(e[0]) && String(e[1]).toLowerCase() !== me);
  const need1Wus = need1.map(e => e[0]);
  const pick = list => list[Math.floor(rand() * list.length)];
  if (need1Wus.length && rand() < 0.7) return pick(need1Wus);
  if (need0.length) return pick(need0);
  if (need1Wus.length) return pick(need1Wus);
  return null;
}
