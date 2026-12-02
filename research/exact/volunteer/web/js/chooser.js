// Choose the next work unit (spec 4.3).  Pure: all randomness comes from `rand`.

/**
 * status: the public view (2.4) with need0 = [wu, ...] and need1 = [[wu, account], ...].
 * Rules:
 *  1. If need0 is non-empty, pick only from need0.
 *  2. Only when need0 is empty, pick from need1 entries of other accounts.
 *  3. Otherwise return null.
 * A WU named in need1 for `account` is never returned, and nothing outside [0, nWus) is returned.
 */
export function chooseWu(status, account, nWus, rand = Math.random) {
  const me = String(account || '').toLowerCase();
  const inRange = wu => Number.isInteger(wu) && wu >= 0 && wu < nWus;
  const rawNeed0 = status?.need0 || [];
  const need0 = rawNeed0.filter(inRange);
  const need1 = (status?.need1 || []).filter(e => inRange(e[0]) && String(e[1]).toLowerCase() !== me);
  const pick = list => list[Math.floor(rand() * list.length)];
  if (rawNeed0.length) return need0.length ? pick(need0) : null;
  return need1.length ? pick(need1.map(e => e[0])) : null;
}
