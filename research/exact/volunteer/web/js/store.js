// IndexedDB storage (spec 4.2).  The only module that touches IndexedDB.
// Database knot-volunteer, version 1.  Stores: parts (keyPath [campaign, wu, R]) and meta (keyPath k).

const DB_NAME = 'knot-volunteer';
const DB_VERSION = 1;

function req(r) {
  return new Promise((resolve, reject) => {
    r.onsuccess = () => resolve(r.result);
    r.onerror = () => reject(r.error);
  });
}

function txDone(tx) {
  return new Promise((resolve, reject) => {
    tx.oncomplete = () => resolve();
    tx.onerror = () => reject(tx.error);
    tx.onabort = () => reject(tx.error || new Error('transaction aborted'));
  });
}

export async function openStore() {
  const db = await new Promise((resolve, reject) => {
    const r = indexedDB.open(DB_NAME, DB_VERSION);
    r.onupgradeneeded = () => {
      const d = r.result;
      d.createObjectStore('parts', { keyPath: ['campaign', 'wu', 'R'] });
      d.createObjectStore('meta', { keyPath: 'k' });
    };
    r.onsuccess = () => resolve(r.result);
    r.onerror = () => reject(r.error);
    r.onblocked = () => reject(new Error('database blocked'));
  });

  return {
    /** part = {N, R, P, exit, stdout, stderr}; the key fields are added here. */
    async putPart(campaign, wu, part) {
      const tx = db.transaction('parts', 'readwrite');
      tx.objectStore('parts').put({ campaign, wu, R: part.R, N: part.N, P: part.P,
        exit: part.exit, stdout: part.stdout, stderr: part.stderr });
      await txDone(tx);
    },

    /** Parts of one WU, sorted by R, as {N, R, P, exit, stdout, stderr}. */
    async getParts(campaign, wu) {
      const tx = db.transaction('parts', 'readonly');
      const rows = await req(tx.objectStore('parts').getAll(
        IDBKeyRange.bound([campaign, wu, -Infinity], [campaign, wu, Infinity])));
      await txDone(tx);
      return rows
        .map(r => ({ N: r.N, R: r.R, P: r.P, exit: r.exit, stdout: r.stdout, stderr: r.stderr }))
        .sort((a, b) => a.R - b.R);
    },

    async clearWu(campaign, wu) {
      const tx = db.transaction('parts', 'readwrite');
      tx.objectStore('parts').delete(IDBKeyRange.bound([campaign, wu, -Infinity], [campaign, wu, Infinity]));
      await txDone(tx);
    },

    async getMeta(k) {
      const tx = db.transaction('meta', 'readonly');
      const row = await req(tx.objectStore('meta').get(k));
      await txDone(tx);
      return row === undefined ? undefined : row.v;
    },

    async setMeta(k, v) {
      const tx = db.transaction('meta', 'readwrite');
      tx.objectStore('meta').put({ k, v });
      await txDone(tx);
    },
  };
}
