import test from 'node:test';
import assert from 'node:assert/strict';
import { DatabaseSync } from 'node:sqlite';
import { selectWorkUnit, VolunteerCoordinator } from './worker.mjs';

function makeCoordinator(env = {}) {
  const db = new DatabaseSync(':memory:');
  const sql = {
    exec(query, ...args) {
      if (/^\s*CREATE TABLE/i.test(query)) {
        db.exec(query);
        return { toArray: () => [] };
      }
      const statement = db.prepare(query);
      if (/^\s*SELECT/i.test(query)) return { toArray: () => statement.all(...args) };
      statement.run(...args);
      return { toArray: () => [] };
    },
  };
  const ctx = {
    storage: {
      sql,
      transactionSync(callback) {
        db.exec('BEGIN IMMEDIATE');
        try {
          const result = callback();
          db.exec('COMMIT');
          return result;
        } catch (error) {
          db.exec('ROLLBACK');
          throw error;
        }
      },
    },
  };
  const coordinator = new VolunteerCoordinator(ctx, env);
  coordinator.fetchSource = async () => ({
    definition: { id: 'TEST', open: true, M: 2, wu_size: 1 },
    status: { campaign: 'TEST', need0: [0, 1], need1: [], accepted: 0, n_wus: 2 },
  });
  return { coordinator, db };
}

test('need0 is a strict phase gate while any first-result work remains', () => {
  const status = { need0: [2, 4], need1: [[0, 'alice']] };
  assert.equal(selectWorkUnit(status, [], 'bob'), 2);
  assert.equal(selectWorkUnit(status, [{ wu: 2 }], 'bob'), 4);
  assert.equal(selectWorkUnit(status, [{ wu: 2 }, { wu: 4 }], 'bob'), null);
});

test('second replicas exclude the prior account and active leases', () => {
  const status = { need0: [], need1: [[0, 'Alice'], [1, 'Bob'], [2, 'Alice']] };
  assert.equal(selectWorkUnit(status, [], 'alice'), 1);
  assert.equal(selectWorkUnit(status, [{ wu: 1 }], 'alice'), null);
  assert.equal(selectWorkUnit(status, [], null, 2), 2);
  assert.equal(selectWorkUnit(status, [], 'alice', 0), null);
  assert.equal(selectWorkUnit(status, [], 'charlie', 2), 2);
});

test('an expired lease is eligible again once omitted from the active lease set', () => {
  const status = { need0: [7], need1: [] };
  assert.equal(selectWorkUnit(status, [{ wu: 7 }], null), null);
  assert.equal(selectWorkUnit(status, [], null), 7);
});

test('a requested resume can only take a WU from the currently open phase', () => {
  const status = { need0: [3], need1: [[5, 'previous']] };
  assert.equal(selectWorkUnit(status, [], 'new', 3), 3);
  assert.equal(selectWorkUnit(status, [], 'new', 5), null);
  assert.equal(selectWorkUnit({ need0: [], need1: [[5, 'previous']] }, [], 'new', 5), 5);
});

test('Actions golden runs take first-pass work only and never second replicas', () => {
  const firstPass = { need0: [8], need1: [[2, 'volunteer']] };
  assert.equal(selectWorkUnit(firstPass, [], 'github-actions[bot]', null, { firstPassOnly: true }), 8);
  assert.equal(selectWorkUnit(
    { need0: [], need1: [[2, 'volunteer']] }, [], 'github-actions[bot]', null,
    { firstPassOnly: true },
  ), null);
});

test('anonymous clients remain pseudonymous while verified identities exclude prior accounts', () => {
  const status = { need0: [], need1: [[3, 'alice']] };
  assert.equal(selectWorkUnit(status, [], null), 3);
  assert.equal(selectWorkUnit(status, [], null, 3), 3);
  assert.equal(selectWorkUnit(status, [], 'alice'), null);
  assert.equal(selectWorkUnit(status, [], 'bob'), 3);
});

test('concurrent claims cannot lease one WU twice and an expired lease can be reassigned', async () => {
  const { coordinator, db } = makeCoordinator();
  try {
    const now = Date.now();
    const actor = clientId => ({ identity: null, label: null, clientId, actions: false });
    const claims = await Promise.all([
      coordinator.claim('TEST', actor('a'.repeat(48)), { wu: 0 }, now),
      coordinator.claim('TEST', actor('b'.repeat(48)), { wu: 0 }, now),
    ]);
    const values = await Promise.all(claims.map(response => response.json()));
    assert.equal(values.filter(value => value.lease).length, 1);
    const old = values.find(value => value.lease).lease;
    const denied = await coordinator.fetch(new Request('https://coordinator/TEST/live'));
    assert.equal(denied.status, 403);
    const liveResponse = await coordinator.fetch(new Request('https://coordinator/TEST/live', {
      headers: { 'X-Compute-Lease': old.id, 'X-Compute-Token': old.token },
    }));
    const live = await liveResponse.json();
    assert.equal(live.volunteers.length, 1);
    assert.equal('client_id' in live.volunteers[0], false);
    assert.equal('identity' in live.volunteers[0], false);
    const historyResponse = await coordinator.fetch(new Request('https://coordinator/TEST/history'));
    const history = await historyResponse.json();
    assert.deepEqual(history.sessions, []);
    assert.equal('volunteers' in history, false);
    const reassigned = await coordinator.claim(
      'TEST', actor('c'.repeat(48)), { wu: 0 }, old.expires + 1,
    );
    assert.notEqual((await reassigned.json()).lease.id, old.id);
  } finally {
    db.close();
  }
});

test('Actions progress needs an active lease and completed activity is historical', async () => {
  const token = 'x'.repeat(40);
  const { coordinator, db } = makeCoordinator({ ACTIONS_TOKEN: token });
  const post = (status, total = 2) => coordinator.fetch(new Request(
    'https://coordinator/TEST/actions',
    {
      method: 'POST',
      headers: { Authorization: `Bearer ${token}`, 'Content-Type': 'application/json' },
      body: JSON.stringify({
        run_id: '12345', job: 'TEST-golden-wu-0', status, wu: 0, part: 1, total,
      }),
    },
  ));
  try {
    const running = await post('running');
    assert.equal(running.status, 200);
    const liveResponse = await coordinator.fetch(new Request('https://coordinator/TEST/live', {
      headers: { 'X-Compute-Lease': 'unknown', 'X-Compute-Token': 'x'.repeat(40) },
    }));
    assert.equal(liveResponse.status, 403);
    const completed = await post('completed');
    assert.equal(completed.status, 200);
    const historyResponse = await coordinator.fetch(new Request('https://coordinator/TEST/history'));
    const history = await historyResponse.json();
    assert.equal(history.actions.length, 1);
    assert.equal(history.actions[0].parts_total, 2);
    assert.equal(history.actions[0].status, 'completed');
  } finally {
    db.close();
  }
});
