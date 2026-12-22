#!/usr/bin/env python3
"""Plane-crossing analysis of lattice polygons (witnesses, n44, min40, min44).

Run from A=/tmp/claude-0/s/007451722107/scratchpad/hA. Read-only on the inputs.
Outputs: REPORT.md (full results), flagged_3bridge.txt (words refuting the 3-bridge rule).
"""
import gzip
import math
import os
import re
from collections import Counter, defaultdict

from database_knotinfo import link_list

A = '/tmp/claude-0/s/007451722107/scratchpad/hA'
R = '/home/user/chai314/wt-research/research/exact'
LEAN_W = os.path.join(R, 'lean44/L42/WitnessData.lean')
LEAN_T = os.path.join(R, 'lean44/L42/Targets.lean')
DATA = os.path.join(R, 'optim/data')

DIRS = {'e': (0, 1), 'w': (0, -1), 'n': (1, 1), 's': (1, -1), 'u': (2, 1), 'd': (2, -1)}
DIGIT2L = 'ewnsud'  # digit 0..5 -> letter


def dfact_pair(k):
    """(k-1)!! for even k: number of perfect pairings of k points."""
    r = 1
    for j in range(1, k, 2):
        r *= j
    return r


def analyze(word):
    """word: string of letters. Returns dict or dict with 'ok': False and a reason."""
    L = len(word)
    pos = [(0, 0, 0)]
    x = [0, 0, 0]
    eax = [0] * L
    for i, ch in enumerate(word):
        ax, sg = DIRS[ch]
        x[ax] += sg
        eax[i] = ax
        pos.append((x[0], x[1], x[2]))
    if pos[-1] != (0, 0, 0):
        return {'ok': False, 'why': 'not_closed'}
    pts = pos[:-1]
    if len(set(pts)) != L:
        return {'ok': False, 'why': 'not_self_avoiding'}
    spans = []
    mins = []
    for a in range(3):
        cs = [p[a] for p in pts]
        mins.append(min(cs))
        spans.append(max(cs) - min(cs))
    out = {'ok': True, 'L': L, 'spans': spans, 'ca': [0, 0, 0], 'maxk': [None] * 3,
           'viol': [False] * 3, 'est': [None] * 3, 'q3': [], 'odd': False, 'planes': {}}
    for a in range(3):
        mn, s = mins[a], spans[a]
        kc = [0] * s
        cnt_lo = defaultdict(int)
        cnt_hi = defaultdict(int)
        ca = 0
        for i in range(L):
            p, q = pos[i], pos[i + 1]
            lo = min(p[a], q[a])
            hi = max(p[a], q[a])
            if eax[i] == a:
                ca += 1
                kc[lo - mn] += 1
            cnt_lo[lo] += 1
            cnt_hi[hi] += 1
        out['ca'][a] = ca
        if s >= 2 and ca < 4 * s - 4:
            out['viol'][a] = True
        if s == 0:
            continue
        out['maxk'][a] = max(kc)
        if any(k % 2 for k in kc):
            out['odd'] = True
        # sweep estimate: cross-section cells of the other two axes
        b, c = [t for t in range(3) if t != a]
        cells = (spans[b] + 1) * (spans[c] + 1)
        best = 0
        planes = []
        for j in range(s):
            m = mn + j
            k = kc[j]
            left = sum(v for hv, v in cnt_hi.items() if hv <= m)
            right = sum(v for lv, v in cnt_lo.items() if lv >= m + 1)
            assert left + right + k == L, (left, right, k, L)
            planes.append((m, k, left, right))
            if k >= 2 and k % 2 == 0:
                est = math.comb(cells, k) * dfact_pair(k)
                if est > best:
                    best = est
            if k == 4:
                out['q3'].append((a, min(left, right)))
        out['est'][a] = best if best > 0 else None
        out['planes'][a] = planes
    return out


def bridge_table():
    k = link_list()
    tab = {}
    for r in k:
        try:
            tab[r['name']] = (int(r['bridge_index']), int(r['crossing_number']))
        except (ValueError, TypeError):
            pass
    return tab


BT = bridge_table()


def bridge_of(name):
    """Bridge number. Single knots: KnotInfo. Connected sums: Schubert additivity
    b(K1#K2) = b(K1)+b(K2)-1 (derived, not a KnotInfo lookup)."""
    parts = name.split('#')
    tot = 0
    for p in parts:
        base = p.strip('+-')
        if base not in BT:
            return None, False
        tot += BT[base][0]
    if len(parts) == 1:
        return tot, False
    return tot - (len(parts) - 1), True


def read_lines(path):
    with gzip.open(path, 'rt') as f:
        for line in f:
            yield line.rstrip('\n').split('\t')


def load_witnesses():
    text = open(LEAN_W).read()
    ttext = open(LEAN_T).read()
    tnames = [(m.group(1), int(m.group(2))) for m in re.finditer(r'⟨"([^"]+)", (\d+),', ttext)]
    words = {}
    for m in re.finditer(r'def witness(\d+) : Option Witness := some ⟨\[([\d,\s]+)\]', text):
        words[int(m.group(1))] = [int(t) for t in m.group(2).replace('\n', ' ').split(',') if t.strip()]
    nones = set(int(m.group(1)) for m in re.finditer(r'def witness(\d+) : Option Witness := none', text))
    rows = []
    for i, (name, L) in enumerate(tnames[:44]):
        if i in nones:
            rows.append((name, L, None, 'witness none, skipped'))
            continue
        w = words[i]
        word = ''.join(DIGIT2L[d] for d in w)
        rows.append((name, L, word, 'len=%d L=%d %s' % (len(word), L, 'OK' if len(word) == L else 'MISMATCH')))
    return rows, len(tnames), len(words), len(nones)


def main():
    rep = []
    P = rep.append

    # ---------- load ----------
    wrows, ntargets_explicit, nwords, nnone = load_witnesses()
    P('# Plane analysis report\n')
    P('## Pairing of witnesses to targets\n')
    P('Explicit targets parsed from Targets.lean: %d (placeholder `<L>` entries excluded). '
      'witness defs: %d some + %d none.\n' % (ntargets_explicit, nwords, nnone))
    P('| idx | target | L | witness word check |')
    P('|---|---|---|---|')
    for i, (name, L, word, note) in enumerate(wrows):
        P('| %d | %s | %d | %s |' % (i, name, L, note))
    P('')

    datasets = {}
    datasets['witnesses'] = []
    for i, (name, L, word, note) in enumerate(wrows):
        if word is not None:
            datasets['witnesses'].append((name, word))
    for fn, key in [('n44.id6.gz', 'n44'), ('min40.txt.gz', 'min40'), ('min44.txt.gz', 'min44')]:
        rows = []
        for f in read_lines(os.path.join(DATA, fn)):
            rows.append((f[3], f[-1]))
        datasets[key] = rows

    # ---------- analyze ----------
    results = {}
    bad = {}
    for key, rows in datasets.items():
        res = []
        nbad = Counter()
        for name, word in rows:
            r = analyze(word)
            if not r['ok']:
                nbad[r['why']] += 1
                continue
            r['name'] = name
            r['word'] = word
            res.append(r)
        results[key] = res
        bad[key] = nbad

    P('## Input check\n')
    for key in datasets:
        P('- %s: %d polygons read, %d analysed, rejected: %s' % (
            key, len(datasets[key]), len(results[key]), dict(bad[key]) or 'none'))
    P('')

    # ---------- Q1 ----------
    P('## Q1 Budget check: c_a >= 4*s_a - 4 (axes with s_a >= 2)\n')
    P('| dataset | polygons | axes checked | violating axes | polygons with >=1 violation |')
    P('|---|---|---|---|---|')
    for key in ['witnesses', 'n44', 'min40', 'min44']:
        res = results[key]
        checked = 0
        viol = 0
        pv = 0
        for r in res:
            any_v = False
            for a in range(3):
                if r['spans'][a] >= 2:
                    checked += 1
                    if r['viol'][a]:
                        viol += 1
                        any_v = True
            pv += any_v
        P('| %s | %d | %d | %d | %d |' % (key, len(res), checked, viol, pv))
    P('')
    P('Spans of witnesses (sorted s_x, s_y, s_z) and their sum:\n')
    P('| target | L | spans sorted | sum |')
    P('|---|---|---|---|')
    sums = []
    for r in results['witnesses']:
        srt = sorted(r['spans'])
        sums.append(sum(srt))
        P('| %s | %d | %s | %d |' % (r['name'], r['L'], srt, sum(srt)))
    P('')
    P('Distribution of s_x+s_y+s_z over witnesses: %s\n' % dict(sorted(Counter(sums).items())))

    # ---------- Q2 ----------
    P('## Q2 Trunk rule (3-bridge knots: every axis has a plane with k >= 6)\n')
    P('Bridge numbers: KnotInfo via database_knotinfo (version %s); composite connected sums use '
      'Schubert additivity b(K1#K2)=b(K1)+b(K2)-1 (theorem, not a KnotInfo lookup).\n' % '2026.12.16')
    flagged_lines = []
    for key in ['witnesses', 'n44', 'min40', 'min44']:
        groups = defaultdict(lambda: [0, 0, 0, 0, None])  # total, 3bridge-flag, 2b every<=4 count, bridge, composite
        for r in results[key]:
            b, comp = bridge_of(r['name'])
            g = groups[r['name']]
            g[0] += 1
            if b is None:
                g[3] = 'unresolved'
                continue
            g[3] = b
            g[4] = comp
            le4_any = any(r['maxk'][a] is not None and r['maxk'][a] <= 4 for a in range(3))
            if b == 3:
                g[1] += le4_any
                if le4_any:
                    flagged_lines.append('%s\t%s\t%s' % (key, r['name'], r['word']))
            if b == 2:
                g[2] += (not le4_any)
        P('### %s\n' % key)
        P('| knot name | bridge | composite | polygons | 3-bridge: some axis max k<=4 | 2-bridge: every axis max k<=4 (fraction) |')
        P('|---|---|---|---|---|---|')
        for name in sorted(groups):
            g = groups[name]
            if g[3] == 'unresolved':
                P('| %s | unresolved | - | %d | - | - |' % (name, g[0]))
            elif g[3] == 3:
                P('| %s | 3 | %s | %d | %d | - |' % (name, g[4], g[0], g[1]))
            elif g[3] == 2:
                P('| %s | 2 | %s | %d | - | %d/%d = %.4f |' % (name, g[4], g[0], g[0] - g[2], g[0], (g[0] - g[2]) / g[0]))
            else:
                P('| %s | %s | - | %d | - | - |' % (name, g[3], g[0]))
        P('')
    with open(os.path.join(A, 'flagged_3bridge.txt'), 'w') as f:
        f.write('\n'.join(flagged_lines) + '\n')
    P('Flagged 3-bridge words (some axis with max k <= 4) written to flagged_3bridge.txt: %d lines.\n' % len(flagged_lines))
    P('Note: 8_19, 8_20, 8_21 do not occur in n44, min40 or min44 (see the name tables); they only occur as witness targets.\n')

    # ---------- Q3 ----------
    P('## Q3 Four-crossed planes: smaller side edge count\n')
    P('Smaller side = min over the two sides of the number of polygon edges lying entirely on that side. '
      'Histogram counts (polygon, axis, plane) triples with exactly k=4.\n')
    wh = {}
    for r in results['witnesses']:
        wh[r['name']] = Counter(v for a, v in r['q3'])
    P('### Witnesses per target\n')
    P('| target | number of 4-crossed planes | smaller-side histogram (value: count) | min |')
    P('|---|---|---|---|')
    for name, _ in datasets['witnesses']:
        c = wh[name]
        n = sum(c.values())
        P('| %s | %d | %s | %s |' % (name, n, dict(sorted(c.items())) or '-', min(c) if c else '-'))
    P('')
    P('### n44\n')
    allc = Counter()
    by6 = Counter()
    by7 = Counter()
    byname = defaultdict(Counter)
    n_any4 = 0
    n_le14 = 0
    for r in results['n44']:
        c = Counter(v for a, v in r['q3'])
        allc.update(c)
        byname[r['name']].update(c)
        if c:
            n_any4 += 1
        if any(v <= 14 for a, v in r['q3']):
            n_le14 += 1
    tot = len(results['n44'])
    P('All n44 words: %s\n' % dict(sorted(allc.items())))
    P('Fraction of n44 polygons with >=1 4-crossed plane whose smaller side <= 14: %d / %d = %.4f '
      '(polygons with any 4-crossed plane: %d)\n' % (n_le14, tot, n_le14 / tot, n_any4))
    P('By knot name (n44): \n')
    P('| name | polygons | smaller-side histogram |')
    P('|---|---|---|')
    for name in sorted(byname):
        P('| %s | %d | %s |' % (name, sum(1 for r in results['n44'] if r['name'] == name),
                               dict(sorted(byname[name].items()))))
    P('')
    six = Counter()
    seven = Counter()
    n6 = 0
    for r in results['n44']:
        if re.match(r'^6_', r['name'].strip('+-')):
            six.update(v for a, v in r['q3'])
            n6 += 1
        if re.match(r'^7_', r['name'].strip('+-')):
            seven.update(v for a, v in r['q3'])
    P('6-crossing (names 6_x) n44 words: %d polygons; smaller-side histogram %s' % (n6, dict(sorted(six.items()))))
    P('7-crossing (names 7_x) n44 words: none occur in n44 (histogram %s)\n' % dict(sorted(seven.items())))
    comp_c = Counter()
    for r in results['n44']:
        if '#' in r['name']:
            comp_c.update(v for a, v in r['q3'])
    P('Composite (3_1#3_1, 3_1#-3_1; crossing sum 6) n44 words histogram: %s\n' % dict(sorted(comp_c.items())))
    P('min40 (6-crossing only) and min44 (UNRESOLVED) histograms:\n')
    P('- min40: %s' % dict(sorted(Counter(v for r in results['min40'] for a, v in r['q3']).items())))
    P('- min44: %s\n' % dict(sorted(Counter(v for r in results['min44'] for a, v in r['q3']).items())))

    # ---------- Q4 ----------
    P('## Q4 Sweep state estimate\n')
    P('For sweep axis a: cells = (s_b+1)(s_c+1); estimate per plane = C(cells,k)*(k-1)!!; '
      'max over planes; min over the three axes. "best" = argmin axis.\n')
    P('| target | spans (x,y,z) | best axis | max k on best | cells | estimate (exact) |')
    P('|---|---|---|---|---|---|')
    for r in results['witnesses']:
        best_a = min((a for a in range(3) if r['est'][a] is not None), key=lambda a: r['est'][a])
        cells = (r['spans'][(best_a + 1) % 3] + 1) * (r['spans'][(best_a + 2) % 3] + 1)
        P('| %s | %s | %s | %d | %d | %d |' % (r['name'], tuple(r['spans']), 'xyz'[best_a],
                                           r['maxk'][best_a], cells, r['est'][best_a]))
    P('')
    ests = []
    mk = Counter()
    for r in results['n44']:
        valid = [(r['est'][a], a) for a in range(3) if r['est'][a] is not None]
        if not valid:
            continue
        e, a = min(valid)
        ests.append(e)
        mk[r['maxk'][a]] += 1
    ests.sort()
    def pct(p):
        return ests[min(len(ests) - 1, int(p * len(ests)))]
    P('n44 (%d polygons with estimate): median = 10^%.2f, 90th pct = 10^%.2f, max = 10^%.2f '
      '(log10 values; max exact = %d)\n' % (
          len(ests), math.log10(pct(0.5)), math.log10(pct(0.9)), math.log10(ests[-1]), ests[-1]))
    P('Distribution of max k on the best axis (n44): %s\n' % dict(sorted(mk.items())))

    with open(os.path.join(A, 'REPORT.md'), 'w') as f:
        f.write('\n'.join(rep) + '\n')
    print('\n'.join(rep)[:4000])


if __name__ == '__main__':
    main()
