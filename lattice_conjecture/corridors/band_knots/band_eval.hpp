// band_eval.hpp -- exact evaluator of the Width-1 Band cost on a closed cubic-lattice word.
//
// Letters (same as the Python code):  0=e(+x) 1=w(-x) 2=n(+y) 3=s(-y) 4=u(+z) 5=d(-z)
// Axis of letter c is c/2, sign is +1 for even c, -1 for odd c.
//
// Model (same as corridors/sharp_band/test_width1_band_theorem.py, band1_W_single):
//   sticks S_j (with zero-length reversal jogs), turns tau_j in {0,+-1/2}.
//   Heights H_j, Width-1 Band I_{p,g}(z), and cost  0.5 * sum_j |H_{j+1}-H_j - sg*tau_j|
//   subject to H_b >= H_a + 1/2 for crossing pairs (a lower z, b higher z).
//
// EXACT INTEGER FORM.  Put H2 = 2H, c_j = 2*sg*tau_j in {0,+-1}.  All bounds and
// constraints are integers, and the LP has an integer optimum (difference constraints
// with an L1 objective), so
//     C(p,g,sg) := min over integer H2 of  sum_j |H2_{j+1}-H2_j - c_j|
// and the Python value is  C/4.  Therefore
//     MEAN4_view = (1/4) * sum_{p,g,sg} C/4 = (sum of the 8 C values)/16,
//     BEST4_view = (min_{p,g} C(+) + min_{p,g} C(-)) / 4.
//
// Min-cut.  |d - c| = (d - c) + 2 max(0, c - d), and sum_j (d_j - c_j) = -sum_j c_j.
// max(0, H_j - H_k + c) = sum_v [H_j >= v][H_k < v + c]  (a sum of cut edges
// N(j,v) -> N(k,v+c)).  Threshold nodes N(i,v) = [H_i >= v] give the min cut.
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

struct Dinic {
    struct E { int to; ll cap; int rev; };
    vector<vector<E>> g; vector<int> level, it;
    void init(int n) { g.assign(n, {}); }
    void add(int a, int b, ll c) {
        g[a].push_back({b, c, (int)g[b].size()});
        g[b].push_back({a, 0, (int)g[a].size() - 1});
    }
    bool bfs(int s, int t) {
        level.assign(g.size(), -1);
        vector<int> q; q.reserve(g.size()); q.push_back(s); level[s] = 0;
        for (size_t qi = 0; qi < q.size(); qi++) {
            int u = q[qi];
            for (auto &e : g[u]) if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push_back(e.to); }
        }
        return level[t] >= 0;
    }
    ll dfs(int u, int t, ll f) {
        if (u == t) return f;
        for (int &i = it[u]; i < (int)g[u].size(); i++) {
            E &e = g[u][i];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                ll d = dfs(e.to, t, min(f, e.cap));
                if (d > 0) { e.cap -= d; g[e.to][e.rev].cap += d; return d; }
            }
        }
        return 0;
    }
    ll maxflow(int s, int t, ll limit) {
        ll F = 0;
        while (bfs(s, t)) {
            it.assign(g.size(), 0);
            ll f;
            while ((f = dfs(s, t, limit)) > 0) { F += f; if (F >= limit) return F; }
        }
        return F;
    }
};

struct Stick { int t; int z2; int line; int lo; int hi; bool jog; int k1, k2; };

static inline int pmod2(int x) { return ((x % 2) + 2) % 2; }
static inline bool is_matched(int t, int kz, int par) {
    return (t == 0 && pmod2(kz + par) == 0) || (t == 1 && pmod2(kz + par) == 1);
}

// Build sticks + turns for view ax, exactly as sticks_with_jogs() in check_W_true_498.py.
// Returns false if the view is not evaluable (missing axis, fewer than 2 sticks, ...).
static bool build_sticks(const vector<int> &w, int ax, vector<Stick> &S, vector<int> &tau2) {
    int n = (int)w.size();
    int h = (ax + 1) % 3, k = (ax + 2) % 3;
    int r = 0;
    while (r < n && w[r] / 2 == w[(r + n - 1) % n] / 2) r++;
    if (r == n) return false;
    bool hh = false, kk = false, aa = false;
    for (int c : w) { if (c / 2 == h) hh = true; else if (c / 2 == k) kk = true; else aa = true; }
    if (!hh || !kk || !aa) return false;
    struct Raw { int t, s, z; int p[3], q[3]; int line, lo, hi; };
    vector<Raw> raw;
    int p[3] = {0, 0, 0};
    bool brk = true;
    for (int i = 0; i < n; i++) {
        int c = w[(r + i) % n], a = c / 2, s = (c & 1) ? -1 : 1;
        int q[3] = {p[0], p[1], p[2]};
        q[a] += s;
        if (a != ax) {
            int t = (a == h) ? 0 : 1;
            int co = a, ln = t ? h : k;
            if (!brk && !raw.empty() && raw.back().t == t) {
                if (raw.back().s != s) return false;   // 180-degree spur without vertical edge
                for (int u = 0; u < 3; u++) raw.back().q[u] = q[u];
            } else {
                Raw rs; rs.t = t; rs.s = s; rs.z = p[ax];
                for (int u = 0; u < 3; u++) { rs.p[u] = p[u]; rs.q[u] = q[u]; }
                rs.line = p[ln]; rs.lo = rs.hi = 0;
                raw.push_back(rs);
            }
            brk = false;
        } else brk = true;
        p[0] = q[0]; p[1] = q[1]; p[2] = q[2];
    }
    for (auto &o : raw) {
        int co = (o.t == 0) ? h : k;
        o.lo = min(o.p[co], o.q[co]); o.hi = max(o.p[co], o.q[co]);
    }
    int m0 = (int)raw.size();
    if (m0 < 2) return false;
    S.clear(); tau2.clear();
    for (int j = 0; j < m0; j++) {
        Raw &a = raw[j], &b = raw[(j + 1) % m0];
        S.push_back({a.t, 2 * a.z, a.line, a.lo, a.hi, false, 0, 0});
        if (a.t == b.t) {
            if (a.s == b.s) tau2.push_back(0);
            else {
                int jt = 1 - a.t;
                int jc = (jt == 0) ? h : k, je = (jt == 0) ? k : h;
                tau2.push_back(1);
                int jz = a.z + b.z;   // doubled z of the jog = 2 * (a.z + b.z)/2
                S.push_back({jt, jz, a.q[je], a.q[jc], a.q[jc], true, min(a.z, b.z), max(a.z, b.z)});
                tau2.push_back(1);
            }
        } else {
            tau2.push_back(((a.t == 0) ? 1 : -1) * a.s * b.s);
        }
    }
    return true;
}

// Crossing pairs (lower z, higher z) for the constraint H_hi >= H_lo + 1 (doubled).
static void crossing_pairs(const vector<Stick> &S, vector<pair<int, int>> &cons) {
    int m = (int)S.size();
    cons.clear();
    for (int i = 0; i < m; i++) if (S[i].t == 0)
        for (int j = 0; j < m; j++) if (S[j].t == 1 && S[i].z2 != S[j].z2) {
            if (j == (i + 1) % m || i == (j + 1) % m) continue;
            if (S[i].lo <= S[j].line && S[j].line <= S[i].hi && S[j].lo <= S[i].line && S[i].line <= S[j].hi)
                cons.push_back(S[i].z2 < S[j].z2 ? make_pair(i, j) : make_pair(j, i));
        }
}

// Doubled bounds for (par = p, g) : lo2[i] <= H2_i <= hi2[i].  Returns false if empty.
static bool band_bounds(const vector<Stick> &S, int par, int g, vector<int> &lo2, vector<int> &hi2) {
    int m = (int)S.size();
    lo2.assign(m, 0); hi2.assign(m, 0);
    for (int i = 0; i < m; i++) {
        if (!S[i].jog) {
            int kz = S[i].z2 / 2;
            if (is_matched(S[i].t, kz, par)) {
                int a = kz + par, b = kz + par + 2 * g;
                lo2[i] = min(a, b); hi2[i] = max(a, b);
            } else lo2[i] = hi2[i] = kz + par + g;
        } else {
            int tp = 1 - S[i].t;
            int max_b = INT_MIN, min_a = INT_MAX;
            for (int kz : {S[i].k1 - 1, S[i].k1 - 2}) {
                int hm = is_matched(tp, kz, par) ? max(kz + par, kz + par + 2 * g) : kz + par + g;
                max_b = max(max_b, hm);
            }
            for (int kz : {S[i].k2 + 1, S[i].k2 + 2}) {
                int hn = is_matched(tp, kz, par) ? min(kz + par, kz + par + 2 * g) : kz + par + g;
                min_a = min(min_a, hn);
            }
            lo2[i] = max_b + 1; hi2[i] = min_a - 1;
        }
        if (lo2[i] > hi2[i]) return false;
    }
    // pairwise feasibility of H_hi >= H_lo + 1 is checked in solve_band (returns INF)
    return true;
}

// C = min over integer H2 of sum_j |H2_{j+1}-H2_j - sg*tau2_j|.  ok=false if infeasible.
static ll solve_band(const vector<Stick> &S, const vector<int> &tau2, const vector<pair<int, int>> &cons,
                     const vector<int> &lo, const vector<int> &hi, int sg, bool &ok) {
    int m = (int)S.size();
    const ll INFC = 1000000000LL;
    vector<int> base(m);
    int total = 0;
    for (int i = 0; i < m; i++) { base[i] = total; total += hi[i] - lo[i]; }
    const int SRC = total, SNK = total + 1;
    auto nodeOf = [&](int i, int v) -> int {
        if (v <= lo[i]) return SRC;
        if (v > hi[i]) return SNK;
        return base[i] + (v - lo[i] - 1);
    };
    Dinic D; D.init(total + 2);
    ll cst = 0;
    ll sumc = 0;
    // chain: [H_i >= v] => [H_i >= v-1]
    for (int i = 0; i < m; i++)
        for (int v = lo[i] + 2; v <= hi[i]; v++) D.add(nodeOf(i, v), nodeOf(i, v - 1), INFC);
    // crossing constraints: [H_a >= v] => [H_b >= v+1]
    for (auto &pr : cons) {
        int a = pr.first, b = pr.second;
        if (hi[b] < lo[a] + 1) { ok = false; return 0; }
        for (int v = lo[b]; v <= hi[a]; v++) {
            int x = nodeOf(a, v), y = nodeOf(b, v + 1);
            if (x == SNK || y == SRC) continue;
            D.add(x, y, INFC);
        }
    }
    // convex cycle terms: 2*max(0, c_j - d_j) with d_j = H_{j+1} - H_j
    for (int j = 0; j < m; j++) {
        int kk = (j + 1) % m;
        int c = sg * tau2[j];
        sumc += c;
        for (int v = lo[kk] - c + 1; v <= hi[j]; v++) {
            int x = nodeOf(j, v), y = nodeOf(kk, v + c);
            if (x == SNK || y == SRC) continue;
            if (x == SRC && y == SNK) { cst += 2; continue; }
            D.add(x, y, 2);
        }
    }
    ll F = D.maxflow(SRC, SNK, INFC);
    if (F >= INFC) { ok = false; return 0; }
    ok = true;
    return -sumc + cst + F;
}

// Full evaluation of a closed word.  C[ax][sgi][par][gi] with sgi 0 = (+), 1 = (-),
// gi 0 = (g=+1), 1 = (g=-1).  Returns false if some view is not evaluable.
struct BandOut {
    bool ok = false;
    int L = 0;
    ll C[3][2][2][2];
    ll S16 = 0;                        // 16 * S(P) = sum of all C
    ll T16[3];                         // 16 * MEAN4 per view
    ll Bsum[3];                        // 4 * BEST4 per view = min C(+) + min C(-)
};

static bool band_eval(const vector<int> &w, BandOut &out) {
    out.ok = false;
    out.L = (int)w.size();
    out.S16 = 0;
    vector<Stick> S; vector<int> tau2; vector<pair<int, int>> cons;
    vector<int> lo, hi;
    for (int ax = 0; ax < 3; ax++) {
        if (!build_sticks(w, ax, S, tau2)) return false;
        crossing_pairs(S, cons);
        out.T16[ax] = 0;
        ll mnp = LLONG_MAX, mnm = LLONG_MAX;
        for (int par = 0; par < 2; par++)
            for (int gi = 0; gi < 2; gi++) {
                int g = (gi == 0) ? 1 : -1;
                if (!band_bounds(S, par, g, lo, hi)) return false;
                for (int sgi = 0; sgi < 2; sgi++) {
                    int sg = (sgi == 0) ? 1 : -1;
                    bool ok = true;
                    ll c = solve_band(S, tau2, cons, lo, hi, sg, ok);
                    if (!ok) return false;
                    out.C[ax][sgi][par][gi] = c;
                    out.T16[ax] += c;
                    if (sgi == 0) mnp = min(mnp, c); else mnm = min(mnm, c);
                }
            }
        out.Bsum[ax] = mnp + mnm;
        out.S16 += out.T16[ax];
    }
    out.ok = true;
    return true;
}

// ---- helpers for words -------------------------------------------------------
static const char *LETTERS = "ewnsud";
static bool parse_word(const string &s, vector<int> &w) {
    w.clear();
    for (char ch : s) {
        const char *p = strchr(LETTERS, ch);
        if (!p || ch == 0) return false;
        w.push_back((int)(p - LETTERS));
    }
    return !w.empty();
}
static string word_str(const vector<int> &w) {
    string s; for (int c : w) s.push_back(LETTERS[c]); return s;
}
