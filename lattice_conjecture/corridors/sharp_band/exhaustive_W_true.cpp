#include <bits/stdc++.h>
using namespace std;

static const int DX[6][3] = {{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
static const char* LT = "ewnsud";
typedef vector<int> Word;

struct MF {
    struct E { int t, c, r; };
    vector<vector<E>> g;
    vector<int> lv, it;
    int n;
    void init(int N) {
        n = N;
        if ((int)g.size() < N) g.resize(N);
        for (int i = 0; i < N; i++) g[i].clear();
        lv.resize(N); it.resize(N);
    }
    void add(int a, int b, int c, int d = 0) {
        g[a].push_back({b, c, (int)g[b].size()});
        g[b].push_back({a, d, (int)g[a].size() - 1});
    }
    int dfs(int u, int t, int f) {
        if (u == t) return f;
        for (int &i = it[u]; i < (int)g[u].size(); i++) {
            E &e = g[u][i];
            if (e.c > 0 && lv[e.t] == lv[u] + 1) {
                int d = dfs(e.t, t, min(f, e.c));
                if (d) { e.c -= d; g[e.t][e.r].c += d; return d; }
            }
        }
        return 0;
    }
    int flow(int s, int t) {
        int F = 0;
        for (;;) {
            fill(lv.begin(), lv.begin() + n, -1);
            lv[s] = 0;
            vector<int> q{s};
            for (size_t i = 0; i < q.size(); i++)
                for (auto &e : g[q[i]])
                    if (e.c > 0 && lv[e.t] < 0) { lv[e.t] = lv[q[i]] + 1; q.push_back(e.t); }
            if (lv[t] < 0) return F;
            fill(it.begin(), it.begin() + n, 0);
            int f;
            while ((f = dfs(s, t, 1000000000))) F += f;
        }
    }
};

struct RawSt { int t, s, z2, p[3], q[3], line, lo, hi; };
struct St { int t, s, z2, line, lo, hi; };

static int solve_dinic(MF &mf, const vector<St> &S, const vector<int> &tau2, const vector<pair<int,int>> &con, int sg, vector<int> &H) {
    int m = (int)S.size();
    auto cost = [&]() {
        int c = 0;
        for (int j = 0; j < m; j++) c += abs(H[(j + 1) % m] - H[j] - sg * tau2[j]);
        return c;
    };
    int cur = cost();
    int fails = 0, dir = 2;
    while (fails < 2) {
        mf.init(m + 2);
        int s = m, t = m + 1;
        vector<int> un(m, 0);
        for (int j = 0; j < m; j++) {
            int k = (j + 1) % m;
            if (k == j) continue;
            int d = H[k] - H[j] - sg * tau2[j];
            int A = abs(d), B = abs(d + dir), C = abs(d - dir);
            un[j] += C - A; un[k] += A - C;
            int w = B + C - 2 * A;
            if (w > 0) mf.add(k, j, w);
        }
        for (auto &c : con) {
            int g = H[c.second] - H[c.first];
            if (dir > 0) { if (g - dir < 1) mf.add(c.first, c.second, 10000000); }
            else         { if (g + dir < 1) mf.add(c.second, c.first, 10000000); }
        }
        int base = 0;
        for (int i = 0; i < m; i++) {
            if (un[i] < 0) { base += un[i]; mf.add(s, i, -un[i]); }
            else if (un[i] > 0) mf.add(i, t, un[i]);
        }
        int f = mf.flow(s, t);
        if (base + f < 0) {
            for (int i = 0; i < m; i++) if (mf.lv[i] >= 0) H[i] += dir;
            cur = cost();
            fails = 0;
        } else {
            fails++;
            dir = -dir;
        }
    }
    return cur;
}

static int W4_true(MF &mf, const Word &w, int ax, int sweeps = 2) {
    int n = (int)w.size(), h = (ax + 1) % 3, k = (ax + 2) % 3;
    int r = 0;
    while (r < n && w[r] / 2 == w[(r + n - 1) % n] / 2) r++;
    if (r == n) return -1;
    vector<RawSt> raw;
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
                raw.back().q[0] = q[0]; raw.back().q[1] = q[1]; raw.back().q[2] = q[2];
                raw.back().lo = min(raw.back().lo, q[co]);
                raw.back().hi = max(raw.back().hi, q[co]);
            } else {
                RawSt rs;
                rs.t = t; rs.s = s; rs.z2 = 2 * p[ax];
                for (int u = 0; u < 3; u++) { rs.p[u] = p[u]; rs.q[u] = q[u]; }
                rs.line = p[ln]; rs.lo = min(p[co], q[co]); rs.hi = max(p[co], q[co]);
                raw.push_back(rs);
            }
            brk = false;
        } else brk = true;
        p[0] = q[0]; p[1] = q[1]; p[2] = q[2];
    }
    int m0 = (int)raw.size();
    if (m0 < 2) return -1;
    // Check that all 3 axes appear in w (non-planar 3D polygon)
    bool has_h = false, has_k = false, has_ax = false;
    for (int c : w) {
        if (c/2 == h) has_h = true;
        else if (c/2 == k) has_k = true;
        else has_ax = true;
    }
    if (!has_h || !has_k || !has_ax) return -1;

    vector<St> S;
    vector<int> tau2;
    vector<int> rev_tau_idx;
    for (int j = 0; j < m0; j++) {
        auto &a = raw[j], &b = raw[(j + 1) % m0];
        S.push_back({a.t, a.s, a.z2, a.line, a.lo, a.hi});
        if (a.t == b.t) {
            if (a.s == b.s) tau2.push_back(0);
            else {
                int jt = 1 - a.t;
                int jc = (jt == 0) ? h : k, je = (jt == 0) ? k : h;
                rev_tau_idx.push_back((int)tau2.size());
                tau2.push_back(1);
                S.push_back({jt, 1, (a.z2 + b.z2) / 2, a.q[je], a.q[jc], a.q[jc]});
                tau2.push_back(1);
            }
        } else {
            tau2.push_back(((a.t == 0) ? 1 : -1) * a.s * b.s);
        }
    }
    int m = (int)S.size();
    vector<pair<int,int>> con;
    for (int i = 0; i < m; i++) if (S[i].t == 0) {
        for (int j = 0; j < m; j++) if (S[j].t == 1 && S[i].z2 != S[j].z2) {
            if (j == (i + 1) % m || i == (j + 1) % m) continue;
            if (S[i].lo <= S[j].line && S[j].line <= S[i].hi && S[j].lo <= S[i].line && S[i].line <= S[j].hi)
                con.push_back(S[i].z2 < S[j].z2 ? make_pair(i, j) : make_pair(j, i));
        }
    }
    vector<int> H1(m), H2(m);
    for (int i = 0; i < m; i++) {
        int base_h = S[i].z2 + 4000;
        if (((base_h % 2) + 2) % 2 != S[i].t) base_h--;
        H1[i] = H2[i] = base_h;
    }
    bool chg = true;
    while (chg) {
        chg = false;
        for (auto &c : con) {
            while (H1[c.second] - H1[c.first] < 1) { H1[c.second] += 2; chg = true; }
            while (H2[c.second] - H2[c.first] < 1) { H2[c.second] += 2; chg = true; }
        }
    }
    int best = solve_dinic(mf, S, tau2, con, 1, H1) + solve_dinic(mf, S, tau2, con, -1, H2);
    for (int it = 0; it < sweeps; it++) {
        bool imp = false;
        for (int idx : rev_tau_idx) {
            tau2[idx] *= -1; tau2[idx + 1] *= -1;
            auto G1 = H1, G2 = H2;
            int c = solve_dinic(mf, S, tau2, con, 1, G1) + solve_dinic(mf, S, tau2, con, -1, G2);
            if (c < best) { best = c; H1 = G1; H2 = G2; imp = true; }
            else { tau2[idx] *= -1; tau2[idx + 1] *= -1; }
        }
        if (!imp) break;
    }
    return best;
}

static bool bad_wrap_spur_5box(const Word &w) {
    int n = (int)w.size();
    for (int i = 0; i < n; i++) {
        if (w[(i + 1) % n] == (w[i] ^ 1)) return true;
        if (w[(i + 2) % n] == (w[i] ^ 1)) return true;
        int a0 = w[i], a1 = w[(i+1)%n], a2 = w[(i+2)%n], a3 = w[(i+3)%n], a4 = w[(i+4)%n];
        if (a0/2 != a1/2 && a0/2 != a2/2 && a1/2 != a2/2 && a3 == (a0 ^ 1) && a4 == (a1 ^ 1))
            return true;
    }
    return false;
}

static string to_str(const Word &w) {
    string s;
    for (int c : w) s += LT[c];
    return s;
}

// Exhaustive search for ALL canonical 3D spur-free, 5-box-free simple closed polygons of length L = 12, 14, 16, 18, 20!
struct Exhaustive {
    int L;
    Word w;
    vector<array<int,3>> pts;
    long count = 0, viol_sum = 0, viol_min = 0;
    double max_sum_exc = -1e9, max_min_exc = -1e9;
    string worst_sum_w, worst_min_w;
    MF mf;

    void dfs(int idx, bool has_y, bool has_z) {
        auto &cur = pts[idx];
        int rem = L - idx;
        int dist = abs(cur[0]) + abs(cur[1]) + abs(cur[2]);
        if (dist > rem || ((rem - dist) & 1)) return;
        if (idx == L) {
            if (!has_y || !has_z) return; // must be genuinely 3D!
            if (bad_wrap_spur_5box(w)) return;
            count++;
            int w4[3];
            for (int a = 0; a < 3; a++) {
                w4[a] = W4_true(mf, w, a, 2);
                if (w4[a] < 0) return;
            }
            double se = (w4[0] + w4[1] + w4[2]) / 4.0 - (0.75 * L - 3.0);
            double me = min({w4[0], w4[1], w4[2]}) / 4.0 - (0.25 * L - 1.0);
            if (se > max_sum_exc) { max_sum_exc = se; worst_sum_w = to_str(w); }
            if (me > max_min_exc) { max_min_exc = me; worst_min_w = to_str(w); }
            if (se > 1e-6) viol_sum++;
            if (me > 1e-6) viol_min++;
            return;
        }
        for (int c = 0; c < 6; c++) {
            if (idx == 0 && c != 0) continue; // first edge 'e'
            if (!has_y && (c == 3 || c == 4 || c == 5)) continue; // first non-x must be 'n' (c=2)
            if (has_y && !has_z && c == 5) continue; // first z must be 'u' (c=4)
            if (idx >= 1 && c == (w[idx - 1] ^ 1)) continue;
            if (idx >= 2 && c == (w[idx - 2] ^ 1)) continue;
            if (idx >= 4) {
                int a0 = w[idx-4], a1 = w[idx-3], a2 = w[idx-2], a3 = w[idx-1], a4 = c;
                if (a0/2 != a1/2 && a0/2 != a2/2 && a1/2 != a2/2 && a3 == (a0 ^ 1) && a4 == (a1 ^ 1))
                    continue;
            }
            array<int,3> q = {cur[0] + DX[c][0], cur[1] + DX[c][1], cur[2] + DX[c][2]};
            if (idx + 1 < L) {
                bool hit = false;
                for (int j = 0; j <= idx; j++) if (pts[j] == q) { hit = true; break; }
                if (hit) continue;
            } else {
                if (q != array<int,3>{0,0,0}) continue;
            }
            w[idx] = c;
            pts[idx + 1] = q;
            dfs(idx + 1, has_y || (c / 2 == 1), has_z || (c / 2 == 2));
        }
    }
    void run(int len) {
        L = len;
        w.assign(L, 0);
        pts.assign(L + 1, {0,0,0});
        count = viol_sum = viol_min = 0;
        max_sum_exc = max_min_exc = -1e9;
        dfs(0, false, false);
        printf("EXHAUSTIVE 3D spur/5box-free L=%2d: polygons=%7ld, viol_SUM=%ld, viol_MIN=%ld, max_SUM_exc=%+6.3f (%s), max_MIN_exc=%+6.3f\n",
               L, count, viol_sum, viol_min, max_sum_exc, worst_sum_w.c_str(), max_min_exc);
        fflush(stdout);
    }
};

int main() {
    Exhaustive ex;
    for (int L : {12, 14, 16, 18}) {
        ex.run(L);
    }
    return 0;
}
