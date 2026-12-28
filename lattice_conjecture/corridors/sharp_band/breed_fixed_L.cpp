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
    bool has_h = false, has_k = false, has_ax = false;
    for (int c : w) {
        if (c/2 == h) has_h = true;
        else if (c/2 == k) has_k = true;
        else has_ax = true;
    }
    if (!has_h || !has_k || !has_ax) return -1;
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
    vector<St> S; vector<int> tau2, rev_tau_idx;
    for (int j = 0; j < m0; j++) {
        auto &a = raw[j], &b = raw[(j + 1) % m0];
        S.push_back({a.t, a.s, a.z2, a.line, a.lo, a.hi});
        if (a.t == b.t) {
            if (a.s == b.s) tau2.push_back(0);
            else {
                int jt = 1 - a.t, jc = (jt == 0) ? h : k, je = (jt == 0) ? k : h;
                rev_tau_idx.push_back((int)tau2.size());
                tau2.push_back(1);
                S.push_back({jt, 1, (a.z2 + b.z2) / 2, a.q[je], a.q[jc], a.q[jc]});
                tau2.push_back(1);
            }
        } else tau2.push_back(((a.t == 0) ? 1 : -1) * a.s * b.s);
    }
    int m = (int)S.size();
    vector<pair<int,int>> con;
    for (int i = 0; i < m; i++) if (S[i].t == 0)
        for (int j = 0; j < m; j++) if (S[j].t == 1 && S[i].z2 != S[j].z2) {
            if (j == (i + 1) % m || i == (j + 1) % m) continue;
            if (S[i].lo <= S[j].line && S[j].line <= S[i].hi && S[j].lo <= S[i].line && S[i].line <= S[j].hi)
                con.push_back(S[i].z2 < S[j].z2 ? make_pair(i, j) : make_pair(j, i));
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

static bool has_spur_or_5box(const Word &w) {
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

static bool is_simple_closed(const Word &w) {
    long long x = 500, y = 500, z = 500;
    static vector<long long> keys;
    keys.clear();
    for (int c : w) {
        x += DX[c][0]; y += DX[c][1]; z += DX[c][2];
        keys.push_back((x << 20) | (y << 10) | z);
    }
    if (x != 500 || y != 500 || z != 500) return false;
    sort(keys.begin(), keys.end());
    for (size_t i = 1; i < keys.size(); i++) if (keys[i] == keys[i-1]) return false;
    return true;
}

// Also check flip_shortens + free C-reducing corner flip!
static bool has_flip_shorten_or_C_reduce(const Word &w) {
    int n = (int)w.size();
    int C0 = 0;
    for (int i = 0; i < n; i++) if (w[i] != w[(i+1)%n]) C0++;
    for (int i = 0; i < n; i++) {
        int j = (i + 1) % n;
        if (w[i] / 2 == w[j] / 2) continue;
        Word v = w;
        swap(v[i], v[j]);
        if (!is_simple_closed(v)) continue;
        // Valid 1-square corner flip!
        if (has_spur_or_5box(v)) return true; // flip_shortens (Lean theorem)!
        int C1 = 0;
        for (int k = 0; k < n; k++) if (v[k] != v[(k+1)%n]) C1++;
        if (C1 < C0) return true; // reduces C at same knot type & length!
    }
    return false;
}

static Word parse_w(const string &s) {
    Word w;
    for (char c : s) w.push_back((int)(strchr(LT, c) - LT));
    return w;
}
static string to_str(const Word &w) {
    string s;
    for (int c : w) s += LT[c];
    return s;
}

static bool fixed_len_move(mt19937_64 &rng, Word &w) {
    int n = (int)w.size();
    int op = (int)(rng() % 3);
    Word v;
    if (op == 0) {
        int k = 2 + (int)(rng() % 4);
        int i0 = (int)(rng() % n);
        v.resize(n);
        for (int j = 0; j < n; j++) v[j] = w[(i0 + j) % n];
        shuffle(v.begin(), v.begin() + k, rng);
    } else if (op == 1) {
        // Swap two random non-adjacent edges anywhere in w! (Preserves sum of edge vectors = (0,0,0) AND preserves exact length n!)
        int i = (int)(rng() % n), j = (int)(rng() % n);
        if (i == j || w[i] == w[j]) return false;
        v = w;
        swap(v[i], v[j]);
    } else {
        // Delete (d, -d) pair and insert (d2, -d2) pair at random non-adjacent positions -> exact length n!
        int i0 = (int)(rng() % n);
        int d = w[i0];
        vector<int> cands;
        for (int j = 0; j < n; j++) if (j != i0 && w[j] == (d ^ 1)) cands.push_back(j);
        if (cands.empty()) return false;
        int i1 = cands[rng() % cands.size()];
        Word tmp;
        for (int j = 0; j < n; j++) if (j != i0 && j != i1) tmp.push_back(w[j]);
        int m = (int)tmp.size();
        int p0 = (int)(rng() % m), k = 2 + (int)(rng() % (m - 3));
        int d2 = (int)(rng() % 6);
        for (int j = 0; j < m; j++) {
            if (j == p0) v.push_back(d2);
            if (j == (p0 + k) % m) v.push_back(d2 ^ 1);
            v.push_back(tmp[j]);
        }
        if ((int)v.size() != n) return false;
    }
    if (has_spur_or_5box(v) || !is_simple_closed(v)) return false;
    w.swap(v);
    return true;
}

// Grow seed cleanly to exact targetL
static Word grow_to(mt19937_64 &rng, Word w, int targetL) {
    int guard = 0;
    while ((int)w.size() < targetL && guard++ < 100000) {
        int n = (int)w.size();
        int i0 = (int)(rng() % n), k = 2 + (int)(rng() % min(6, n - 2));
        int d = (int)(rng() % 6);
        Word v;
        for (int j = 0; j < n; j++) {
            if (j == i0) v.push_back(d);
            if (j == (i0 + k) % n) v.push_back(d ^ 1);
            v.push_back(w[j]);
        }
        if ((int)v.size() == n + 2 && !has_spur_or_5box(v) && is_simple_closed(v)) w.swap(v);
    }
    return w;
}

int main() {
    MF mf;
    // Test strictly fixed lengths L = 20, 22, 24, 30, 40, 56, 80, 108!
    for (int L : {20, 22, 24, 30, 40, 56, 80, 108}) {
        double max_sum_all = -1e9, max_min_all = -1e9;
        double max_sum_nf  = -1e9, max_min_nf  = -1e9;
        string best_s_all, best_m_all, best_s_nf;
        int b_w4_all[3]={0,0,0}, b_w4_min[3]={0,0,0}, b_w4_nf[3]={0,0,0};
        long acc = 0;
        for (int mode = 0; mode < 2; mode++) { // 0=SUM, 1=MIN
            for (int run = 0; run < 2; run++) {
                mt19937_64 rng(9991 + L * 53 + mode * 17 + run * 701);
                Word base = parse_w(L == 22 ? "dsseunednnuusssdennwww" : (L >= 24 ? "wwwdsseennnuusswdddeeuun" : "eeennwwwsueeddwwsu"));
                if ((int)base.size() < L) base = grow_to(rng, base, L);
                if ((int)base.size() != L) continue;
                int w4[3];
                auto eval_w = [&](const Word &x, int out[3]) -> bool {
                    for (int a = 0; a < 3; a++) {
                        out[a] = W4_true(mf, x, a, 2);
                        if (out[a] < 0) return false;
                    }
                    return true;
                };
                if (!eval_w(base, w4)) continue;
                double cur_sc = (mode == 0) ? ((w4[0]+w4[1]+w4[2])/4.0 - (0.75*L - 3.0)) : (min({w4[0],w4[1],w4[2]})/4.0 - (0.25*L - 1.0));
                auto t0 = chrono::steady_clock::now();
                uniform_real_distribution<double> uni(0.0, 1.0);
                while (true) {
                    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                    if (el > 1.3) break;
                    Word nxt = base;
                    if (!fixed_len_move(rng, nxt)) continue;
                    int nw4[3];
                    if (!eval_w(nxt, nw4)) continue;
                    double se = (nw4[0]+nw4[1]+nw4[2])/4.0 - (0.75*L - 3.0);
                    double me = min({nw4[0],nw4[1],nw4[2]})/4.0 - (0.25*L - 1.0);
                    double nsc = (mode == 0) ? se : me;
                    double temp = 0.40 * (1.0 - el / 1.3) + 0.04;
                    if (nsc >= cur_sc || uni(rng) < exp((nsc - cur_sc) / temp)) {
                        base.swap(nxt); cur_sc = nsc; acc++;
                        if (se > max_sum_all) { max_sum_all = se; best_s_all = to_str(base); memcpy(b_w4_all, nw4, 12); }
                        if (me > max_min_all) { max_min_all = me; best_m_all = to_str(base); memcpy(b_w4_min, nw4, 12); }
                        if (!has_flip_shorten_or_C_reduce(base)) {
                            if (se > max_sum_nf) { max_sum_nf = se; best_s_nf = to_str(base); memcpy(b_w4_nf, nw4, 12); }
                            if (me > max_min_nf) max_min_nf = me;
                        }
                    }
                }
            }
        }
        printf("FIXED L=%3d acc=%6ld | ALL: max_SUM_exc=%+6.2f [%.1f,%.1f,%.1f] max_MIN_exc=%+6.2f [%.1f,%.1f,%.1f] | 1-FLIP-NF: max_SUM_exc=%+6.2f max_MIN_exc=%+6.2f\n",
               L, acc, max_sum_all, b_w4_all[0]/4.0, b_w4_all[1]/4.0, b_w4_all[2]/4.0,
               max_min_all, b_w4_min[0]/4.0, b_w4_min[1]/4.0, b_w4_min[2]/4.0,
               max_sum_nf, max_min_nf);
        if (max_min_all > 0.01) printf("   MIN VIOL: %s\n", best_m_all.c_str());
        if (max_sum_all > 3.01) printf("   SUM > 3L/4 VIOL: %s\n", best_s_all.c_str());
        if (max_sum_nf > 0.01)  printf("   1-FLIP-NF SUM > 3L/4-3: %s\n", best_s_nf.c_str());
        fflush(stdout);
    }
    return 0;
}
