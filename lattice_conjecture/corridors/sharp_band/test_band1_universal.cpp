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
struct St { int t, s, z2, line, lo, hi; bool is_jog; int k1, k2; };

static int solve_clamped(MF &mf, const vector<St> &S, const vector<int> &tau2,
                         const vector<pair<int,int>> &con, int sg,
                         const vector<int> &lo2, const vector<int> &hi2) {
    int m = (int)S.size();
    // Start all H[i] = lo2[i]! Since I_{p,g}(z) satisfies dz>=2 automatically and lo2[b] - lo2[a] >= 1 for ALL crossings (even dz=1!),
    // wait: check lo2[b] - lo2[a] at dz = 1!
    // At dz = 1 (z_b = z_a + 1):
    //   If both unmatched: lo2[b] - lo2[a] = (z_a+1+p+g) - (z_a+p+g) = +1 >= 1!
    //   If both matched:
    //     g = +1: lo2[a] = z_a + p, lo2[b] = z_a + 1 + p => lo2[b] - lo2[a] = +1 >= 1!
    //     g = -1: lo2[a] = z_a + p - 2, lo2[b] = z_a + 1 + p - 2 => lo2[b] - lo2[a] = +1 >= 1!
    //   And for jogs: lo2[jog] = max_below + 1, and lo2[above] >= min_above >= hi2[jog] + 1 >= lo2[jog] + 1!
    // SO H = lo2 IS **ALWAYS 100% FEASIBLE AT THE START WITH ZERO REPAIR LOOP**!!
    vector<int> H = lo2;
    auto cost = [&]() {
        int c = 0;
        for (int j = 0; j < m; j++) c += abs(H[(j + 1) % m] - H[j] - sg * tau2[j]);
        return c;
    };
    int cur = cost();
    int fails = 0, dir = 2;
    const int INF = 10000000;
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
            if (dir > 0) { if (g - dir < 1) mf.add(c.first, c.second, INF); }
            else         { if (g + dir < 1) mf.add(c.second, c.first, INF); }
        }
        for (int i = 0; i < m; i++) {
            if (dir > 0 && H[i] + dir > hi2[i]) mf.add(i, t, INF);
            if (dir < 0 && H[i] + dir < lo2[i]) mf.add(i, t, INF);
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
    return cur; // equals 4 * single_structure_cost!
}

// Returns {16 * MEAN4, 4 * BEST4} for axis ax!
static pair<int,int> band1_ax(MF &mf, const Word &w, int ax) {
    int n = (int)w.size(), h = (ax + 1) % 3, k = (ax + 2) % 3;
    int r = 0;
    while (r < n && w[r] / 2 == w[(r + n - 1) % n] / 2) r++;
    if (r == n) return {-1, -1};
    bool has_h = false, has_k = false, has_ax = false;
    for (int c : w) {
        if (c/2 == h) has_h = true;
        else if (c/2 == k) has_k = true;
        else has_ax = true;
    }
    if (!has_h || !has_k || !has_ax) return {-1, -1};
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
    if (m0 < 2) return {-1, -1};
    vector<St> S; vector<int> tau2;
    for (int j = 0; j < m0; j++) {
        auto &a = raw[j], &b = raw[(j + 1) % m0];
        S.push_back({a.t, a.s, a.z2, a.line, a.lo, a.hi, false, 0, 0});
        if (a.t == b.t) {
            if (a.s == b.s) tau2.push_back(0);
            else {
                int jt = 1 - a.t, jc = (jt == 0) ? h : k, je = (jt == 0) ? k : h;
                tau2.push_back(1);
                S.push_back({jt, 1, (a.z2 + b.z2) / 2, a.q[je], a.q[jc], a.q[jc], true, min(a.z2,b.z2)/2, max(a.z2,b.z2)/2});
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

    int sum_p = 0, sum_m = 0, min_p = 1e9, min_m = 1e9;
    vector<int> lo2(m), hi2(m);
    for (int par = 0; par < 2; par++) {
        for (int g : {1, -1}) {
            for (int i = 0; i < m; i++) {
                if (!S[i].is_jog) {
                    int kz = S[i].z2 / 2;
                    bool mat = ((S[i].t == 0 && ((kz + par) & 1) == 0) || (S[i].t == 1 && ((kz + par) & 1) != 0));
                    if (mat) {
                        int a = kz + par, b = kz + par + 2 * g;
                        lo2[i] = min(a, b); hi2[i] = max(a, b);
                    } else {
                        lo2[i] = hi2[i] = kz + par + g;
                    }
                } else {
                    int k1 = S[i].k1, k2 = S[i].k2, tp = 1 - S[i].t;
                    int max_b = -1e9, min_a = 1e9;
                    for (int kz : {k1 - 1, k1 - 2}) {
                        bool mat = ((tp == 0 && ((kz + par) & 1) == 0) || (tp == 1 && ((kz + par) & 1) != 0));
                        int hm = mat ? max(kz + par, kz + par + 2 * g) : (kz + par + g);
                        max_b = max(max_b, hm);
                    }
                    for (int kz : {k2 + 1, k2 + 2}) {
                        bool mat = ((tp == 0 && ((kz + par) & 1) == 0) || (tp == 1 && ((kz + par) & 1) != 0));
                        int hm = mat ? min(kz + par, kz + par + 2 * g) : (kz + par + g);
                        min_a = min(min_a, hm);
                    }
                    lo2[i] = max_b + 1; hi2[i] = min_a - 1;
                }
            }
            int vp = solve_clamped(mf, S, tau2, con, +1, lo2, hi2);
            int vm = solve_clamped(mf, S, tau2, con, -1, lo2, hi2);
            sum_p += vp; sum_m += vm;
            min_p = min(min_p, vp); min_m = min(min_m, vm);
        }
    }
    return {sum_p + sum_m, min_p + min_m}; // {16 * MEAN4, 4 * BEST4}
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

static Word parse_w(const string &s) { Word w; for (char c : s) w.push_back((int)(strchr(LT, c) - LT)); return w; }
static string to_str(const Word &w) { string s; for (int c : w) s += LT[c]; return s; }

struct ExhaustiveBand {
    int L; Word w; vector<array<int,3>> pts; MF mf;
    long cnt = 0;
    double max_m4_sum_exc = -1e9, max_b4_sum_exc = -1e9, max_b4_min_exc = -1e9, max_m4_min_exc = -1e9;
    string wm4, wb4;
    void dfs(int idx, bool hy, bool hz) {
        auto &cur = pts[idx];
        int rem = L - idx, dist = abs(cur[0]) + abs(cur[1]) + abs(cur[2]);
        if (dist > rem || ((rem - dist) & 1)) return;
        if (idx == L) {
            if (!hy || !hz || bad_wrap_spur_5box(w)) return;
            cnt++;
            int m16[3], b4[3];
            for (int a = 0; a < 3; a++) {
                auto pr = band1_ax(mf, w, a);
                if (pr.first < 0) return;
                m16[a] = pr.first; b4[a] = pr.second;
            }
            double m4_s = (m16[0]+m16[1]+m16[2])/16.0 - (0.75*L - 3.0);
            double b4_s = (b4[0]+b4[1]+b4[2])/4.0 - (0.75*L - 3.0);
            double m4_mn = min({m16[0],m16[1],m16[2]})/16.0 - (0.25*L - 1.0);
            double b4_mn = min({b4[0],b4[1],b4[2]})/4.0 - (0.25*L - 1.0);
            if (m4_s > max_m4_sum_exc) { max_m4_sum_exc = m4_s; wm4 = to_str(w); }
            if (b4_s > max_b4_sum_exc) { max_b4_sum_exc = b4_s; wb4 = to_str(w); }
            max_m4_min_exc = max(max_m4_min_exc, m4_mn);
            max_b4_min_exc = max(max_b4_min_exc, b4_mn);
            return;
        }
        for (int c = 0; c < 6; c++) {
            if (idx == 0 && c != 0) continue;
            if (!hy && c >= 3) continue;
            if (hy && !hz && c == 5) continue;
            if (idx >= 1 && c == (w[idx-1]^1)) continue;
            if (idx >= 2 && c == (w[idx-2]^1)) continue;
            if (idx >= 4) {
                int a0=w[idx-4],a1=w[idx-3],a2=w[idx-2],a3=w[idx-1],a4=c;
                if (a0/2!=a1/2 && a0/2!=a2/2 && a1/2!=a2/2 && a3==(a0^1) && a4==(a1^1)) continue;
            }
            array<int,3> q = {cur[0]+DX[c][0], cur[1]+DX[c][1], cur[2]+DX[c][2]};
            if (idx + 1 < L) {
                bool hit = false;
                for (int j = 0; j <= idx; j++) if (pts[j] == q) { hit = true; break; }
                if (hit) continue;
            } else if (q != array<int,3>{0,0,0}) continue;
            w[idx] = c; pts[idx+1] = q;
            dfs(idx+1, hy || (c/2==1), hz || (c/2==2));
        }
    }
    void run(int len) {
        L = len; w.assign(L,0); pts.assign(L+1,{0,0,0}); cnt = 0;
        max_m4_sum_exc = max_b4_sum_exc = max_b4_min_exc = max_m4_min_exc = -1e9;
        dfs(0, false, false);
        printf("EXHAUSTIVE BAND1 L=%2d (%6ld polys): MEAN4 sum_exc=%+6.3f min_exc=%+6.3f | BEST4 sum_exc=%+6.3f min_exc=%+6.3f (%s)\n",
               L, cnt, max_m4_sum_exc, max_m4_min_exc, max_b4_sum_exc, max_b4_min_exc, wb4.c_str());
        fflush(stdout);
    }
};

static bool fixed_len_move(mt19937_64 &rng, Word &w) {
    int n = (int)w.size(), op = (int)(rng() % 3);
    Word v;
    if (op == 0) {
        int k = 2 + (int)(rng() % 4), i0 = (int)(rng() % n);
        v.resize(n);
        for (int j = 0; j < n; j++) v[j] = w[(i0 + j) % n];
        shuffle(v.begin(), v.begin() + k, rng);
    } else if (op == 1) {
        int i = (int)(rng() % n), j = (int)(rng() % n);
        if (i == j || w[i] == w[j]) return false;
        v = w; swap(v[i], v[j]);
    } else {
        int i0 = (int)(rng() % n), d = w[i0];
        vector<int> cands;
        for (int j = 0; j < n; j++) if (j != i0 && w[j] == (d ^ 1)) cands.push_back(j);
        if (cands.empty()) return false;
        int i1 = cands[rng() % cands.size()];
        Word tmp;
        for (int j = 0; j < n; j++) if (j != i0 && j != i1) tmp.push_back(w[j]);
        int m = (int)tmp.size(), p0 = (int)(rng() % m), k = 2 + (int)(rng() % (m - 3)), d2 = (int)(rng() % 6);
        for (int j = 0; j < m; j++) {
            if (j == p0) v.push_back(d2);
            if (j == (p0 + k) % m) v.push_back(d2 ^ 1);
            v.push_back(tmp[j]);
        }
        if ((int)v.size() != n) return false;
    }
    if (bad_wrap_spur_5box(v) || !is_simple_closed(v)) return false;
    w.swap(v);
    return true;
}

static Word grow_to(mt19937_64 &rng, Word w, int targetL) {
    int guard = 0;
    while ((int)w.size() < targetL && guard++ < 100000) {
        int n = (int)w.size(), i0 = (int)(rng() % n), k = 2 + (int)(rng() % min(6, n - 2)), d = (int)(rng() % 6);
        Word v;
        for (int j = 0; j < n; j++) {
            if (j == i0) v.push_back(d);
            if (j == (i0 + k) % n) v.push_back(d ^ 1);
            v.push_back(w[j]);
        }
        if ((int)v.size() == n + 2 && !bad_wrap_spur_5box(v) && is_simple_closed(v)) w.swap(v);
    }
    return w;
}

int main() {
    MF mf;
    // Sanity check 3_1 against Python!
    Word w31 = parse_w("wwwdsseennnuusswdddeeuun");
    auto p0 = band1_ax(mf, w31, 0);
    printf("Sanity 3_1 ax=0: MEAN4=%.3f, BEST4=%.3f\n", p0.first/16.0, p0.second/4.0);
    fflush(stdout);

    ExhaustiveBand ex;
    for (int L : {12, 14, 16}) ex.run(L);

    for (int L : {18, 20, 22, 24, 30, 44, 64}) {
        double m4_se = -1e9, b4_se = -1e9, m4_me = -1e9, b4_me = -1e9;
        long acc = 0;
        for (int mode = 0; mode < 2; mode++) {
            mt19937_64 rng(4242 + L * 37 + mode * 91);
            Word base = parse_w(L == 22 ? "dsseunednnuusssdennwww" : (L >= 24 ? "wwwdsseennnuusswdddeeuun" : "eeennwwwsueeddwwsu"));
            if ((int)base.size() < L) base = grow_to(rng, base, L);
            if ((int)base.size() != L) continue;
            auto sc_fn = [&](const Word &x, double &ms, double &bs, double &mm, double &bm) -> bool {
                int m16[3], b4[3];
                for (int a = 0; a < 3; a++) {
                    auto pr = band1_ax(mf, x, a);
                    if (pr.first < 0) return false;
                    m16[a] = pr.first; b4[a] = pr.second;
                }
                ms = (m16[0]+m16[1]+m16[2])/16.0 - (0.75*L - 3.0);
                bs = (b4[0]+b4[1]+b4[2])/4.0 - (0.75*L - 3.0);
                mm = min({m16[0],m16[1],m16[2]})/16.0 - (0.25*L - 1.0);
                bm = min({b4[0],b4[1],b4[2]})/4.0 - (0.25*L - 1.0);
                return true;
            };
            double ms, bs, mm, bm;
            if (!sc_fn(base, ms, bs, mm, bm)) continue;
            double cur = (mode == 0) ? ms : bm;
            auto t0 = chrono::steady_clock::now();
            uniform_real_distribution<double> uni(0.0, 1.0);
            while (true) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                if (el > 1.2) break;
                Word nxt = base;
                if (!fixed_len_move(rng, nxt)) continue;
                double nms, nbs, nmm, nbm;
                if (!sc_fn(nxt, nms, nbs, nmm, nbm)) continue;
                double nsc = (mode == 0) ? nms : nbm;
                double temp = 0.35 * (1.0 - el / 1.2) + 0.04;
                if (nsc >= cur || uni(rng) < exp((nsc - cur) / temp)) {
                    base.swap(nxt); cur = nsc; acc++;
                    m4_se = max(m4_se, nms); b4_se = max(b4_se, nbs);
                    m4_me = max(m4_me, nmm); b4_me = max(b4_me, nbm);
                }
            }
        }
        printf("SA BAND1 L=%2d (acc=%5ld): MEAN4 sum_exc=%+6.3f min_exc=%+6.3f | BEST4 sum_exc=%+6.3f min_exc=%+6.3f\n",
               L, acc, m4_se, m4_me, b4_se, b4_me);
        fflush(stdout);
    }
    return 0;
}
