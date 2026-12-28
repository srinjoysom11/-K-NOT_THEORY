// Stress-test Width-1 Band I_{p,g}(z) on dense Hamiltonian cycles of 2A x 2B x 2C boxes
// (where C/L approaches 0.80 - 0.95 and net drift is ZERO!) filtered/cleaned of spurs & 5-boxes!
#include <bits/stdc++.h>
using namespace std;

// Include exact band1_ax from test_band1_universal.cpp via header-style paste:
static const int DX[6][3] = {{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
static const char* LT = "ewnsud";
typedef vector<int> Word;

struct MF {
    struct E { int t, c, r; };
    vector<vector<E>> g; vector<int> lv, it; int n;
    void init(int N) { n=N; if((int)g.size()<N)g.resize(N); for(int i=0;i<N;i++)g[i].clear(); lv.resize(N); it.resize(N); }
    void add(int a,int b,int c,int d=0){ g[a].push_back({b,c,(int)g[b].size()}); g[b].push_back({a,d,(int)g[a].size()-1}); }
    int dfs(int u,int t,int f){ if(u==t)return f; for(int&i=it[u];i<(int)g[u].size();i++){ E&e=g[u][i]; if(e.c>0&&lv[e.t]==lv[u]+1){ int d=dfs(e.t,t,min(f,e.c)); if(d){e.c-=d;g[e.t][e.r].c+=d;return d;} } } return 0; }
    int flow(int s,int t){ int F=0; for(;;){ fill(lv.begin(),lv.begin()+n,-1); lv[s]=0; vector<int>q{s}; for(size_t i=0;i<q.size();i++)for(auto&e:g[q[i]])if(e.c>0&&lv[e.t]<0){lv[e.t]=lv[q[i]]+1;q.push_back(e.t);} if(lv[t]<0)return F; fill(it.begin(),it.begin()+n,0); int f; while((f=dfs(s,t,1000000000)))F+=f; } }
};
struct RawSt { int t, s, z2, p[3], q[3], line, lo, hi; };
struct St { int t, s, z2, line, lo, hi; bool is_jog; int k1, k2; };

static int solve_clamped(MF &mf, const vector<St> &S, const vector<int> &tau2, const vector<pair<int,int>> &con, int sg, const vector<int> &lo2, const vector<int> &hi2) {
    int m = (int)S.size(); vector<int> H = lo2;
    auto cost = [&]() { int c = 0; for (int j = 0; j < m; j++) c += abs(H[(j + 1) % m] - H[j] - sg * tau2[j]); return c; };
    int cur = cost(), fails = 0, dir = 2; const int INF = 10000000;
    while (fails < 2) {
        mf.init(m + 2); int s = m, t = m + 1; vector<int> un(m, 0);
        for (int j = 0; j < m; j++) {
            int k = (j + 1) % m; if (k == j) continue;
            int d = H[k] - H[j] - sg * tau2[j], A = abs(d), B = abs(d + dir), C = abs(d - dir);
            un[j] += C - A; un[k] += A - C; int w = B + C - 2 * A; if (w > 0) mf.add(k, j, w);
        }
        for (auto &c : con) { int g = H[c.second] - H[c.first]; if (dir > 0) { if (g - dir < 1) mf.add(c.first, c.second, INF); } else { if (g + dir < 1) mf.add(c.second, c.first, INF); } }
        for (int i = 0; i < m; i++) { if (dir > 0 && H[i] + dir > hi2[i]) mf.add(i, t, INF); if (dir < 0 && H[i] - dir < lo2[i]) mf.add(i, t, INF); }
        int base = 0; for (int i = 0; i < m; i++) { if (un[i] < 0) { base += un[i]; mf.add(s, i, -un[i]); } else if (un[i] > 0) mf.add(i, t, un[i]); }
        int f = mf.flow(s, t);
        if (base + f < 0) { for (int i = 0; i < m; i++) if (mf.lv[i] >= 0) H[i] += dir; cur = cost(); fails = 0; }
        else { fails++; dir = -dir; }
    }
    return cur;
}

static pair<int,int> band1_ax(MF &mf, const Word &w, int ax) {
    int n = (int)w.size(), h = (ax + 1) % 3, k = (ax + 2) % 3, r = 0;
    while (r < n && w[r] / 2 == w[(r + n - 1) % n] / 2) r++;
    if (r == n) return {-1, -1};
    vector<RawSt> raw; int p[3] = {0, 0, 0}; bool brk = true;
    for (int i = 0; i < n; i++) {
        int c = w[(r + i) % n], a = c / 2, s = (c & 1) ? -1 : 1, q[3] = {p[0], p[1], p[2]}; q[a] += s;
        if (a != ax) {
            int t = (a == h) ? 0 : 1, co = a, ln = t ? h : k;
            if (!brk && !raw.empty() && raw.back().t == t) {
                raw.back().q[0]=q[0]; raw.back().q[1]=q[1]; raw.back().q[2]=q[2];
                raw.back().lo = min(raw.back().lo, q[co]); raw.back().hi = max(raw.back().hi, q[co]);
            } else {
                RawSt rs; rs.t=t; rs.s=s; rs.z2=2*p[ax];
                for(int u=0;u<3;u++){rs.p[u]=p[u];rs.q[u]=q[u];}
                rs.line=p[ln]; rs.lo=min(p[co],q[co]); rs.hi=max(p[co],q[co]); raw.push_back(rs);
            }
            brk = false;
        } else brk = true;
        p[0]=q[0]; p[1]=q[1]; p[2]=q[2];
    }
    int m0 = (int)raw.size(); if (m0 < 2) return {-1, -1};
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
    int m = (int)S.size(); vector<pair<int,int>> con;
    for (int i = 0; i < m; i++) if (S[i].t == 0)
        for (int j = 0; j < m; j++) if (S[j].t == 1 && S[i].z2 != S[j].z2) {
            if (j == (i + 1) % m || i == (j + 1) % m) continue;
            if (S[i].lo <= S[j].line && S[j].line <= S[i].hi && S[j].lo <= S[i].line && S[j].line <= S[j].hi)
                con.push_back(S[i].z2 < S[j].z2 ? make_pair(i, j) : make_pair(j, i));
        }
    int sum_p = 0, sum_m = 0, min_p = 1e9, min_m = 1e9; vector<int> lo2(m), hi2(m);
    for (int par = 0; par < 2; par++) for (int g : {1, -1}) {
        for (int i = 0; i < m; i++) {
            if (!S[i].is_jog) {
                int kz = S[i].z2 / 2;
                bool mat = ((S[i].t == 0 && ((kz + par) & 1) == 0) || (S[i].t == 1 && ((kz + par) & 1) != 0));
                if (mat) { int a = kz + par, b = kz + par + 2 * g; lo2[i] = min(a, b); hi2[i] = max(a, b); }
                else lo2[i] = hi2[i] = kz + par + g;
            } else {
                int k1 = S[i].k1, k2 = S[i].k2, tp = 1 - S[i].t, max_b = -1e9, min_a = 1e9;
                for (int kz : {k1 - 1, k1 - 2}) { bool mat = ((tp == 0 && ((kz + par) & 1) == 0) || (tp == 1 && ((kz + par) & 1) != 0)); max_b = max(max_b, mat ? max(kz+par, kz+par+2*g) : (kz+par+g)); }
                for (int kz : {k2 + 1, k2 + 2}) { bool mat = ((tp == 0 && ((kz + par) & 1) == 0) || (tp == 1 && ((kz + par) & 1) != 0)); min_a = min(min_a, mat ? min(kz+par, kz+par+2*g) : (kz+par+g)); }
                lo2[i] = max_b + 1; hi2[i] = min_a - 1;
            }
        }
        int vp = solve_clamped(mf, S, tau2, con, +1, lo2, hi2), vm = solve_clamped(mf, S, tau2, con, -1, lo2, hi2);
        sum_p += vp; sum_m += vm; min_p = min(min_p, vp); min_m = min(min_m, vm);
    }
    return {sum_p + sum_m, min_p + min_m};
}

static bool is_simple_closed(const Word &w) {
    long long x = 500, y = 500, z = 500; static vector<long long> keys; keys.clear();
    for (int c : w) { x += DX[c][0]; y += DX[c][1]; z += DX[c][2]; keys.push_back((x << 20) | (y << 10) | z); }
    if (x != 500 || y != 500 || z != 500) return false;
    sort(keys.begin(), keys.end());
    for (size_t i = 1; i < keys.size(); i++) if (keys[i] == keys[i-1]) return false;
    return true;
}

static bool bad_wrap_spur_5box(const Word &w) {
    int n = (int)w.size();
    for (int i = 0; i < n; i++) {
        if (w[(i + 1) % n] == (w[i] ^ 1) || w[(i + 2) % n] == (w[i] ^ 1)) return true;
        int a0=w[i],a1=w[(i+1)%n],a2=w[(i+2)%n],a3=w[(i+3)%n],a4=w[(i+4)%n];
        if (a0/2!=a1/2 && a0/2!=a2/2 && a1/2!=a2/2 && a3==(a0^1) && a4==(a1^1)) return true;
    }
    return false;
}

static Word clean_spurs_5boxes(Word w) {
    bool chg = true;
    while (chg && (int)w.size() >= 12) {
        chg = false; int n = (int)w.size();
        for (int i = 0; i < n; i++) {
            if (w[(i+1)%n] == (w[i]^1)) {
                Word v; for(int j=0;j<n;j++) if(j!=i && j!=(i+1)%n) v.push_back(w[j]);
                if (is_simple_closed(v)) { w.swap(v); chg = true; break; }
            }
            if (w[(i+2)%n] == (w[i]^1)) {
                Word v; for(int j=0;j<n;j++) if(j!=i && j!=(i+2)%n) v.push_back(w[j]);
                if (is_simple_closed(v)) { w.swap(v); chg = true; break; }
            }
        }
        if (chg) continue;
        for (int i = 0; i < n; i++) {
            int a0=w[i],a1=w[(i+1)%n],a2=w[(i+2)%n],a3=w[(i+3)%n],a4=w[(i+4)%n];
            if (a0/2!=a1/2 && a0/2!=a2/2 && a1/2!=a2/2 && a3==(a0^1) && a4==(a1^1)) {
                Word v; set<int> rem={i,(i+1)%n,(i+3)%n,(i+4)%n};
                for(int j=0;j<n;j++) if(!rem.count(j)) v.push_back(w[j]);
                if (is_simple_closed(v)) { w.swap(v); chg = true; break; }
            }
        }
    }
    return w;
}

// Generate random Hamiltonian cycle of 2A x 2B x 2C box (same algorithm as ham.py), then clean spurs & 5-boxes!
static Word gen_ham(int A, int B, int C, mt19937_64 &rng, int flips) {
    int NX = 2*A, NY = 2*B, NZ = 2*C, N = NX*NY*NZ;
    auto id = [&](int x, int y, int z) { return (x*NY + y)*NZ + z; };
    vector<set<int>> adj(N);
    auto link = [&](int u, int v) { adj[u].insert(v); adj[v].insert(u); };
    auto cut  = [&](int u, int v) { adj[u].erase(v); adj[v].erase(u); };
    int G[8][3] = {{0,0,0},{1,0,0},{1,1,0},{0,1,0},{0,1,1},{1,1,1},{1,0,1},{0,0,1}};
    for (int bx=0;bx<A;bx++) for (int by=0;by<B;by++) for (int bz=0;bz<C;bz++) {
        int pm[3]={0,1,2}; shuffle(pm, pm+3, rng);
        int fl[3]={(int)(rng()%2),(int)(rng()%2),(int)(rng()%2)};
        int cyc[8];
        for (int i=0;i<8;i++) {
            int p[3];
            for (int q=0;q<3;q++) p[q] = 2*(q==0?bx:q==1?by:bz) + (G[i][pm[q]] ^ fl[q]);
            cyc[i] = id(p[0],p[1],p[2]);
        }
        for (int i=0;i<8;i++) link(cyc[i], cyc[(i+1)%8]);
    }
    vector<int> label(N, -1);
    auto relabel = [&]() {
        fill(label.begin(), label.end(), -1); int k = 0;
        for (int s=0;s<N;s++) if (label[s]<0) {
            int cur=s, pr=-1;
            for (;;) {
                label[cur]=k;
                int nx = -1;
                for (int nb : adj[cur]) if (nb != pr) { nx = nb; break; }
                pr = cur; cur = nx;
                if (cur == s) break;
            }
            k++;
        }
        return k;
    };
    int k = relabel(), done = 0, it = 0;
    while ((done < flips || k > 1) && it++ < 150000) {
        int x = (int)(rng()%NX), y = (int)(rng()%NY), z = (int)(rng()%NZ);
        int u_ax = (int)(rng()%3), v_ax = (u_ax + 1 + (int)(rng()%2)) % 3;
        int p1[3]={x,y,z}, p2[3]={x,y,z}, p3[3]={x,y,z}, p4[3]={x,y,z};
        p2[u_ax]++; p3[u_ax]++; p3[v_ax]++; p4[v_ax]++;
        if (p3[0]>=NX || p3[1]>=NY || p3[2]>=NZ) continue;
        int a=id(p1[0],p1[1],p1[2]), b=id(p2[0],p2[1],p2[2]), c=id(p3[0],p3[1],p3[2]), d=id(p4[0],p4[1],p4[2]);
        if (adj[a].count(b) && adj[c].count(d) && !adj[a].count(d) && !adj[b].count(c)) {
            cut(a,b); cut(c,d); link(a,d); link(b,c);
            int k2 = relabel();
            if (k2 > max(k, 2)) { cut(a,d); cut(b,c); link(a,b); link(c,d); relabel(); }
            else { k = k2; done++; }
        }
    }
    if (k != 1) return {};
    vector<int> pts; int cur=0, pr=-1;
    for (;;) {
        pts.push_back(cur);
        int nx=-1; for (int nb : adj[cur]) if (nb != pr) { nx = nb; break; }
        pr = cur; cur = nx; if (cur == 0) break;
    }
    Word w;
    for (int i=0;i<N;i++) {
        int u = pts[i], v = pts[(i+1)%N];
        int ux=u/(NY*NZ), uy=(u/NZ)%NY, uz=u%NZ;
        int vx=v/(NY*NZ), vy=(v/NZ)%NY, vz=v%NZ;
        int dx=vx-ux, dy=vy-uy, dz=vz-uz;
        for (int c=0;c<6;c++) if (DX[c][0]==dx && DX[c][1]==dy && DX[c][2]==dz) w.push_back(c);
    }
    return clean_spurs_5boxes(w);
}

int main() {
    MF mf;
    for (auto [A,B,C] : vector<tuple<int,int,int>>{{2,2,2},{2,2,3},{2,3,3},{3,3,3}}) {
        mt19937_64 rng(12345 + A*100 + B*10 + C);
        int n_ok = 0, max_L = 0;
        double max_m4_over_34L = -1e9, max_b4_over_34L = -1e9, max_b4_min_exc = -1e9, max_C_dens = 0.0;
        double min_4save_minus_N1 = 1e9, min_4save_minus_2CL = 1e9;
        for (int t = 0; t < 250; t++) {
            Word w = gen_ham(A, B, C, rng, 80);
            if ((int)w.size() < 16 || bad_wrap_spur_5box(w)) continue;
            int m16[3], b4[3]; bool ok = true;
            for (int a=0;a<3;a++) { auto pr = band1_ax(mf, w, a); if (pr.first<0) ok=false; m16[a]=pr.first; b4[a]=pr.second; }
            if (!ok) continue;
            n_ok++; int L = (int)w.size(); max_L = max(max_L, L);
            int C_cnt = 0, N1_cnt = 0;
            for (int i=0;i<L;i++) {
                if (w[i] != w[(i+1)%L]) C_cnt++;
                if (w[i] != w[(i+L-1)%L] && w[i] != w[(i+1)%L]) N1_cnt++;
            }
            double mean4 = (m16[0]+m16[1]+m16[2])/16.0;
            double save4 = 4.0 * (0.5*(L + C_cnt) - mean4);
            min_4save_minus_N1  = min(min_4save_minus_N1,  save4 - N1_cnt);
            min_4save_minus_2CL = min(min_4save_minus_2CL, save4 - (2*C_cnt - L));
            max_C_dens = max(max_C_dens, (double)C_cnt / L);
            max_m4_over_34L = max(max_m4_over_34L, mean4 - 0.75*L);
            max_b4_over_34L = max(max_b4_over_34L, (b4[0]+b4[1]+b4[2])/4.0 - 0.75*L);
            max_b4_min_exc  = max(max_b4_min_exc,  min({b4[0],b4[1],b4[2]})/4.0 - (0.25*L - 1.0));
        }
        printf("Dense Box (%dx%dx%d) n=%3d maxL=%3d max(C/L)=%.3f | min(4Save-N1)=%+6.2f min(4Save-(2C-L))=%+6.2f | max(BEST4_min-(L/4-1))=%+6.2f\n",
               2*A, 2*B, 2*C, n_ok, max_L, max_C_dens, min_4save_minus_N1, min_4save_minus_2CL, max_b4_min_exc);
        fflush(stdout);
    }
    return 0;
}
