// band_search: simulated annealing for violations of (T) and (T1) on knotted polygons.
// Moves: the three square moves (length 0, +2, -2), which keep the knot type; a move is
// accepted only if the new polygon is simple (its vertices are distinct).
// Objective: E16 = 16*(S(P) - (3L/4 - 2)) = S16 - (12L - 32).  Violation of (T) iff E16 > 0.
// Admissible polygon: no cyclic window "a,b,-a" and no cyclic window "a,b,c,-a,-b" with three axes.
// Also tracks T1: E1 = min_ax (4*BEST4) - (L - 4), violation iff E1 > 0.
//
// usage: band_search <polygon_file> <knot_index_or_all> <runs> <iters> <seed0> <Ladd> <Lmin> <T0> <T1> <outprefix>
//   Ladd: length cap is L0 + Ladd (Ladd < 0 means no cap beyond Lmax=L0+30 with Lmin=4).
#include "band_eval.hpp"
#include <random>

static inline int inv(int c) { return c ^ 1; }
static inline int axisOf(int c) { return c / 2; }

static bool admissible(const vector<int> &w) {
    int n = w.size();
    for (int i = 0; i < n; i++) {
        if (n >= 3 && w[(i + 2) % n] == inv(w[i]) && axisOf(w[(i + 1) % n]) != axisOf(w[i])) return false;
    }
    for (int i = 0; i < n && n >= 5; i++) {
        int a = w[i], b = w[(i + 1) % n], c = w[(i + 2) % n];
        if (w[(i + 3) % n] == inv(a) && w[(i + 4) % n] == inv(b)) {
            int xa = axisOf(a), xb = axisOf(b), xc = axisOf(c);
            if (xa != xb && xb != xc && xa != xc) return false;
        }
    }
    return true;
}

static bool simple(const vector<int> &w) {
    int n = w.size();
    static const int D[6][3] = {{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
    vector<long long> v; v.reserve(n);
    long long x = 0, y = 0, z = 0;
    for (int i = 0; i < n; i++) {
        v.push_back(((x + 512) * 1024 + (y + 512)) * 1024 + (z + 512));
        x += D[w[i]][0]; y += D[w[i]][1]; z += D[w[i]][2];
    }
    sort(v.begin(), v.end());
    for (int i = 1; i < n; i++) if (v[i] == v[i - 1]) return false;
    return true;
}

// Rotate so that position i becomes 0.
static vector<int> rot(const vector<int> &w, int i) {
    int n = w.size(); vector<int> r(n);
    for (int k = 0; k < n; k++) r[k] = w[(i + k) % n];
    return r;
}

// Propose a square move.  Returns false if none applies at this position.
static bool propose(const vector<int> &w, mt19937_64 &rng, vector<int> &out) {
    int n = w.size();
    int i = rng() % n;
    int type = rng() % 3;          // 0: 1->3 (+2),  1: 2->2 (0),  2: 3->1 (-2)
    vector<int> r = rot(w, i);
    if (type == 0) {
        int a = r[0];
        int ax = axisOf(a);
        int f = (int)(rng() % 4);
        int fl = 0; int ff = -1;
        for (int c = 0; c < 6; c++) if (axisOf(c) != ax) { if (fl == f) { ff = c; break; } fl++; }
        out.clear(); out.push_back(ff); out.push_back(a); out.push_back(inv(ff));
        for (int k = 1; k < n; k++) out.push_back(r[k]);
    } else if (type == 1) {
        int a = r[0], b = r[1];
        if (axisOf(a) == axisOf(b)) return false;
        out.clear(); out.push_back(b); out.push_back(a);
        for (int k = 2; k < n; k++) out.push_back(r[k]);
    } else {
        int a = r[0], b = r[1], c = r[2];
        if (c != inv(a) || axisOf(b) == axisOf(a) || n < 6) return false;
        out.clear(); out.push_back(b);
        for (int k = 3; k < n; k++) out.push_back(r[k]);
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc < 11) { fprintf(stderr, "usage: see header\n"); return 1; }
    string pfile = argv[1], which = argv[2];
    int runs = atoi(argv[3]); long long iters = atoll(argv[4]);
    unsigned long long seed0 = strtoull(argv[5], 0, 10);
    int Ladd = atoi(argv[6]); int Lmin = atoi(argv[7]);
    double T0 = atof(argv[8]), T1 = atof(argv[9]);
    string outp = argv[10];
    FILE *fr = fopen((outp + "_runs.csv").c_str(), "a");
    FILE *fl = fopen((outp + "_perlen.csv").c_str(), "a");
    FILE *fw = fopen((outp + "_words.txt").c_str(), "a");
    if (!fr || !fl || !fw) { fprintf(stderr, "cannot open output\n"); return 1; }

    ifstream f(pfile); string line; int idx = -1;
    while (getline(f, line)) {
        istringstream is(line); vector<string> tok; string t;
        while (is >> t) tok.push_back(t);
        string word; for (auto &x : tok) if (x.size() >= 4 && x.find_first_not_of("ewnsud") == string::npos) { word = x; break; }
        if (word.empty()) continue;
        idx++;
        if (which != "all" && which != to_string(idx)) continue;
        vector<int> w0; parse_word(word, w0);
        int L0 = w0.size();
        int Lcap = (Ladd < 0) ? L0 + 30 : L0 + Ladd;
        int Lmin_eff = (Lmin < 0) ? L0 : Lmin;   // Lmin < 0: keep L = L0 exactly if Ladd = 0
        for (int run = 0; run < runs; run++) {
            unsigned long long seed = seed0 * 1000003ULL + (unsigned long long)idx * 131ULL + run;
            mt19937_64 rng(seed);
            vector<int> w = w0;
            BandOut o; band_eval(w, o);
            ll E = o.S16 - (12LL * (ll)w.size() - 32);
            ll bestAdm = LLONG_MIN, bestAll = LLONG_MIN, bestT1 = LLONG_MIN;
            int bestAdmL = 0; vector<int> bestAdmW;
            (void)0;
            vector<ll> perLenBest(Lcap + 2, LLONG_MIN);
            long long acc = 0;
            // the starting polygon is a candidate too
            if (admissible(w)) {
                bestAdm = E; bestAdmL = (int)w.size(); bestAdmW = w;
                perLenBest[w.size()] = E;
                bestT1 = min(o.Bsum[0], min(o.Bsum[1], o.Bsum[2])) - ((ll)w.size() - 4);
            }
            bestAll = E;
            vector<int> nw;
            for (long long it = 0; it < iters; it++) {
                double frac = (double)it / iters;
                double T = T0 * pow(T1 / T0, frac);
                if (!propose(w, rng, nw)) continue;
                int Ln = nw.size();
                if (Ln < Lmin_eff || Ln > Lcap) continue;
                if (!simple(nw)) continue;
                BandOut o2;
                if (!band_eval(nw, o2)) continue;
                ll En = o2.S16 - (12LL * Ln - 32);
                if (En >= E || exp((double)(En - E) / T) > uniform_real_distribution<double>(0, 1)(rng)) {
                    w = nw; E = En; o = o2; acc++;
                    ll mb = min(o.Bsum[0], min(o.Bsum[1], o.Bsum[2]));
                    ll e1 = mb - (Ln - 4);
                    bool adm = admissible(w);
                    if (En > bestAll) bestAll = En;
                    if (adm) {
                        if (e1 > bestT1) bestT1 = e1;
                        if (En > bestAdm) { bestAdm = En; bestAdmL = Ln; bestAdmW = w; }
                        if (En > perLenBest[Ln]) perLenBest[Ln] = En;
                    }
                }
            }
            // The starting polygon itself (equality or not)
            fprintf(fr, "%s,%d,%llu,%d,%lld,%d,%lld,%lld,%lld,%lld\n", tok[0].c_str(), L0, seed, (int)bestAdmL,
                    bestAdm == LLONG_MIN ? 0LL : bestAdm, Lcap, bestAll == LLONG_MIN ? 0LL : bestAll,
                    bestT1 == LLONG_MIN ? 0LL : bestT1, acc, iters);
            for (int L = 4; L <= Lcap; L++) if (perLenBest[L] != LLONG_MIN)
                fprintf(fl, "%s,%d,%d,%lld\n", tok[0].c_str(), L0, L, perLenBest[L]);
            if (bestAdm != LLONG_MIN) fprintf(fw, "%s,%d,%lld,%s\n", tok[0].c_str(), bestAdmL, bestAdm, word_str(bestAdmW).c_str());
            fflush(fr); fflush(fl); fflush(fw);
        }
    }
    fclose(fr); fclose(fl); fclose(fw);
    return 0;
}
