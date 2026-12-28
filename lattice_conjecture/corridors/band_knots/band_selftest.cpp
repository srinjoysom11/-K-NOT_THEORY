// Sanity tests: (a) cyclic invariance of S16 for all rotations of stored words; (b) timing.
#include "band_eval.hpp"
#include <chrono>
int main(int argc, char **argv) {
    ifstream f(argv[1]); string line; int nw = 0, bad = 0; ll maxS = -1e18; ll sumE = 0;
    long long evals = 0;
    auto t0 = chrono::steady_clock::now();
    while (getline(f, line)) {
        istringstream is(line); vector<string> tok; string t;
        while (is >> t) tok.push_back(t);
        string word; for (auto &x : tok) if (x.size() >= 12 && x.find_first_not_of("ewnsud") == string::npos) { word = x; break; }
        if (word.empty()) continue;
        vector<int> w; parse_word(word, w);
        BandOut o0; band_eval(w, o0); evals++;
        int n = w.size();
        for (int r = 1; r < n; r += 3) {   // several rotations
            vector<int> v(n); for (int i = 0; i < n; i++) v[i] = w[(i + r) % n];
            BandOut o; band_eval(v, o); evals++;
            if (o.S16 != o0.S16) { bad++; if (bad < 5) printf("rotation changes S16: %s r=%d\n", tok[0].c_str(), r); }
        }
        nw++;
        maxS = max(maxS, o0.S16 - (12LL * n - 32));
    }
    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("words=%d rotation_mismatch=%d max_E16_all_rotations_base=%lld evals=%lld time=%.3fs (%.1f us/eval)\n",
           nw, bad, maxS, evals, secs, 1e6 * secs / evals);
}
