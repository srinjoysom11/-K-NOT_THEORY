// band_check: read polygon file (lines "name alpha word" or with more columns; the word is the
// token of length >= 12 made of letters ewnsud) and print exact integer costs C for each word.
// Output per word:  name L ok C[ax][sgi][par][gi] (24 integers, order ax, sgi, par, gi)
#include "band_eval.hpp"
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: band_check polygons.txt\n"); return 1; }
    ifstream f(argv[1]);
    string line;
    while (getline(f, line)) {
        istringstream is(line);
        vector<string> tok; string t;
        while (is >> t) tok.push_back(t);
        string word, name = tok.empty() ? "" : tok[0];
        for (auto &x : tok) {
            if (x.size() >= 12 && x.find_first_not_of("ewnsud") == string::npos) { word = x; break; }
        }
        if (word.empty()) continue;
        vector<int> w;
        parse_word(word, w);
        BandOut o;
        bool ok = band_eval(w, o);
        printf("%s %d %d", name.c_str(), (int)w.size(), ok ? 1 : 0);
        for (int ax = 0; ax < 3; ax++)
            for (int sgi = 0; sgi < 2; sgi++)
                for (int par = 0; par < 2; par++)
                    for (int gi = 0; gi < 2; gi++)
                        printf(" %lld", ok ? o.C[ax][sgi][par][gi] : -1LL);
        printf("\n");
    }
    return 0;
}
