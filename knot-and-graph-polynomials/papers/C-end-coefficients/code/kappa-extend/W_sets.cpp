// Used for: programs F and G: Theorem thm:twelve and Remark rem:thirteen.
// Build and run: see README.md of the folder code.
// Compares two lists of graphs up to isomorphism (test of W_extend.cpp). usage: W_sets t FILE1... -- FILE2...     only graphs with |f| >= t are compared
#define main main_of_W_extend
#include "W_extend.cpp"
#undef main
int main(int c, char** v) { long t = atol(v[1]); vector<string> n[2]; int s = 0; for (int i = 2; i < c; i++) if (string(v[i]) == "--") s = 1; else n[s].push_back(v[i]);
    Bag b[2]; map<string, int> count; for (int k = 0; k < 2; k++) for (auto& x : load(n[k])) if (x.f >= t && b[k].add(x.g) && !k) count[to_string(x.m) + "," + to_string(x.n) + " |f|=" + to_string(x.f)]++;
    int only[2] = {0, 0}; for (int k = 0; k < 2; k++) for (auto& [h, w] : b[k].all) for (auto& i : w) only[k] += !b[1 - k].has(i.g);
    printf("|f| >= %ld: first %d, second %d graphs up to isomorphism; only in the first %d, only in the second %d\n", t, b[0].size, b[1].size, only[0], only[1]); for (auto& [k, x] : count) printf("  %s: %d\n", k.c_str(), x); }
