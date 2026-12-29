// Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
// Build and run: see D22_run.sh and README.md of the folder code.
// Writes all trees with n points (n odd) up to isomorphism, in the format that program C reads (Q_TREES), in a random order with a fixed seed.
// Method: all rooted trees as canonical level sequences (successor rule of Beyer and Hedetniemi); for odd n a tree has exactly one
// centroid, so the rooted trees whose root branches all have at most (n-1)/2 points represent every free tree exactly once.
// usage: D22_trees N > FILE
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
int main(int c, char** v) { int n = atoi(v[1]); if (n % 2 == 0) return 2; std::vector<int> L(n); for (int i = 0; i < n; i++) L[i] = i; std::vector<std::vector<signed char>> out; size_t rooted = 0;
    for (;;) { rooted++; int size = 0, most = 0; for (int i = 1; i < n; i++) { if (L[i] == 1) size = 0; most = std::max(most, ++size); }
        if (most <= (n - 1) / 2) out.push_back(std::vector<signed char>(L.begin(), L.end()));
        int p = n - 1; while (p > 0 && L[p] == 1) p--; if (p == 0) break; int q = p - 1; while (L[q] != L[p] - 1) q--; for (int i = p; i < n; i++) L[i] = L[i - (p - q)]; }
    fprintf(stderr, "points %d rooted %zu free %zu\n", n, rooted, out.size()); std::mt19937_64 g(22); std::shuffle(out.begin(), out.end(), g);
    printf("%zu\n", out.size()); for (auto& t : out) { int at[64]; for (int i = 0; i < n; i++) { at[t[i]] = i; if (i) printf("%d %d ", at[t[i] - 1], i); } puts(""); } }
