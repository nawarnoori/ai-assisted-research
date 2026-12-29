// Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
// Build and run: see D22_run.sh and README.md of the folder code.
// Compares D22_planar.hpp with Boost's planarity test: all graphs with 6 and 7 points, and random graphs with 8 to 21 points near the border.
#include "D22_planar.hpp"
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#include <cstdio>
#include <random>
#include <vector>
typedef boost::adjacency_list<boost::vecS, boost::vecS, boost::undirectedS> BG;
int main() { d22::LeftRight L; long all = 0, yes = 0, bad = 0; auto one = [&](int n, const uint32_t* a) { BG g(n); for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (a[i] >> j & 1) add_edge(i, j, g); bool p = boost::boyer_myrvold_planarity_test(g), q = L.planar(n, a); all++; yes += p; bad += p != q; return p; };
    for (int n = 6; n <= 7; n++) for (long s = 0; s < 1l << n * (n - 1) / 2; s++) { uint32_t a[32] = {0}; int b = 0; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++, b++) if (s >> b & 1) a[i] |= 1u << j, a[j] |= 1u << i; one(n, a); }
    printf("all labelled graphs with 6 and 7 points: %ld, planar %ld, different answers %ld\n", all, yes, bad); all = yes = 0; std::mt19937 r(5);
    for (int t = 0; t < 60000; t++) { int n = 8 + r() % 14; uint32_t a[32] = {0}; int fails = 0; while (fails < 12) { int x = r() % n, y = r() % n; if (x == y || a[x] >> y & 1) continue; a[x] |= 1u << y; a[y] |= 1u << x; if (!one(n, a)) { a[x] &= ~(1u << y); a[y] &= ~(1u << x); fails++; } } }
    printf("random graphs with 8 to 21 points, edges added one at a time: %ld, planar %ld, different answers %ld\n", all, yes, bad); return bad != 0; }
