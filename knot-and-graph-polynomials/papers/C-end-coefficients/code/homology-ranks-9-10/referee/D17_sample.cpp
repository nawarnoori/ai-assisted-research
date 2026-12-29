// Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
// Build and run: see README.md of the folder code.
// Compares, graph by graph, the Betti numbers of ../src/homology.hpp with the integral homology of D17_lib.hpp.
// Input: lines "n m ... rows a b c" (repeats up to isomorphism are skipped). usage: D17_sample PART PARTS FILES...
#include "../src/homology.hpp"
#include "D17_lib.hpp"
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
int main(int c, char** v) { int part = atoi(v[1]), parts = atoi(v[2]); std::set<d17::K> seen; d17::Morse M; Homology B; long n = 0, wrong = 0, tors = 0, unc = 0, sq = 0, more = 0, wide = 0, f = 0; int top = 0;
    for (int i = 3; i < c; i++) { std::ifstream in(v[i]); std::string l; while (std::getline(in, l)) { size_t q = l.find("rows"); if (q == std::string::npos) continue; size_t z = l.find_first_of("0123456789"); int N, m; std::istringstream a(l.substr(z)); a >> N >> m; std::vector<d17::V> rows; std::istringstream s(l.substr(q + 4)); d17::V x; while (s >> x) rows.push_back(x); if ((int)rows.size() != m) { puts("bad line"); return 1; }
            d17::Gr g = d17::graph(N, rows); d17::K k = d17::key(g); if ((d17::V)(k >> 7) % parts != (unsigned)part || !seen.insert(k).second) continue; d17::V all = (d17::V(1) << g.n) - 1; auto h = M.of(g.a, all); U nb[64]; for (int y = 0; y < g.n; y++) nb[y] = g.a[y]; Cells r = B.of(nb, all); n++;
            tors += !h.torsion.empty(); sq += !h.ok; unc += !r.wedge; bool bad = false; for (int d = 0; d < DEG; d++) bad |= h.rank[d] != r.c[d]; if (bad) { wrong++; std::cout << "DIFFERENT " << l << "\n"; } more += h.b() > h.f(); wide += h.b() && h.high() - h.low() > 1; f += h.b() > d17::bound(g.a, all); top = std::max(top, h.b()); } }
    printf("part %d: different graphs %ld, other Betti numbers %ld, torsion %ld, square of the boundary not zero %ld, not certified by betti9 %ld, b>|f| %ld, homology in degrees more than one apart %ld, b above the simple bound %ld, largest b %d\n", part, n, wrong, tors, sq, unc, more, wide, f, top); }
