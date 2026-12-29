// Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
// Build and run: see D22_run.sh and README.md of the folder code.
// Input: lines whose last M numbers are the rows, "... N M ... rows" given as "N M r_1 ... r_M". Output, one line for each different graph
// (canonical form of D17_lib.hpp): key, sizes, |f|, b, integral homology by the matching method of D17 (torsion included), the bound of
// D22_hook.hpp, and the rows. A line with different homology for isomorphic inputs cannot occur, because only the first one is computed.
#include "D22_hook.hpp"
#include <iostream>
#include <set>
#include <sstream>
int main() { std::string l; std::set<uint64_t> seen; d17::Morse M; long in = 0, torsion = 0; while (getline(std::cin, l)) { std::istringstream s(l); int n, m; if (!(s >> n >> m)) continue; std::vector<uint64_t> r(m); for (auto& x : r) s >> x; if (!s) { puts("bad line"); return 1; } in++;
        d17::Gr g = d17::graph(n, r); uint64_t k = d17::key(g) >> 64; if (!seen.insert(k).second) continue; uint64_t all = (uint64_t(1) << g.n) - 1; d17::Hom h = M.of(g.a, all); if (!h.ok) { puts("bad boundary"); return 2; } torsion += !h.torsion.empty();
        printf("%llu %d %d f=%d b=%d H=%s bound=%d rows", (unsigned long long)k, n, m, h.f(), h.b(), h.text().c_str(), d22::bound22(g.a, all)); for (auto x : r) printf(" %llu", (unsigned long long)x); puts(""); fflush(stdout); }
    fprintf(stderr, "%ld lines, %zu different graphs, %ld with torsion\n", in, seen.size(), torsion); }
