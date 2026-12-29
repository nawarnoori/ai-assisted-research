// Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
// Build and run: see README.md of the folder code.
// Homology over the integers of graphs given as "... N M ... rows a b c ..." (N, M are the first two numbers after an optional rank argument is skipped).
// usage: D17_check SKIP [prove] < LIST     SKIP: how many numbers stand before N. With "prove" it also tries to prove a wedge of spheres.
// Criteria for a wedge: (1) free homology in at most two neighbouring degrees (Paper 4); (2) for a vertex v both Ind(G-v) = P and Ind(G-N[v]) = Q
// are wedges of spheres, every sphere of Q has dimension at most the smallest one of P, and the homology of Ind(G) is free. Then the attaching
// map is zero on the spheres of Q of smaller dimension, and in the common dimension it is a matrix whose diagonal form has only 0 and 1.
#include "D17_lib.hpp"
#include <iostream>
#include <sstream>
using namespace d17; Morse M; const V* A; std::unordered_map<V, std::pair<bool, Hom>> known;
static std::pair<bool, Hom> prove(V S) { auto it = known.find(S); if (it != known.end()) return it->second; std::pair<bool, Hom> r{false, M.of(A, S)}; Hom& h = r.second; if (!h.torsion.empty()) return known[S] = r;
    if (!h.b() || h.high() - h.low() <= 1) r.first = true;
    else { V T = S; int up = 0; bool go = true; while (go) { go = false; for (V m = T; m; m &= m - 1) { int w = lo(m); V n = A[w] & T; if (pc(n) == 1) { T &= ~(n | A[lo(n)]); up++; go = true; break; } V d = T & ~A[w] & ~(V(1) << w); for (V t = n; t && d; t &= t - 1) d &= A[lo(t)]; if (d) { T &= ~d; go = true; break; } } }
        if (T != S) r.first = prove(T).first;
        else { V k = S & -S; for (V f = k; f;) { V t = 0; for (; f; f &= f - 1) t |= A[lo(f)] & S; f = t & ~k; k |= t; }
            if (k != S) r.first = prove(k).first && prove(S & ~k).first;
            else for (V m = S; m && !r.first; m &= m - 1) { int v = lo(m); auto p = prove(S & ~(V(1) << v)), q = prove(S & ~(V(1) << v) & ~A[v]); if (p.first && q.first && q.second.high() <= p.second.low() && p.second.low() >= 3) r.first = true; } } }
    return known[S] = r; }
int main(int c, char** v) { int skip = atoi(v[1]); bool pr = c > 2; std::string l; long n = 0, tors = 0, bad = 0, wedge = 0; while (std::getline(std::cin, l)) { std::istringstream s(l); int x, N, m; for (int i = 0; i < skip; i++) s >> x; s >> N >> m; std::vector<V> rows; std::istringstream q(l.substr(l.find("rows") + 4)); V y; while (q >> y) rows.push_back(y); if ((int)rows.size() != m) { puts("bad line"); return 1; }
        Gr g = graph(N, rows); V all = (V(1) << g.n) - 1; Hom h = M.of(g.a, all); n++; tors += !h.torsion.empty(); bad += !h.ok; K k = key(g); printf("%d %d f=%d b=%d H=%s cells=%d %s key=%016llx%016llx", N, m, h.f(), h.b(), h.text().c_str(), h.cells, h.torsion.empty() ? "free" : "TORSION", (unsigned long long)(k >> 64), (unsigned long long)k);
        if (pr) { A = g.a; known.clear(); bool w = prove(all).first; wedge += w; printf(" %s", w ? "wedge" : "wedge-not-shown"); } printf(" rows"); for (V r : rows) printf(" %llu", (unsigned long long)r); puts(""); }
    fprintf(stderr, "%ld graphs, %ld with torsion, %ld with a boundary matrix whose square is not zero, %ld proved to be wedges\n", n, tors, bad, wedge); }
