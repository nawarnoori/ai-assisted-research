// Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
// Build and run: see D22_run.sh and README.md of the folder code.
// Output routine of referee D22 for a search that lists bipartite circle graphs. Every graph found is given a 64-bit number, computed
// from a canonical form (D17_lib.hpp, no code of ../circle-graphs). Repeats inside one part are dropped. finish() writes, for
// each size m of the larger class, the sorted numbers to PREFIX.m and one line "PART n m hits different largest_bound" to the text.
// With bounds = true, an upper bound for b is computed for each new graph by bound22 below, and every graph whose bound is at least
// SHOW is printed. bound22 uses only Lemma lem:topology of the paper (deletion of vertices), over every field at once.
#pragma once
#include "D17_lib.hpp"
#include <map>
#include <string>
namespace d22 {
typedef uint64_t V;
// b = 0 for an isolated vertex; b(G) = b(G - N[u]) if some v has the only neighbour u; v may go if some w not adjacent to v has
// N(w) inside N(v); otherwise b(G) <= b(G - v) + b(G - N[v]) for a vertex v of largest degree.
inline int bound22(const V* a, V S) {
    for (bool changed = true; changed;) { changed = false;
        for (V t = S; t; t &= t - 1) { int w = __builtin_ctzll(t); V n = a[w] & S;
            if (!n) return 0;
            int u = __builtin_ctzll(n);
            if (n == (V(1) << u)) { S &= ~(a[u] | V(1) << u); changed = true; break; }
            V over = S & ~a[w] & ~(V(1) << w); for (V q = n; q && over; q &= q - 1) over &= a[__builtin_ctzll(q)];
            if (over) { S &= ~(over & -over); changed = true; break; } } }
    if (!S) return 1;
    int v = 0, d = -1; for (V t = S; t; t &= t - 1) { int w = __builtin_ctzll(t), e = __builtin_popcountll(a[w] & S); if (e > d) d = e, v = w; }
    S &= ~(V(1) << v); return bound22(a, S) + bound22(a, S & ~a[v]); }
struct Set { std::vector<V> t; size_t used = 0; Set() : t(1 << 12, 0) {}
    bool put(V k) { if (!k) k = 1; if (2 * used >= t.size()) { std::vector<V> old(2 * t.size(), 0); old.swap(t); for (V y : old) if (y) place(y); } return place(k) && ++used; }
    bool place(V y) { size_t m = t.size() - 1, i = y & m; while (t[i]) { if (t[i] == y) return false; i = (i + 1) & m; } t[i] = y; return true; } };
struct Out { struct T { Set s; V hits = 0; int top = 0; }; std::map<int, T> table; bool bounds = false; int show = 1000; std::string text;
    void add(int n, const std::vector<V>& rows) { T& x = table[rows.size()]; x.hits++; d17::Gr g = d17::graph(n, rows); V k = V(d17::key(g) >> 64); if (!x.s.put(k) || !bounds) return;
        int b = bound22(g.a, (V(1) << g.n) - 1); x.top = std::max(x.top, b);
        if (b >= show) { text += "G " + std::to_string(n) + " " + std::to_string(rows.size()) + " bound " + std::to_string(b) + " key " + std::to_string(k) + " rows"; for (V r : rows) text += " " + std::to_string(r); text += "\n"; } }
    std::string finish(const std::string& prefix, int part, int n) { std::string o = text; text.clear();
        for (auto& [m, x] : table) { std::vector<V> l; for (V y : x.s.t) if (y) l.push_back(y); std::sort(l.begin(), l.end());
            std::string f = prefix + "." + std::to_string(m); FILE* h = fopen((f + ".tmp").c_str(), "wb"); if (!h || fwrite(l.data(), 8, l.size(), h) != l.size() || fclose(h)) { perror("write"); exit(9); } rename((f + ".tmp").c_str(), f.c_str());
            o += "T " + std::to_string(part) + " " + std::to_string(n) + " " + std::to_string(m) + " " + std::to_string(x.hits) + " " + std::to_string(l.size()) + " " + std::to_string(x.top) + "\n"; }
        table.clear(); return o; } };
}
