// Used for: program C: Proposition prop:values, Theorem thm:twelve, Theorem thm:betti.
// Build and run: see README.md of the folder code.
// Helpers for small bipartite graphs: value of f, exact test for isomorphism (the two classes may be exchanged), list of classes.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>
using u32 = uint32_t; using u64 = uint64_t; using std::vector;
struct Graph { int n = 0; vector<u64> a; };            // a[v]: neighbours of v, at most 64 vertices
inline Graph bipartite(int m, const vector<u32>& rows) { // rows[i]: neighbours of x_i among the m vertices of Y
    Graph g; g.n = m + (int)rows.size(); g.a.assign(g.n, 0);
    for (size_t i = 0; i < rows.size(); i++) for (int e = 0; e < m; e++) if (rows[i] >> e & 1) { g.a[e] |= 1ull << (m + i); g.a[m + i] |= 1ull << e; }
    return g; }
// f = sum of (-1)^|S| over the sets S of Y-vertices that meet every row (the sum over the class X is zero for the other S).
inline long value(int m, const vector<u32>& rows) { long f = 0;
    for (u32 s = 0; s < (1u << m); s++) { bool ok = true; for (u32 r : rows) if (!(r & s)) { ok = false; break; } if (ok) f += __builtin_popcount(s) & 1 ? -1 : 1; }
    return f; }
inline u64 mix(u64 h) { h ^= h >> 33; h *= 0xff51afd7ed558ccdULL; h ^= h >> 33; h *= 0xc4ceb9fe1a85ec53ULL; h ^= h >> 33; return h; }
inline vector<u64> colours(const Graph& g) { vector<u64> c(g.n); for (int v = 0; v < g.n; v++) c[v] = mix(__builtin_popcountll(g.a[v]) + 77);
    for (int k = 0; k < 5; k++) { vector<u64> d(g.n); for (int v = 0; v < g.n; v++) { u64 s = 0; for (u64 m = g.a[v]; m; m &= m - 1) s += mix(c[__builtin_ctzll(m)] ^ 0x9e37ULL); d[v] = mix(c[v] * 3 + s); } c = d; }
    return c; }
inline bool isomorphic(const Graph& g, const vector<u64>& cg, const Graph& h, const vector<u64>& ch) {
    if (g.n != h.n) return false;
    vector<int> order; u64 placed = 0; std::map<u64, int> count; for (u64 c : cg) count[c]++;
    for (int k = 0; k < g.n; k++) { int best = -1, x = -1, y = 0; for (int v = 0; v < g.n; v++) if (!(placed >> v & 1)) { int p = __builtin_popcountll(g.a[v] & placed), q = -count[cg[v]]; if (p > x || (p == x && q > y)) { best = v; x = p; y = q; } } order.push_back(best); placed |= 1ull << best; }
    vector<int> image(g.n); u64 used = 0;
    auto go = [&](auto&& self, int k) -> bool { if (k == g.n) return true; int v = order[k];
        for (int w = 0; w < h.n; w++) { if (used >> w & 1 || ch[w] != cg[v]) continue; bool ok = true;
            for (int i = 0; i < k && ok; i++) ok = (g.a[v] >> order[i] & 1) == (h.a[w] >> image[order[i]] & 1);
            if (!ok) continue; image[v] = w; used |= 1ull << w; if (self(self, k + 1)) return true; used &= ~(1ull << w); }
        return false; };
    return go(go, 0); }
struct Classes { struct Item { Graph g; vector<u64> c; std::string text; }; std::map<u64, vector<Item>> all; size_t size = 0;
    // Adds g if no isomorphic graph is there yet. Returns true if it was new.
    bool add(const Graph& g, const std::string& text) { auto c = colours(g); auto s = c; std::sort(s.begin(), s.end()); u64 h = g.n; for (u64 x : s) h = mix(h * 5 + x);
        auto& b = all[h]; for (auto& i : b) if (isomorphic(g, c, i.g, i.c)) return false; b.push_back({g, c, text}); size++; return true; } };
// One line "rank m rows... f" for each graph: smaller class Y with m vertices, rows of X as masks.
