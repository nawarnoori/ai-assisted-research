// Used for: program D: Proposition prop:values.
// Build and run: see README.md of the folder code.
// Helpers of referee R, written without code from Q_list.cpp or Q_graph.hpp.
// canonical(): a string that is equal for two graphs exactly when they are isomorphic (the two classes may be exchanged).
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
typedef uint64_t W;
struct Gr { int n; std::vector<W> a; };
inline Gr from_rows(int m, const std::vector<W>& rows) {
    Gr g{m + (int)rows.size(), {}}; g.a.assign(g.n, 0);
    for (int i = 0; i < (int)rows.size(); i++) for (int e = 0; e < m; e++) if (rows[i] >> e & 1) { g.a[e] |= W(1) << (m + i); g.a[m + i] |= W(1) << e; }
    return g; }
// An ordered partition is a list of vertex sets. Refinement splits cells by the number of neighbours in each cell.
inline void refine(const Gr& g, std::vector<W>& cells) {
    for (bool again = true; again;) { again = false;
        for (size_t j = 0; j < cells.size() && !again; j++) for (size_t i = 0; i < cells.size() && !again; i++) {
            if (!(cells[i] & (cells[i] - 1))) continue;
            std::map<int, W> by; for (W m = cells[i]; m; m &= m - 1) { int v = __builtin_ctzll(m); by[__builtin_popcountll(g.a[v] & cells[j])] |= W(1) << v; }
            if (by.size() > 1) { std::vector<W> c(cells.begin(), cells.begin() + i); for (auto& x : by) c.push_back(x.second); c.insert(c.end(), cells.begin() + i + 1, cells.end()); cells = c; again = true; } } } }
inline void canon_rec(const Gr& g, std::vector<W> cells, std::vector<W>& best) {
    refine(g, cells); int pick = -1, size = 99;
    for (size_t i = 0; i < cells.size(); i++) { int s = __builtin_popcountll(cells[i]); if (s > 1 && s < size) { size = s; pick = (int)i; } }
    if (pick < 0) { std::vector<int> pos(g.n); for (int i = 0; i < g.n; i++) pos[__builtin_ctzll(cells[i])] = i;
        std::vector<W> b(g.n, 0); for (int v = 0; v < g.n; v++) for (W m = g.a[v]; m; m &= m - 1) b[pos[v]] |= W(1) << pos[__builtin_ctzll(m)];
        if (best.empty() || b < best) best = b;
        return; }
    for (W m = cells[pick]; m; m &= m - 1) { W v = m & -m; std::vector<W> c(cells.begin(), cells.begin() + pick); c.push_back(v); c.push_back(cells[pick] & ~v); c.insert(c.end(), cells.begin() + pick + 1, cells.end()); canon_rec(g, c, best); } }
inline std::string canonical(const Gr& g) { std::vector<W> best; canon_rec(g, {g.n == 64 ? ~W(0) : (W(1) << g.n) - 1}, best); std::string s; char t[24]; for (W x : best) { snprintf(t, 24, "%llx,", (unsigned long long)x); s += t; } return s; }
// f as the sum over the subsets of the class with m vertices that meet all rows.
inline long f_of(int m, const std::vector<W>& rows) { long f = 0; for (W s = 0; s < W(1) << m; s++) { bool ok = true; for (W r : rows) if (!(r & s)) { ok = false; break; } if (ok) f += __builtin_parityll(s) ? -1 : 1; } return f; }
inline int rank_of(std::vector<W> r) { int k = 0; for (size_t i = 0; i < r.size(); i++) if (r[i]) { k++; W b = r[i] & -r[i]; for (size_t j = i + 1; j < r.size(); j++) if (r[j] & b) r[j] ^= r[i]; } return k; }
inline std::vector<W> transpose(int m, const std::vector<W>& rows) { std::vector<W> c(m, 0); for (size_t i = 0; i < rows.size(); i++) for (int e = 0; e < m; e++) if (rows[i] >> e & 1) c[e] |= W(1) << i; return c; }
inline bool antichain(const std::vector<W>& r) { for (size_t i = 0; i < r.size(); i++) for (size_t j = 0; j < r.size(); j++) if (i != j && !(r[i] & ~r[j])) return false; return true; }
inline bool two_each(const std::vector<W>& r) { for (W x : r) if (__builtin_popcountll(x) < 2) return false; return true; }
// Reduced, and every vertex has at least two neighbours.
inline bool good(int m, const std::vector<W>& rows) { auto c = transpose(m, rows); return two_each(rows) && two_each(c) && antichain(rows) && antichain(c); }
struct Out { std::unordered_set<std::string> seen; std::set<std::string> lines; size_t raw = 0;
    void add(int m, std::vector<W> rows) { raw++; std::sort(rows.begin(), rows.end()); std::string k((char*)rows.data(), rows.size() * 8); k += (char)m; if (!seen.insert(k).second) return;
        int n = (int)rows.size(); std::vector<W> small = rows; int a = m; if (n < m) { small = transpose(m, rows); a = n; }
        lines.insert(std::to_string(rank_of(rows)) + " " + std::to_string(std::min(m, n)) + " " + std::to_string(std::max(m, n)) + " " + std::to_string(labs(f_of(a, small))) + " " + canonical(from_rows(m, rows))); }
    void print() { for (auto& l : lines) puts(l.c_str()); } };
