// Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
// Build and run: see README.md of the folder code.
// Code of referee D17, written without using code of D9, D11 or betti9.
// key(): a 128-bit hash of a canonical form of a graph (colour refinement, then every choice in the smallest class; components one by one).
// Morse: integral homology of the independence complex from an acyclic matching (a "matching tree"). The boundary matrix between the
// unmatched cells is computed over the integers by following the matching. No criterion about spheres and no field is used.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
namespace d17 {
typedef uint64_t V; typedef unsigned __int128 K;
inline int lo(V x) { return __builtin_ctzll(x); }
inline int pc(V x) { return __builtin_popcountll(x); }
inline V mx(V x) { x ^= x >> 32; x *= 0xd6e8feb86659fd93ull; x ^= x >> 32; x *= 0xd6e8feb86659fd93ull; return x ^ x >> 32; }
struct Gr { int n = 0; V a[64]; };
inline Gr graph(int m, const std::vector<V>& rows) { Gr g; g.n = m + rows.size(); memset(g.a, 0, sizeof g.a);
    for (size_t i = 0; i < rows.size(); i++) for (V r = rows[i]; r; r &= r - 1) { g.a[m + i] |= V(1) << lo(r); g.a[lo(r)] |= V(1) << (m + i); } return g; }
struct Canon { const Gr* g; V S; int n; K best; bool have;
    int classes(const V* c, V* s) { int k = 0; for (V m = S; m; m &= m - 1) s[k++] = c[lo(m)]; std::sort(s, s + n); return std::unique(s, s + n) - s; }
    void refine(V* c) { V s[64]; int k = classes(c, s); while (k < n) { V d[64]; for (V m = S; m; m &= m - 1) { int v = lo(m); V t = 0; for (V q = g->a[v]; q; q &= q - 1) t += mx(c[lo(q)] + 0x51ed27); d[v] = mx(c[v] * 7 + mx(t)); } memcpy(c, d, sizeof d); int j = classes(c, s); if (j == k) break; k = j; } }
    void rec(V* c) { refine(c); std::pair<V, int> o[64]; int k = 0; for (V m = S; m; m &= m - 1) o[k++] = {c[lo(m)], lo(m)}; std::sort(o, o + n);
        int at = -1, size = 99; for (int i = 0; i < n;) { int j = i; while (j < n && o[j].first == o[i].first) j++; if (j - i > 1 && j - i < size) size = j - i, at = i; i = j; }
        if (at < 0) { int pos[64]; for (int i = 0; i < n; i++) pos[o[i].second] = i; V h1 = n, h2 = 77 * n; for (int i = 0; i < n; i++) { V r = 0; for (V q = g->a[o[i].second]; q; q &= q - 1) r |= V(1) << pos[lo(q)]; h1 = mx(h1 ^ r) * 0x9e3779b97f4a7c15ull + 1; h2 = mx(h2 + r * 0xc2b2ae3d27d4eb4full) ^ (h2 >> 7); } K h = K(h1) << 64 | h2; if (!have || h < best) best = h, have = true; return; }
        for (int i = at; i < at + size; i++) { V d[64]; memcpy(d, c, sizeof d); d[o[i].second] = mx(d[o[i].second] ^ 0xabcdef12345ull); rec(d); } }
    K of(const Gr& G, V s) { g = &G; S = s; n = pc(s); have = false; V c[64] = {0}; for (V m = s; m; m &= m - 1) c[lo(m)] = 5; rec(c); return best; } };
inline K key(const Gr& g) { Canon c; std::vector<K> l; V left = g.n == 64 ? ~V(0) : (V(1) << g.n) - 1; while (left) { V k = left & -left; for (V f = k; f;) { V t = 0; for (; f; f &= f - 1) t |= g.a[lo(f)]; f = t & ~k; k |= t; } l.push_back(c.of(g, k)); left &= ~k; }
    std::sort(l.begin(), l.end()); V h1 = l.size(), h2 = 3; for (K x : l) { h1 = mx(h1 * 3 + V(x >> 64)) ^ V(x); h2 = mx(h2 * 5 + V(x)) + V(x >> 64); } return K(h1) << 64 | h2; }

// A simple upper bound for b over every field: b(G) <= b(G-v) + b(G-N[v]), with the three equalities for isolated, single-neighbour and dominating vertices.
inline int bound(const V* a, V S) { for (;;) { if (!S) return 1; int least = 99, x = 0; bool again = false;
        for (V m = S; m; m &= m - 1) { int w = lo(m); V n = a[w] & S; if (!n) return 0; if (!(n & (n - 1))) { S &= ~(n | a[lo(n)]); again = true; break; }
            V d = S & ~a[w] & ~(V(1) << w); for (V t = n; t && d; t &= t - 1) d &= a[lo(t)]; if (d) { S &= ~d; again = true; break; } int c = pc(n); if (c < least) least = c, x = w; }
        if (again) continue; int v = -1, most = -1; for (V t = a[x] & S; t; t &= t - 1) { int c = pc(a[lo(t)] & S); if (c > most) most = c, v = lo(t); } V r = S & ~(V(1) << v); return bound(a, r) + bound(a, r & ~a[v]); } }
struct Hom { std::vector<int> rank; std::vector<long> torsion; int cells = 0; bool ok = true;   // rank[k]: degree k-1
    int b() const { int s = 0; for (int x : rank) s += x; return s; } int f() const { int s = 0; for (size_t k = 0; k < rank.size(); k++) s += k & 1 ? -rank[k] : rank[k]; return abs(s); }
    int low() const { for (size_t k = 0; k < rank.size(); k++) if (rank[k]) return k; return 1000; } int high() const { for (size_t k = rank.size(); k--;) if (rank[k]) return k; return -1000; }
    std::string text() const { std::string o; for (size_t k = 0; k < rank.size(); k++) if (rank[k]) o += std::to_string((int)k - 1) + ":" + std::to_string(rank[k]) + ","; for (long t : torsion) o += "TORSION" + std::to_string(t); return o; } };
struct Morse { const V* a; struct Node { char type; signed char p, v; int count; }; std::unordered_map<V, Node> tree; typedef std::vector<std::pair<int, long>> Vec; std::unordered_map<V, Vec> memo; std::unordered_map<V, int> index;
    // type 0: nothing left; 1: p is free; 2: p has the one neighbour v; 3: split at v. count: number of unmatched sets below.
    const Node& node(V U) { auto it = tree.find(U); if (it != tree.end()) return it->second; Node n{0, -1, -1, 1}; int least = 99, x = 0;
        for (V m = U; m; m &= m - 1) { int p = lo(m), d = pc(a[p] & U); if (d < least) least = d, x = p; }
        if (U) { if (least == 0) n = {1, (signed char)x, -1, 0}; else if (least == 1) { int v = lo(a[x] & U); n = {2, (signed char)x, (signed char)v, node(U & ~a[v] & ~(V(1) << v)).count}; }
            else { int dom = -1; for (V m = U; m && dom < 0; m &= m - 1) { int w = lo(m); V d = U & ~a[w] & ~(V(1) << w); for (V t = a[w] & U; t && d; t &= t - 1) d &= a[lo(t)]; if (d) dom = lo(d); }
                if (dom >= 0) n = {3, -1, (signed char)dom, node(U & ~(V(1) << dom)).count + node(U & ~a[dom] & ~(V(1) << dom)).count};
                else { n.count = 1 << 30; for (V t = a[x] & U; t; t &= t - 1) { int v = lo(t), c = node(U & ~(V(1) << v)).count + node(U & ~a[v] & ~(V(1) << v)).count; if (c < n.count) n = {3, -1, (signed char)v, c}; } } } }
        return tree[U] = n; }
    // The vertex with which the set t is matched, or -1.
    int partner(V U, V t) { for (;;) { const Node n = node(U); if (n.type == 0) return -1; if (n.type == 1) return n.p; bool in = t >> n.v & 1; if (n.type == 2 && !in) return n.p; U &= ~(V(1) << n.v); if (in) U &= ~a[n.v]; } }
    void critical(V U, V A, std::vector<V>& out) { const Node n = node(U); if (n.type == 0) { out.push_back(A); return; } if (!n.count) return; V b = V(1) << n.v; if (n.type == 3) critical(U & ~b, A, out); critical(U & ~a[n.v] & ~b, A | b, out); }
    static long sign(V s, int v) { return pc(s & ((V(1) << v) - 1)) & 1 ? -1 : 1; }   // of the face s-v in the boundary of s
    static void add(std::map<int, long>& m, const Vec& x, long c) { for (auto& [i, y] : x) if (!(m[i] += c * y)) m.erase(i); }
    const Vec& flow(V all, V t) { auto it = memo.find(t); if (it != memo.end()) return it->second; int p = partner(all, t); Vec r; if (p < 0) r = {{index.at(t), 1}};
        else if (!(t >> p & 1)) { V s = t | V(1) << p; long e = sign(s, p); std::map<int, long> m; for (V q = t; q; q &= q - 1) { int v = lo(q); add(m, flow(all, s & ~(V(1) << v)), -e * sign(s, v)); } r.assign(m.begin(), m.end()); }
        return memo[t] = r; }
    static void smith(std::vector<std::vector<long>> M, int& rk, std::vector<long>& tors) { rk = 0; int R = M.size(), C = R ? M[0].size() : 0; int at = 0;
        while (at < R && at < C) { int bi = -1, bj = -1; long bv = 0; for (int i = at; i < R; i++) for (int j = at; j < C; j++) if (M[i][j] && (!bv || labs(M[i][j]) < bv)) bv = labs(M[i][j]), bi = i, bj = j; if (!bv) break;
            std::swap(M[at], M[bi]); for (auto& r : M) std::swap(r[at], r[bj]); bool clean = true; long p = M[at][at];
            for (int i = at + 1; i < R; i++) if (long q = M[i][at] / p) for (int j = at; j < C; j++) { long z; if (__builtin_mul_overflow(q, M[at][j], &z) || __builtin_sub_overflow(M[i][j], z, &M[i][j])) { puts("overflow"); exit(9); } }
            for (int i = at + 1; i < R; i++) clean &= !M[i][at];
            if (clean) { for (int j = at + 1; j < C; j++) if (long q = M[at][j] / p) for (int i = at; i < R; i++) M[i][j] -= q * M[i][at]; for (int j = at + 1; j < C; j++) clean &= !M[at][j]; }
            if (clean) { rk++; if (bv > 1) tors.push_back(bv); at++; } } }   // diagonal form; the entries need not divide each other, so torsion is listed up to regrouping
    Hom of(const V* nb, V all) { a = nb; tree.clear(); memo.clear(); index.clear(); std::vector<V> c; critical(all, 0, c); Hom h; h.cells = c.size(); std::vector<std::vector<V>> by(26); for (V s : c) by[pc(s)].push_back(s);
        for (auto& l : by) for (size_t i = 0; i < l.size(); i++) index[l[i]] = i;
        std::vector<int> rk(27, 0); std::vector<std::vector<long>> last; for (int d = 1; d < 26; d++) { std::vector<std::vector<long>> M; if (by[d].size() && by[d - 1].size()) { M.assign(by[d].size(), std::vector<long>(by[d - 1].size(), 0));
                for (size_t i = 0; i < by[d].size(); i++) for (V q = by[d][i]; q; q &= q - 1) { int v = lo(q); for (auto& [j, y] : flow(all, by[d][i] & ~(V(1) << v))) M[i][j] += sign(by[d][i], v) * y; }
                if (last.size()) for (auto& r : M) for (size_t j = 0; j < last[0].size(); j++) { long s = 0; for (size_t k = 0; k < r.size(); k++) s += r[k] * last[k][j]; if (s) h.ok = false; }   // the square of the boundary must be zero
                smith(M, rk[d], h.torsion); } last = M; }
        for (int d = 0; d < 26; d++) h.rank.push_back((int)by[d].size() - rk[d] - rk[d + 1]); return h; } };
}
