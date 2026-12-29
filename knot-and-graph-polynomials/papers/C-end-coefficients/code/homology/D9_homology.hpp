// Used for: Theorem thm:betti, ranks up to 8.
// Build and run: see README.md of the folder code.
// Reduced homology of the independence complex Ind(G) of a graph with at most 64 vertices.
// A result is the list of Betti numbers b[k] = rank of reduced H_{k-1}, so b[0] = 1 is the empty graph (the sphere of dimension -1).
// Two methods which share no code: `Exact` (vertex deletion) and `direct` (ranks of boundary matrices modulo a prime).
#pragma once
#include <array>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>
#include <cstdio>
using u64 = uint64_t;
constexpr int LEN = 32;
struct Betti { std::array<int, LEN> b{}; bool integral = true, wedge = true;   // integral: free over Z. wedge: proved to be contractible or a wedge of spheres.
    int total() const { int s = 0; for (int x : b) s += x; return s; }
    int euler() const { int s = 0; for (int k = 0; k < LEN; k++) s += k & 1 ? -b[k] : b[k]; return s; }   // equals f(G)
    int degrees() const { int s = 0; for (int x : b) s += x > 0; return s; } };
inline Betti shift(const Betti& a) { Betti r; r.integral = a.integral; r.wedge = a.wedge; for (int k = 1; k < LEN; k++) r.b[k] = a.b[k - 1]; return r; }
inline Betti join(const Betti& a, const Betti& c) { Betti r; r.integral = a.integral && c.integral; r.wedge = a.wedge && c.wedge; for (int i = 0; i < LEN; i++) if (a.b[i]) for (int j = 0; i + j < LEN; j++) r.b[i + j] += a.b[i] * c.b[j]; return r; }

inline int rank_mod(std::vector<std::vector<int>>& a, int cols, long p) { int r = 0, n = (int)a.size();
    for (int c = 0; c < cols && r < n; c++) { int q = r; while (q < n && !a[q][c]) q++; if (q == n) continue; std::swap(a[q], a[r]);
        long inv = 1, x = a[r][c], e = p - 2; while (e) { if (e & 1) inv = inv * x % p; x = x * x % p; e >>= 1; }
        for (int j = c; j < cols; j++) a[r][j] = (int)(a[r][j] * inv % p);
        for (int i = r + 1; i < n; i++) if (long f = a[i][c]) for (int j = c; j < cols; j++) if (a[r][j]) a[i][j] = (int)((a[i][j] + (p - f) * a[r][j]) % p);
        r++; }
    return r; }
// Homology of the complex given by a list of faces (bit masks, the empty face included), modulo p.
inline std::vector<int> faces_homology(const std::vector<std::vector<u64>>& F, long p) { int top = (int)F.size(); std::vector<int> rk(top + 1, 0), h(top, 0);
    for (int d = 1; d < top; d++) { if (F[d].empty()) continue; std::unordered_map<u64, int> id; for (size_t i = 0; i < F[d - 1].size(); i++) id[F[d - 1][i]] = (int)i;
        std::vector<std::vector<int>> a(F[d].size(), std::vector<int>(F[d - 1].size(), 0));
        for (size_t i = 0; i < F[d].size(); i++) { int s = 0; for (u64 m = F[d][i]; m; m &= m - 1, s ^= 1) a[i][id.at(F[d][i] & ~(m & -m))] = s ? (int)(p - 1) : 1; }
        rk[d] = rank_mod(a, (int)F[d - 1].size(), p); }
    for (int d = 0; d < top; d++) h[d] = (int)F[d].size() - rk[d] - rk[d + 1];
    return h; }
// Method 2a: all independent sets.
inline Betti direct_full(const std::vector<u64>& a, u64 left, long p) { std::vector<std::vector<u64>> F(LEN); auto go = [&](auto&& self, u64 s, u64 cand, int d) -> void { F[d].push_back(s); for (u64 m = cand; m; m &= m - 1) { int v = __builtin_ctzll(m); self(self, s | 1ull << v, (m & (m - 1)) & ~a[v], d + 1); } };
    go(go, 0, left, 0); while (F.size() > 1 && F.back().empty()) F.pop_back(); auto h = faces_homology(F, p); Betti r; r.integral = r.wedge = false; for (size_t i = 0; i < h.size(); i++) r.b[i] = h[i]; return r; }
// Method 2b: Ind(G) is the suspension of the complex of the sets S in the class Y which miss the neighbourhood of some x in X (Nagel-Reiner, Jonsson).
inline Betti direct_small(const std::vector<u64>& a, u64 X, u64 Y, long p) { if (!(X | Y)) { Betti e; e.b[0] = 1; return e; } if (!X || !Y) return Betti(); std::vector<std::vector<u64>> F(LEN);
    for (u64 s = Y;; s = (s - 1) & Y) { bool ok = false; for (u64 m = X; m && !ok; m &= m - 1) ok = !(a[__builtin_ctzll(m)] & s); if (ok) F[__builtin_popcountll(s)].push_back(s); if (!s) break; }
    while (F.size() > 1 && F.back().empty()) F.pop_back(); auto h = faces_homology(F, p); Betti r; r.integral = r.wedge = false; for (size_t i = 0; i < h.size(); i++) r.b[i + 1] = h[i]; return r; }

// Method 1. For a vertex v there is a long exact sequence  H_i(G-N[v]) -> H_i(G-v) -> H_i(G) -> H_{i-1}(G-N[v]) -> H_{i-1}(G-v).
// If no degree occurs in both G-N[v] and G-v, all connecting maps are zero, over the integers too when both are free, and H(G) is free with
// b(G) = b(G-v) + shift b(G-N[v]).
// Homotopy type: Ind(G) is the cone of the inclusion Ind(G-N[v]) -> Ind(G-v). If both are wedges of spheres (or contractible) and every sphere of the first
// has a smaller dimension than every sphere of the second, the inclusion is null-homotopic, and Ind(G) is the wedge of Ind(G-v) and the suspension of Ind(G-N[v]).
// Second criterion (bipartite G only): free homology in at most two degrees, and these consecutive. Ind(G) is a suspension, and then it is a wedge of spheres.
// If this fails for every v, the matrices are used modulo 2, 3 and 2^31-1 and `integral` is false.
struct Exact { const std::vector<u64>& a; u64 X; std::unordered_map<u64, Betti> memo; long fallbacks = 0, differ = 0;
    Exact(const std::vector<u64>& A, u64 x) : a(A), X(x) {}
    Betti run(u64 left) { int s = 0;
        for (bool again = true; again;) { again = false; if (!left) break;
            for (u64 m = left; m; m &= m - 1) { int w = __builtin_ctzll(m); u64 n = a[w] & left; if (!n) return Betti();
                if (!(n & (n - 1))) { int u = __builtin_ctzll(n); left &= ~(a[u] | 1ull << u); s++; again = true; break; }
                u64 dom = left & ~n & ~(1ull << w); for (u64 k = n; k; k &= k - 1) dom &= a[__builtin_ctzll(k)];
                if (dom) { left &= ~(dom & -dom); again = true; break; } } }
        Betti r; if (!left) r.b[0] = 1; else r = core(left); while (s--) r = shift(r); return r; }
    Betti core(u64 left) { auto it = memo.find(left); if (it != memo.end()) return it->second;
        u64 c = left & -left; for (u64 o = 0; o != c;) { o = c; for (u64 m = o; m; m &= m - 1) c |= a[__builtin_ctzll(m)] & left; }
        Betti r; if (c != left) { r = join(run(c), run(left & ~c)); return memo[left] = r; }
        u64 first = 0; for (u64 m = left; m; m &= m - 1) { u64 n = a[__builtin_ctzll(m)] & left; if (__builtin_popcountll(n) == 2) first |= n; }
        bool have = false; for (int pass = 0; pass < 2; pass++) for (u64 m = pass ? left & ~first : first; m; m &= m - 1) { int v = __builtin_ctzll(m);
            Betti p = run(left & ~(1ull << v)), q = run(left & ~(1ull << v) & ~a[v]); bool ok = p.integral && q.integral; for (int k = 0; k < LEN && ok; k++) ok = !(p.b[k] && q.b[k]);
            if (!ok) continue; Betti t = shift(q); for (int k = 0; k < LEN; k++) t.b[k] += p.b[k];
            int hi = -1, lo = LEN, a0 = LEN, a1 = -1; for (int k = 0; k < LEN; k++) { if (q.b[k]) hi = k; if (p.b[k] && lo == LEN) lo = k; if (t.b[k]) { a1 = k; if (a0 == LEN) a0 = k; } }
            t.wedge = (p.wedge && q.wedge && hi < lo) || a1 - a0 <= 1; if (t.wedge) return memo[left] = t; if (!have) { r = t; have = true; } }
        if (have) return memo[left] = r;
        fallbacks++; u64 x = left & X, y = left & ~X; if (__builtin_popcountll(x) < __builtin_popcountll(y)) std::swap(x, y);
        r = direct_small(a, x, y, 2147483647L); if (direct_small(a, x, y, 2).b != r.b || direct_small(a, x, y, 3).b != r.b) differ++;
        return memo[left] = r; } };
