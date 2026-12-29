// Used for: Theorem thm:betti, ranks up to 8.
// Build and run: see README.md of the folder code.
// Independent second implementation of the cell count. For a graph G it returns a vector c, c[k] = number of cells of dimension k-1 (besides a base point)
// in a cell complex homotopy equivalent to Ind(G) (c[0]=1: empty graph). Always b(G) <= sum c over every field.
// perfect: all cellular boundary maps vanish, so the homology is free over Z of ranks c. wedge: proved wedge of spheres or contractible.
#pragma once
#include <cstdint>
#include <unordered_map>
#include <vector>
struct Cells { std::vector<int> c; bool perfect = true, wedge = true;
    int sum() const { int s = 0; for (int x : c) s += x; return s; }
    int alt() const { int s = 0; for (size_t k = 0; k < c.size(); k++) s += k % 2 ? -c[k] : c[k]; return s < 0 ? -s : s; }
    int support() const { int s = 0; for (int x : c) s += x != 0; return s; }
    int low() const { for (size_t k = 0; k < c.size(); k++) if (c[k]) return (int)k; return 1000; }
    int high() const { for (size_t k = c.size(); k-- > 0;) if (c[k]) return (int)k; return -1000; } };
struct CellCounter { const std::vector<uint64_t>& nb; std::unordered_map<uint64_t, Cells> seen; explicit CellCounter(const std::vector<uint64_t>& a) : nb(a) {}
    static int bit(uint64_t m) { return __builtin_ctzll(m); }
    const Cells& get(uint64_t S) { auto it = seen.find(S); if (it != seen.end()) return it->second; Cells r = compute(S); return seen[S] = r; }
    Cells compute(uint64_t S) { Cells r; if (!S) { r.c = {1}; return r; }
        for (uint64_t m = S; m; m &= m - 1) if (!(nb[bit(m)] & S)) return r;                                     // isolated vertex: contractible
        for (uint64_t m = S; m; m &= m - 1) { uint64_t N = nb[bit(m)] & S; if (__builtin_popcountll(N) == 1) {     // one neighbour u: suspension of G-N[u]
                r = get(S & ~N & ~nb[bit(N)]); r.c.insert(r.c.begin(), 0); return r; } }
        for (uint64_t m = S; m; m &= m - 1) { int w = bit(m); uint64_t N = nb[w] & S, D = S & ~nb[w] & ~(1ull << w);  // v with N(w) in N(v) is deleted
            for (uint64_t t = N; t; t &= t - 1) D &= nb[bit(t)]; if (D) return get(S & ~(D & -D)); }
        uint64_t K = S & -S, f = K; while (f) { uint64_t g = 0; for (; f; f &= f - 1) g |= nb[bit(f)] & S; f = g & ~K; K |= g; }
        if (K != S) { Cells a = get(K), b = get(S & ~K); r.perfect = a.perfect && b.perfect; r.wedge = a.wedge && b.wedge; r.c.assign(a.c.size() + b.c.size(), 0);   // join
            for (size_t i = 0; i < a.c.size(); i++) for (size_t j = 0; j < b.c.size(); j++) r.c[i + j] += a.c[i] * b.c[j]; return r; }
        bool have = false; std::vector<int> order; for (int d = 40; d > 0; d--) for (uint64_t m = S; m; m &= m - 1) if (__builtin_popcountll(nb[bit(m)] & S) == d) order.push_back(bit(m));
        for (int v : order) { Cells p = get(S & ~(1ull << v)), q = get(S & ~(1ull << v) & ~nb[v]); Cells t; t.c.assign(std::max(p.c.size(), q.c.size() + 1), 0); bool meet = false;
            for (size_t k = 0; k < p.c.size(); k++) t.c[k] += p.c[k]; for (size_t k = 0; k < q.c.size(); k++) { t.c[k + 1] += q.c[k]; if (q.c[k] && k < p.c.size() && p.c[k]) meet = true; }
            t.perfect = p.perfect && q.perfect && !meet; t.wedge = t.perfect && ((p.wedge && q.wedge && q.high() < p.low()) || t.high() - t.low() <= 1);
            auto score = [](const Cells& x) { return x.sum() * 4 + (x.perfect ? 0 : 2) + (x.wedge ? 0 : 1); };
            if (!have || score(t) < score(r)) { r = t; have = true; } if (r.wedge) break; }
        return r; } };
