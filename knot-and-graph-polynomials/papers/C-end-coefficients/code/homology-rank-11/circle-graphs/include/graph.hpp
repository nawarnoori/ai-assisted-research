// Bipartite graphs as bit rows, the alternating count f, the rank over the field with two elements, and reduction.
//
// A graph has two classes X and Y. Row i is the set of neighbours in Y of the i-th vertex of X, written as a binary number.
// Both classes together may have at most 64 vertices.
//   f(G)  = sum of (-1)^|S| over all independent sets S, the empty set included
//   rank  = rank of the matrix of rows over the field with two elements
// This header is used by every program of the package. It needs no other file.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

namespace cg {
typedef uint64_t Mask;
inline int lowest(Mask m) { return __builtin_ctzll(m); }
inline int size_of(Mask m) { return __builtin_popcountll(m); }
inline Mask bit(int i) { return Mask(1) << i; }
inline Mask first_bits(int n) { return n >= 64 ? ~Mask(0) : bit(n) - 1; }

struct Bipartite {
    int ny = 0;               // number of vertices of Y
    std::vector<Mask> rows;   // one entry for each vertex of X
    int nx() const { return (int)rows.size(); }
    int vertices() const { return ny + nx(); }
    // For each vertex of Y its set of neighbours in X.
    std::vector<Mask> columns() const {
        std::vector<Mask> c(ny, 0);
        for (int i = 0; i < nx(); i++)
            for (Mask m = rows[i]; m; m &= m - 1) c[lowest(m)] |= bit(i);
        return c;
    }
};

// Adjacency sets of the whole graph: the vertices 0 to ny-1 are Y, the others are X.
struct Adjacency {
    int n = 0;
    Mask of[64];
    Adjacency() {}
    Adjacency(int ny, const Mask* rows, int nx) : n(ny + nx) {
        if (n > 64) { fputs("a graph with more than 64 vertices is not supported\n", stderr); exit(2); }
        memset(of, 0, sizeof(Mask) * n);
        for (int i = 0; i < nx; i++) {
            of[ny + i] = rows[i];
            for (Mask m = rows[i]; m; m &= m - 1) of[lowest(m)] |= bit(ny + i);
        }
    }
    explicit Adjacency(const Bipartite& g) : Adjacency(g.ny, g.rows.data(), g.nx()) {}
    Mask all() const { return first_bits(n); }
};

// f of the subgraph with the vertices `left`. The method: an isolated vertex gives 0; a vertex whose only neighbour is u gives
// minus f of the graph without u and all neighbours of u; otherwise f(G) = f(G - u) - f(G - N[u]) for a neighbour u of a vertex
// of smallest degree. This is the first route for f.
inline long alternating_count(const Mask* adjacent, Mask left) {
    long sign = 1;
    for (;;) {
        if (!left) return sign;
        int v = -1, least = 99;
        for (Mask m = left; m; m &= m - 1) {
            int x = lowest(m), k = size_of(adjacent[x] & left);
            if (k < least) { least = k; v = x; if (k < 2) break; }
        }
        if (least == 0) return 0;
        int u = lowest(adjacent[v] & left);
        Mask without = left & ~bit(u);
        if (least == 1) { sign = -sign; left = without & ~adjacent[u]; continue; }
        return sign * (alternating_count(adjacent, without) - alternating_count(adjacent, without & ~adjacent[u]));
    }
}
inline long alternating_count(const Bipartite& g) { Adjacency a(g); return alternating_count(a.of, a.all()); }

// Second route for f, which shares no step with the first: for a fixed set F of Y the independent sets with this part in Y cancel
// unless every vertex of X has a neighbour in F. So f is the sum of (-1)^|F| over the sets F that meet every row.
// The time is 2^|Y|, so |Y| may be at most 30 here.
inline long alternating_count_by_subsets(const Bipartite& g) {
    if (g.ny > 30) { fputs("the second route for f allows at most 30 vertices in Y\n", stderr); exit(2); }
    long sum = 0;
    for (Mask F = 0; F < bit(g.ny); F++) {
        bool meets_all = true;
        for (Mask r : g.rows) if (!(r & F)) { meets_all = false; break; }
        if (meets_all) sum += size_of(F) & 1 ? -1 : 1;
    }
    return sum;
}

// Rank by elimination on the rows. pivot[b] holds a row whose lowest bit is b.
inline int rank_of(const std::vector<Mask>& rows) {
    Mask pivot[64] = {0};
    int rank = 0;
    for (Mask x : rows)
        while (x) {
            int b = lowest(x);
            if (!pivot[b]) { pivot[b] = x; rank++; break; }
            x ^= pivot[b];
        }
    return rank;
}
inline int rank_of(const Bipartite& g) { return rank_of(g.rows); }

// Reduced here means: no neighbourhood is contained in another one of the same class, and every vertex has at least two neighbours.
// These are the graphs that the search lists. An isolated edge is therefore not allowed.
inline bool is_reduced(const Bipartite& g) {
    for (const auto& family : {g.rows, g.columns()})
        for (size_t i = 0; i < family.size(); i++) {
            if (size_of(family[i]) < 2) return false;
            for (size_t j = 0; j < family.size(); j++) if (i != j && !(family[i] & ~family[j])) return false;
        }
    return true;
}

// Reduction that keeps f up to sign, and the homotopy type of the independence complex up to suspension:
//   - a vertex v is deleted if some other vertex w of the same class has N(w) inside N(v) (twins are the case of equality);
//   - a vertex with exactly one neighbour u is deleted together with u and all neighbours of u. This changes the sign of f and
//     suspends the complex once. An isolated edge is the special case in which nothing else is deleted.
// The result has zero = true if an isolated vertex appears (then f = 0 and the complex is contractible).
struct Reduction { Bipartite graph; int suspensions = 0; bool zero = false; };
inline Reduction reduce(const Bipartite& g) {
    Reduction r;
    Adjacency a(g);
    Mask left = a.all(), Y = first_bits(g.ny);
    for (bool again = true; again && !r.zero;) {
        again = false;
        for (Mask m = left; m && !again; m &= m - 1) {
            int w = lowest(m);
            Mask near = a.of[w] & left;
            if (!near) { r.zero = true; break; }
            if (size_of(near) == 1) { left &= ~(near | a.of[lowest(near)]); r.suspensions++; again = true; break; }
            Mask same = (bit(w) & Y ? Y : ~Y) & left & ~bit(w);
            for (Mask t = near; t && same; t &= t - 1) same &= a.of[lowest(t)];
            if (same) { left &= ~same; again = true; }   // w stays, so all of them may go at once
        }
    }
    if (r.zero) return r;
    int place[64], ny = 0;
    for (Mask m = left & Y; m; m &= m - 1) place[lowest(m)] = ny++;
    r.graph.ny = ny;
    for (Mask m = left & ~Y; m; m &= m - 1) {
        Mask row = 0;
        for (Mask t = a.of[lowest(m)] & left; t; t &= t - 1) row |= bit(place[lowest(t)]);
        r.graph.rows.push_back(row);
    }
    return r;
}

inline std::string rows_text(const Mask* rows, int n) {
    std::string s;
    for (int i = 0; i < n; i++) s += " " + std::to_string(rows[i]);
    return s;
}
inline long fibonacci(int n) { long a = 0, b = 1; while (n--) { long c = a + b; a = b; b = c; } return a; }
}  // namespace cg
