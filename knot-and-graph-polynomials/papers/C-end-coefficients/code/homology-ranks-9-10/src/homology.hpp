// Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
// Build and run: see README.md of the folder code.
// Reduced homology of the independence complex Ind(G) of a graph with at most 64 vertices, by deleting vertices.
// New code; the method and the two criteria for a wedge of spheres are those of D9_homology.hpp and D11_cells.hpp, whose proofs D11 checked.
// c[k] is the number of cells of dimension k-1 besides the base point, so c[0] = 1 is the empty graph (the sphere of dimension -1).
// perfect: every boundary map is zero, so the homology is free over Z with ranks c. wedge: Ind(G) is proved to be contractible or a
// wedge of spheres. Without `perfect` the sum of c is only an upper bound for the total rank b.
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
typedef uint64_t U;
constexpr int DEG = 22;
struct Cells { uint16_t c[DEG]; bool perfect, wedge;
    int sum() const { int s = 0; for (int x : c) s += x; return s; }
    int alt() const { int s = 0; for (int k = 0; k < DEG; k++) s += k & 1 ? -c[k] : c[k]; return s < 0 ? -s : s; }
    int support() const { int s = 0; for (int x : c) s += x != 0; return s; }
    int low() const { for (int k = 0; k < DEG; k++) if (c[k]) return k; return 1000; }
    int high() const { for (int k = DEG; k-- > 0;) if (c[k]) return k; return -1000; } };
static_assert(sizeof(Cells) == 2 * DEG + 2);
// A number that does not fit ends the program, so that no result can be wrong without notice.
static inline uint16_t fit(long x) { if (x > 65535) { puts("a Betti number is too large"); exit(9); } return (uint16_t)x; }
static inline Cells none() { Cells r; memset(&r, 0, sizeof r); r.perfect = r.wedge = true; return r; }

struct Homology { const U* nb = nullptr;
    struct Slot { U key; uint32_t stamp; Cells v; }; std::vector<Slot> table; uint32_t stamp = 0; size_t used = 0;   // results for vertex sets of the present graph
    Homology() : table(1 << 12) { for (auto& s : table) s.stamp = 0; }
    static size_t place(U k) { k *= 0x9e3779b97f4a7c15ull; return k ^ k >> 29; }
    Slot* look(U k) { size_t m = table.size() - 1, i = place(k) & m; while (table[i].stamp == stamp && table[i].key != k) i = (i + 1) & m; return &table[i]; }
    void store(U k, const Cells& v) { if (2 * ++used > table.size()) { std::vector<Slot> old(2 * table.size()); for (auto& s : old) s.stamp = 0; old.swap(table); for (auto& s : old) if (s.stamp == stamp) *look(s.key) = s; }
        Slot* s = look(k); s->key = k; s->stamp = stamp; s->v = v; }
    Cells of(const U* a, U all) { nb = a; if (!++stamp) { for (auto& s : table) s.stamp = 0; stamp = 1; } used = 0; return run(all); }
    static int bit(U m) { return __builtin_ctzll(m); }
    // Three equalities of homotopy types are used as long as possible: an isolated vertex gives a contractible complex; a vertex with the only
    // neighbour u gives the suspension of G-N[u]; v is deleted if some w that is not adjacent to v has N(w) inside N(v).
    Cells run(U S) { int up = 0;
        for (bool again = true; again && S;) { again = false;
            for (U m = S; m; m &= m - 1) { int w = bit(m); U n = nb[w] & S; if (!n) return none();
                if (!(n & (n - 1))) { S &= ~(n | nb[bit(n)]); up++; again = true; break; }
                U d = S & ~nb[w] & ~(U(1) << w); for (U t = n; t && d; t &= t - 1) d &= nb[bit(t)];
                if (d) { S &= ~d; again = true; break; } } }   // every element of d may go: w stays, and it is not adjacent to any of them
        Cells r; if (!S) { r = none(); r.c[0] = 1; } else r = core(S);
        if (up) { if (r.high() + up >= DEG) { puts("a degree is too large"); exit(9); } memmove(r.c + up, r.c, sizeof(uint16_t) * (DEG - up)); memset(r.c, 0, sizeof(uint16_t) * up); }
        return r; }
    Cells core(U S) { { Slot* s = look(S); if (s->stamp == stamp) return s->v; }
        U K = S & -S; for (U f = K; f;) { U g = 0; for (; f; f &= f - 1) g |= nb[bit(f)] & S; f = g & ~K; K |= g; }
        Cells r;
        if (K != S) { Cells a = run(K), b = run(S & ~K); r = none(); r.perfect = a.perfect && b.perfect; r.wedge = a.wedge && b.wedge;   // the join of the two complexes
            for (int i = 0; i < DEG; i++) if (a.c[i]) for (int j = 0; j < DEG; j++) if (b.c[j]) { if (i + j >= DEG) { puts("a degree is too large"); exit(9); } r.c[i + j] = fit(r.c[i + j] + long(a.c[i]) * b.c[j]); }
            store(S, r); return r; }
        // Order of the vertices that are tried: first the neighbours of a vertex of smallest degree, then the others.
        int least = 99, x = 0; for (U m = S; m; m &= m - 1) { int k = __builtin_popcountll(nb[bit(m)] & S); if (k < least) least = k, x = bit(m); }
        U first = nb[x] & S; bool have = false; int best = 0;
        for (int pass = 0; pass < 2; pass++) for (U m = pass ? S & ~first : first; m; m &= m - 1) { int v = bit(m);
            Cells p = run(S & ~(U(1) << v)), q = run(S & ~(U(1) << v) & ~nb[v]), t = p; bool meet = false;
            if (q.c[DEG - 1]) { puts("a degree is too large"); exit(9); }
            for (int k = 0; k + 1 < DEG; k++) if (q.c[k]) { t.c[k + 1] = fit(long(t.c[k + 1]) + q.c[k]); meet |= p.c[k] != 0; }
            t.perfect = p.perfect && q.perfect && !meet; t.wedge = t.perfect && ((p.wedge && q.wedge && q.high() < p.low()) || t.high() - t.low() <= 1);
            int score = 4 * t.sum() + (t.perfect ? 0 : 2) + (t.wedge ? 0 : 1); if (!have || score < best) r = t, best = score, have = true;
            if (r.wedge) { store(S, r); return r; } }
        store(S, r); return r; } };
