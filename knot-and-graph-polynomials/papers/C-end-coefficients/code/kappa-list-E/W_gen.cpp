// Used for: program E: Proposition prop:values, Theorem thm:twelve.
// Build and run: see README.md of the folder code.
// W_gen.cpp: S_gen.cpp of referee S with larger limits (11 words of 64 pairs of arcs, at most 19 chords in Y); nothing else was changed.
// Generator of referee S. It lists the reduced bipartite circle graphs with rho = R in which every vertex has at least two
// neighbours. No code is taken from Q_list.cpp or R_polygon.cpp.
// Y is a set of n disjoint chords inside the circle (a word of n pairs of brackets, one for each class under the dihedral group).
// X is a set of pairs of the 2n arcs between the ends of these chords, no two of which alternate.
// Mode "brute": the search only uses the two conditions that every subset inherits (no two pairs alternate, no neighbourhood
//   contains another one) and tests all other conditions at the end, for every set X. There is no bound on |X|, and n runs to NMAX.
// Mode "fast": include-or-exclude search. A list of the conditions that are still open is handed down.
// usage: S_gen brute|fast R N MINF PART PARTS      output: R n m |f| rows (one line for each isomorphism class)
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
using namespace std; typedef uint64_t U;
int R, N, MINF, NW; bool brute; U sets_found = 0, nodes = 0; map<int, pair<U, long>> tab;
struct Bits { U w[11]; };
static inline bool meets(const Bits& a, const Bits& b) { for (int i = 0; i < NW; i++) if (a.w[i] & b.w[i]) return true; return false; }
static inline int meetcount(const Bits& a, const Bits& b) { int c = 0; for (int i = 0; i < NW; i++) c += __builtin_popcountll(a.w[i] & b.w[i]); return c; }
static inline bool has(const Bits& a, int i) { return a.w[i >> 6] >> (i & 63) & 1; }
static inline void put(Bits& a, int i) { a.w[i >> 6] |= U(1) << (i & 63); }
static inline void drop(Bits& a, int i) { a.w[i >> 6] &= ~(U(1) << (i & 63)); }

// f by the rule for a vertex with one neighbour and by deleting a neighbour of a vertex of smallest degree. a = adjacency, s = present vertices.
static long value(const U* a, U s) { long sign = 1;
    for (;;) { if (!s) return sign; int v = -1, d = 99;
        for (U m = s; m; m &= m - 1) { int x = __builtin_ctzll(m), k = __builtin_popcountll(a[x] & s); if (k < d) { d = k; v = x; if (k < 2) break; } }
        if (d == 0) return 0;
        int u = __builtin_ctzll(a[v] & s); U without = s & ~(U(1) << u);
        if (d == 1) { sign = -sign; s = without & ~a[u]; continue; }
        return sign * (value(a, without) - value(a, without & ~a[u])); } }

struct G { int n; vector<U> a; vector<U> col; };
static U mixer(U x) { x += 0x9e3779b97f4a7c15ull; x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9ull; x = (x ^ x >> 27) * 0x94d049bb133111ebull; return x ^ x >> 31; }
static void colour(G& g) { g.col.assign(g.n, 1); for (int k = 0; k < 6; k++) { vector<U> c(g.n); for (int v = 0; v < g.n; v++) { U t = 0; for (int w = 0; w < g.n; w++) if (g.a[v] >> w & 1) t += mixer(g.col[w]); c[v] = mixer(t ^ mixer(g.col[v] + 7)); } g.col = c; } }
// Exact test: extend a partial map vertex by vertex, in an order in which each vertex has as many earlier neighbours as possible.
static bool iso(const G& g, const G& h) { if (g.n != h.n) return false; vector<int> ord; U in = 0; for (int k = 0; k < g.n; k++) { int b = -1, q = -1; for (int v = 0; v < g.n; v++) if (!(in >> v & 1)) { int c = __builtin_popcountll(g.a[v] & in); if (c > q) q = c, b = v; } ord.push_back(b); in |= U(1) << b; }
    vector<int> to(g.n); auto rec = [&](auto&& self, int k, U used) -> bool { if (k == g.n) return true; int v = ord[k];
        for (int w = 0; w < h.n; w++) if (!(used >> w & 1) && h.col[w] == g.col[v]) { bool ok = true; for (int i = 0; i < k; i++) if ((g.a[v] >> ord[i] & 1) != (h.a[w] >> to[ord[i]] & 1)) { ok = false; break; } if (ok) { to[v] = w; if (self(self, k + 1, used | U(1) << w)) return true; } } return false; }; return rec(rec, 0, 0); }
map<U, vector<G>> classes; size_t nclasses = 0;

static int rank2(vector<U> v) { int k = 0; for (int b = 0; b < 64; b++) { int p = -1; for (int i = k; i < (int)v.size(); i++) if (v[i] >> b & 1) { p = i; break; } if (p < 0) continue; swap(v[k], v[p]); for (int i = 0; i < (int)v.size(); i++) if (i != k && v[i] >> b & 1) v[i] ^= v[k]; k++; } return k; }
// All conditions, tested from the definition.
static bool valid(const vector<U>& rows) { int m = rows.size(); if (m < N || rank2(rows) != R) return false; vector<U> c(N, 0); for (int i = 0; i < m; i++) { if (__builtin_popcountll(rows[i]) < 2) return false; for (int e = 0; e < N; e++) if (rows[i] >> e & 1) c[e] |= U(1) << i; }
    for (int e = 0; e < N; e++) { if (__builtin_popcountll(c[e]) < 2) return false; for (int g = 0; g < N; g++) if (g != e && !(c[e] & ~c[g])) return false; }
    for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) if (i != j && !(rows[i] & ~rows[j])) return false; return true; }
static void report(const vector<U>& rows) { sets_found++; int m = rows.size(); G g; g.n = N + m; g.a.assign(g.n, 0); for (int i = 0; i < m; i++) for (int e = 0; e < N; e++) if (rows[i] >> e & 1) g.a[N + i] |= U(1) << e, g.a[e] |= U(1) << (N + i);
    long f = labs(value(g.a.data(), (U(1) << g.n) - 1)); auto& t = tab[m]; t.first++; t.second = max(t.second, f); if (f < MINF) return;
    if (!valid(rows)) { puts("INVALID"); exit(3); }
    colour(g); U h = g.n; for (U c : g.col) h += mixer(c); auto& b = classes[h]; for (auto& x : b) if (iso(g, x)) return; b.push_back(g); nclasses++;
    printf("%d %d %d %ld", R, N, m, f); for (U r : rows) printf(" %llu", (unsigned long long)r); puts(""); }

struct Work { int np; vector<U> nb; vector<Bits> ok, fam; vector<int> want; vector<U> rows;
    Work(const vector<int>& mate) { vector<pair<int, int>> p; for (int i = 0; i < 2 * N; i++) for (int j = i + 1; j < 2 * N; j++) { U s = 0; int id = 0; for (int q = 0; q < 2 * N; q++) if (mate[q] > q) { bool a = q > i && q <= j, b = mate[q] > i && mate[q] <= j; if (a != b) s |= U(1) << id; id++; } if (__builtin_popcountll(s) > 1) p.push_back({i, j}), nb.push_back(s); }
        np = p.size(); NW = (np + 63) / 64; if (NW > 11) exit(4); Bits z; memset(&z, 0, sizeof z); ok.assign(np, z);
        for (int x = 0; x < np; x++) for (int y = 0; y < np; y++) { int a = p[x].first, b = p[x].second, c = p[y].first, d = p[y].second; bool in1 = a < c && c < b, in2 = a < d && d < b, on = c == a || c == b || d == a || d == b; if ((on || in1 == in2) && (nb[x] & ~nb[y]) && (nb[y] & ~nb[x])) put(ok[x], y); }
        for (int e = 0; e < N; e++) { Bits b = z; for (int x = 0; x < np; x++) if (nb[x] >> e & 1) put(b, x); fam.push_back(b); want.push_back(2); }
        for (int e = 0; e < N; e++) for (int g = 0; g < N; g++) if (g != e) { Bits b = z; for (int x = 0; x < np; x++) if ((nb[x] >> e & 1) && !(nb[x] >> g & 1)) put(b, x); fam.push_back(b); want.push_back(1); } }
    void all(int from, const Bits& cand) { nodes++; if (valid(rows)) report(rows); for (int x = from; x < np; x++) if (has(cand, x)) { Bits c; for (int i = 0; i < NW; i++) c.w[i] = cand.w[i] & ok[x].w[i]; rows.push_back(nb[x]); all(x + 1, c); rows.pop_back(); } }
    // piv: rows in reduced form, piv[b] has lowest bit b. open: pairs (family, number of elements still wanted).
    static U red(U x, const U* piv) { for (U m = x; m;) { int b = __builtin_ctzll(m); if (piv[b]) { x ^= piv[b]; } m = x & ~((U(2) << b) - 1); } return x; }
    static bool inspan(U x, const U* piv) { while (x) { int b = __builtin_ctzll(x); if (!piv[b]) return false; x ^= piv[b]; } return true; }
    static bool insert(U x, U* piv) { while (x) { int b = __builtin_ctzll(x); if (!piv[b]) { piv[b] = x; return true; } x ^= piv[b]; } return false; }
    void go(Bits cand, const U* piv, int rk, const vector<pair<int, int>>& open) { nodes++;
        if (rk == R) for (int i = 0; i < NW; i++) for (U m = cand.w[i]; m; m &= m - 1) if (!inspan(nb[64 * i + __builtin_ctzll(m)], piv)) cand.w[i] &= ~(m & -m);
        for (;;) { int left = 0; for (int i = 0; i < NW; i++) left += __builtin_popcountll(cand.w[i]); if ((int)rows.size() + left < N) return;
            int best = 9999, which = -1; for (auto& o : open) { int c = meetcount(fam[o.first], cand); if (c < o.second) return; if (c - o.second < best) best = c - o.second, which = o.first; }
            if (rk < R) { U q[20]; memcpy(q, piv, sizeof q); int k = rk; for (int i = 0; i < NW && k < R; i++) for (U m = cand.w[i]; m && k < R; m &= m - 1) k += insert(nb[64 * i + __builtin_ctzll(m)], q); if (k < R) return; }
            if (which < 0) { // every remaining condition holds or concerns the rank or the size
                if (rk == R && (int)rows.size() >= N) report(rows);
                for (int x = 0; x < np; x++) if (has(cand, x)) { drop(cand, x); take(x, cand, piv, rk, open); } return; }
            int x = 0; for (int i = 0; i < NW; i++) if (U m = fam[which].w[i] & cand.w[i]) { x = 64 * i + __builtin_ctzll(m); break; }
            drop(cand, x); take(x, cand, piv, rk, open); } } // first all sets with x, then the loop continues without x
    void take(int x, const Bits& cand, const U* piv, int rk, const vector<pair<int, int>>& open) { Bits c; for (int i = 0; i < NW; i++) c.w[i] = cand.w[i] & ok[x].w[i]; U q[20]; memcpy(q, piv, sizeof q); int k = rk + insert(nb[x], q); vector<pair<int, int>> o; o.reserve(open.size()); for (auto& y : open) { int w = y.second - has(fam[y.first], x); if (w) o.push_back({y.first, w}); } rows.push_back(nb[x]); go(c, q, k, o); rows.pop_back(); }
    void start() { Bits c; memset(&c, 0, sizeof c); for (int x = 0; x < np; x++) put(c, x); if (brute) { all(0, c); return; } U piv[20] = {0}; vector<pair<int, int>> o; for (size_t i = 0; i < fam.size(); i++) o.push_back({(int)i, want[i]}); go(c, piv, 0, o); } };

int main(int c, char** v) { brute = !strcmp(v[1], "brute"); R = atoi(v[2]); N = atoi(v[3]); MINF = atoi(v[4]); int part = atoi(v[5]), parts = atoi(v[6]), L = 2 * N; U count = 0; if (N > 19 || R > 19) return 5;
    // Bracket words; the word is described by d[i] = (partner of i) - i modulo 2n, so rotations are cyclic shifts of d.
    string w(L, ' '); vector<int> d(L), e(L), mate(L); auto gen = [&](auto&& self, int i, int depth, vector<int>& st) -> void { if (i == L) {
            for (int q = 0; q < L; q++) { d[q] = (mate[q] - q + L) % L; } for (int q = 0; q < L; q++) e[(L - q) % L] = L - d[q];
            for (auto* s : {&d, &e}) for (int t = 0; t < L; t++) for (int q = 0; q < L; q++) { int y = (*s)[(q + t) % L]; if (y < d[q]) return; if (y > d[q]) break; }
            if (count++ % parts == (U)part) Work(mate).start(); return; }
        if (depth < L - i) { st.push_back(i); self(self, i + 1, depth + 1, st); st.pop_back(); } if (depth) { int a = st.back(); st.pop_back(); mate[a] = i; mate[i] = a; self(self, i + 1, depth - 1, st); st.push_back(a); } };
    vector<int> st; gen(gen, 0, 0, st);
    fprintf(stderr, "done R %d N %d part %d/%d words %llu nodes %llu sets %llu classes %zu\n", R, N, part, parts, (unsigned long long)count, (unsigned long long)nodes, (unsigned long long)sets_found, nclasses);
    for (auto& t : tab) fprintf(stderr, "sizes %d %d %d %llu largest %ld\n", R, N, t.first, (unsigned long long)t.second.first, t.second.second); }
