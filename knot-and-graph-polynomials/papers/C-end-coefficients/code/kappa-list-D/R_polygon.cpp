// Used for: program D: Proposition prop:values.
// Build and run: see README.md of the folder code.
// Truth 2: pairs of non-crossing chord sets inside and outside a polygon, for a given rank, without a limit on the larger class.
// The M chords of the smaller class Y are a non-crossing perfect matching of 2M points on the circle (one for each class under rotation and reflection).
// They leave 2M arcs. A chord of X joins two arcs on the outside; X is a set of pairwise non-crossing pairs of arcs. No planarity test and no tree is used.
// usage: [R_MINF=v] R_polygon RANK M [PART PARTS]
// With R_MINF only the graphs with |f| >= v are printed. The largest |f| for each pair of class sizes is printed on stderr in any case.
#include "R_canon.hpp"
#include <bitset>
typedef std::bitset<576> B; int R, M; Out o; unsigned long long nodes = 0, found = 0; long MINF = 0; std::map<int, std::pair<unsigned long long, long>> table;
// f by deleting an X-vertex or using it: f(G) = f(G - x) - f(G - N[x]). "rows" are the X-vertices inside the set "left" of Y-vertices.
// A Y-vertex without neighbours gives 0. A row that is empty gives 0. Without any vertex the value is 1.
static long f_quick(const W* rows, int n, W left) { W seen = 0; int k = 0, size = 99; for (int i = 0; i < n; i++) { if (!rows[i]) return 0; seen |= rows[i]; int c = __builtin_popcountll(rows[i]); if (c < size) { size = c; k = i; } } if (seen != left) return 0; if (!n) return 1;
    // Take a Y-vertex u of the smallest row: either u is deleted, or u is used and all rows that contain u disappear.
    W u = rows[k] & -rows[k], a[40], b[40]; int nb = 0; for (int i = 0; i < n; i++) { a[i] = rows[i] & ~u; if (!(rows[i] & u)) b[nb++] = rows[i]; }
    return (size == 1 ? 0 : f_quick(a, n, left & ~u)) - f_quick(b, nb, left & ~u); }
struct Job { std::vector<W> nb; std::vector<B> fit, contains; int np; std::vector<int> chosen;
    Job(const std::vector<int>& mate) { std::vector<std::pair<int, int>> d; int n = 2 * M; std::vector<int> name(n); int k = 0; for (int i = 0; i < n; i++) if (mate[i] > i) name[i] = name[mate[i]] = k++;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { W s = 0; for (int p = i + 1; p <= j; p++) s ^= W(1) << name[p]; if (__builtin_popcountll(s) >= 2) { d.push_back({i, j}); nb.push_back(s); } } // arc i lies between point i and point i+1
        np = (int)d.size(); fit.resize(np); contains.resize(M); if (np > 576) exit(9);
        for (int x = 0; x < np; x++) { for (int e = 0; e < M; e++) if (nb[x] >> e & 1) contains[e][x] = 1;
            for (int y = 0; y < np; y++) { auto [p, q] = d[x]; auto [s, t] = d[y]; bool cross = (p < s && s < q && q < t) || (s < p && p < t && t < q); if (!cross && (nb[x] & ~nb[y]) && (nb[y] & ~nb[x])) fit[x][y] = 1; } } }
    static W residue(W x, const std::vector<W>& basis) { for (W b : basis) x = std::min(x, x ^ b); return x; }
    void go(const B& in, B cand, const std::vector<W>& basis) { nodes++;
        if ((int)basis.size() == R) for (int x = (int)cand._Find_first(); x < np; x = (int)cand._Find_next(x)) if (residue(nb[x], basis)) cand[x] = 0;
        if (in.count() + cand.count() < (size_t)M) return;
        { std::vector<W> b = basis; for (int x = (int)cand._Find_first(); x < np && (int)b.size() < R; x = (int)cand._Find_next(x)) { W r = residue(nb[x], b); if (r) b.push_back(r); } if ((int)b.size() < R) return; }
        B need = cand; bool open = false; size_t size = 9999;
        for (int e = 0; e < M; e++) { size_t h = (contains[e] & in).count(); if (h < 2) { B q = contains[e] & cand; size_t c = q.count(); if (h + c < 2) return; if (c < size) { size = c; need = q; } open = true; }
            for (int g = 0; g < M; g++) if (g != e) { B w = contains[e] & ~contains[g]; if ((w & in).any()) continue; B q = w & cand; size_t c = q.count(); if (!c) return; if (c < size) { size = c; need = q; } open = true; } }
        if (!open && (int)basis.size() == R && (int)chosen.size() >= M) { std::vector<W> rows; for (int x : chosen) rows.push_back(nb[x]); if (!good(M, rows)) { puts("not reduced"); exit(8); } found++; long f = labs(f_quick(rows.data(), (int)rows.size(), (W(1) << M) - 1)); auto& t = table[(int)rows.size()]; t.first++; t.second = std::max(t.second, f); if (f >= MINF) o.add(M, rows); }
        for (int x = (int)need._Find_first(); x < np; x = (int)need._Find_next(x)) { B i2 = in; i2[x] = 1; cand[x] = 0; std::vector<W> b = basis; W r = residue(nb[x], b); if (r) b.push_back(r); chosen.push_back(x); go(i2, cand & fit[x], b); chosen.pop_back(); } } };
int main(int c, char** v) { if (getenv("R_MINF")) MINF = atol(getenv("R_MINF")); R = atoi(v[1]); M = atoi(v[2]); int part = c > 4 ? atoi(v[3]) : 0, parts = c > 4 ? atoi(v[4]) : 1; int n = 2 * M;
    std::set<std::vector<int>> all; std::vector<int> mate(n, -1); auto gen = [&](auto&& self, int p, std::vector<int>& st) -> void { if (p == n) { if (!st.empty()) return;
            // Keep the matching only if no rotation or reflection of it comes earlier in the lexicographic order.
            for (int s = 0; s < n; s++) for (int d = 0; d < 2; d++) for (int i = 0; i < n; i++) { int j = d ? (s - i + n) % n : (i + s) % n, w = d ? (s - mate[j] + n) % n : (mate[j] - s + n) % n; if (w < mate[i]) return; if (w > mate[i]) break; }
            all.insert(mate); return; }
        if ((int)st.size() < n - p) { st.push_back(p); self(self, p + 1, st); st.pop_back(); } if (!st.empty()) { int q = st.back(); st.pop_back(); mate[p] = q; mate[q] = p; self(self, p + 1, st); st.push_back(q); } };
    std::vector<int> st; gen(gen, 0, st); int k = 0; for (auto& g : all) if (k++ % parts == part) { Job j(g); B none, cand; for (int x = 0; x < j.np; x++) cand[x] = 1; j.go(none, cand, {}); }
    o.print(); fprintf(stderr, "rank %d, %d chords in Y, %zu matchings, part %d of %d: %llu nodes, %llu found, %zu classes\n", R, M, all.size(), part, parts, nodes, found, o.lines.size());
    for (auto& [k, x] : table) fprintf(stderr, "sizes %d %d %d found %llu largest %ld\n", R, M, k, x.first, x.second); }
