// Used for: Theorem thm:betti, ranks up to 8.
// Build and run: see README.md of the folder code.
// List all reduced bipartite circle graphs with rho = r in which every vertex has at least two neighbours, up to isomorphism.
// Method (no cut spaces, no Naji equations, no search for chords): the vertices of the smaller class Y are the edges of a tree T,
// the vertices of X are paths of T between two points, and the graph is a circle graph exactly when T together with the
// edges X (one edge for each pair of end points) is planar (de Fraysseix; one direction is proved in Section 9 of Paper 4).
// rho = number of points minus number of components of the graph with the edges X only.
// usage: [Q_MINF=v] Q_list RANK CAP PART PARTS [SMALLEST_Y LARGEST_Y]    With Q_MINF only graphs with |f| >= v are printed; the
//        largest |f| for every pair of class sizes is printed on stderr in any case.
//       CAP: largest class size that is allowed (3r-3 needs no theorem, 2r-1 uses Theorem 9.x)
#include "../kappa-list-C/Q_graph.hpp"
// D11 version of program C: the search is unchanged, report() counts cells with D11_cells.hpp for every hit.
static unsigned long SAMPLE = getenv("D11_SAMPLE") ? atol(getenv("D11_SAMPLE")) : 1;
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#include <set>
typedef boost::adjacency_list<boost::vecS, boost::vecS, boost::undirectedS> BG;
struct Mask { u64 w[3]; Mask(u64 x = 0) : w{x, 0, 0} {} explicit operator bool() const { return w[0] | w[1] | w[2]; } // set of at most 192 paths
    bool operator==(const Mask& o) const { return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2]; } bool operator!() const { return !bool(*this); } };
#define OP(o) static inline Mask operator o(Mask a, const Mask& b) { for (int i = 0; i < 3; i++) a.w[i] = a.w[i] o b.w[i]; return a; } static inline Mask& operator o##=(Mask& a, const Mask& b) { return a = a o b; }
OP(&) OP(|)
static inline Mask operator~(Mask a) { for (u64& x : a.w) x = ~x; return a; }
static inline Mask one(int i) { Mask m; m.w[i >> 6] = 1ull << (i & 63); return m; }
static inline int cnt(const Mask& m) { return __builtin_popcountll(m.w[0]) + __builtin_popcountll(m.w[1]) + __builtin_popcountll(m.w[2]); }
static inline int low(const Mask& m) { return m.w[0] ? __builtin_ctzll(m.w[0]) : m.w[1] ? 64 + __builtin_ctzll(m.w[1]) : 128 + __builtin_ctzll(m.w[2]); }
#define EACH(i, M) for (Mask _m = (M); _m && ((i = low(_m)), true); _m &= ~one(i))
#include "D11_cells.hpp"
struct Tally { u64 n = 0, more = 0, several = 0, zero = 0, imperfect = 0, nowedge = 0, wide = 0; int f = 0, b = 0, deg = 0, bmore = 0; }; static std::map<std::pair<int, int>, Tally> tally;
int R, CAP; u64 nodes = 0, hits = 0; Classes found; long MINF = 0; std::map<std::pair<int, int>, std::pair<u64, long>> best;   // class sizes -> number of hits, largest |f|
// The value of f by deleting vertices.
static long by_deletion(const Graph& g, u64 left) { if (!left) return 1; int v = 0, most = -1; for (u64 m = left; m; m &= m - 1) { int p = __builtin_ctzll(m), d = __builtin_popcountll(g.a[p] & left); if (!d) return 0;
        if (d == 1) { int u = __builtin_ctzll(g.a[p] & left); return -by_deletion(g, left & ~(1ull << u) & ~g.a[u]); } if (d > most) { most = d; v = p; } }
    return by_deletion(g, left & ~(1ull << v)) - by_deletion(g, left & ~(1ull << v) & ~g.a[v]); }
struct Tree { int n; vector<std::pair<int, int>> e; };
static std::string form(const vector<vector<int>>& a, int v, int p) { vector<std::string> s; for (int w : a[v]) if (w != p) s.push_back(form(a, w, v)); std::sort(s.begin(), s.end()); std::string t = "("; for (auto& x : s) t += x; return t + ")"; }
static vector<vector<int>> nb(const Tree& t) { vector<vector<int>> a(t.n); for (auto [x, y] : t.e) { a[x].push_back(y); a[y].push_back(x); } return a; }
static vector<Tree> trees(int n) { vector<Tree> l{{1, {}}}; for (int k = 2; k <= n; k++) { std::map<std::string, Tree> s; for (auto& t : l) for (int v = 0; v < k - 1; v++) { Tree u = t; u.n = k; u.e.push_back({v, k - 1}); auto a = nb(u); std::string b; for (int x = 0; x < k; x++) b = std::max(b, form(a, x, -1)); s.emplace(b, u); } l.clear(); for (auto& x : s) l.push_back(x.second); } return l; }

struct Search {
    Tree t; int m, np; vector<std::pair<int, int>> ends; vector<u32> path; vector<Mask> has, compatible; vector<vector<int>> swaps; vector<int> chosen;
    Search(const Tree& T) : t(T), m(T.n - 1) {
        auto a = nb(t); vector<vector<u32>> P(t.n, vector<u32>(t.n, 0));
        for (int s = 0; s < t.n; s++) { auto go = [&](auto&& self, int v, int p) -> void { for (int w : a[v]) if (w != p) { int k = 0; while (!(t.e[k] == std::make_pair(v, w) || t.e[k] == std::make_pair(w, v))) k++; P[s][w] = P[s][v] | 1u << k; self(self, w, v); } }; go(go, s, -1); }
        vector<vector<int>> id(t.n, vector<int>(t.n, -1));
        for (int x = 0; x < t.n; x++) for (int y = x + 1; y < t.n; y++) if (__builtin_popcount(P[x][y]) >= 2) { id[x][y] = id[y][x] = (int)path.size(); path.push_back(P[x][y]); ends.push_back({x, y}); }
        np = (int)path.size(); if (np > 192) { puts("too many paths"); exit(1); }
        has.assign(m, 0); compatible.assign(np, 0);
        for (int i = 0; i < np; i++) { for (int e = 0; e < m; e++) if (path[i] >> e & 1) has[e] |= one(i);
            for (int j = 0; j < np; j++) if ((path[i] & ~path[j]) && (path[j] & ~path[i])) compatible[i] |= one(j); }
        // Symmetries of T that exchange two equal branches at a point; a swap is given by its action on the paths.
        for (int v = 0; v < t.n; v++) for (int x : a[v]) for (int y : a[v]) if (x < y && form(a, x, v) == form(a, y, v)) {
            vector<int> p(t.n); for (int i = 0; i < t.n; i++) p[i] = i;
            auto match = [&](auto&& self, int x1, int px, int y1, int py) -> void { p[x1] = y1; p[y1] = x1; vector<std::pair<std::string, int>> A, B; for (int w : a[x1]) if (w != px) A.push_back({form(a, w, x1), w}); for (int w : a[y1]) if (w != py) B.push_back({form(a, w, y1), w}); std::sort(A.begin(), A.end()); std::sort(B.begin(), B.end()); for (size_t i = 0; i < A.size(); i++) self(self, A[i].second, x1, B[i].second, y1); };
            match(match, x, v, y, v); vector<int> q(np); for (int i = 0; i < np; i++) q[i] = id[p[ends[i].first]][p[ends[i].second]]; swaps.push_back(q); }
    }
    Mask act(const vector<int>& q, Mask s) const { Mask o = 0; int i; EACH(i, s) o |= one(q[i]); return o; }
    bool planar(int extra) const { BG g(t.n); for (auto [x, y] : t.e) add_edge(x, y, g); for (int c : chosen) add_edge(ends[c].first, ends[c].second, g); add_edge(ends[extra].first, ends[extra].second, g);
        if ((int)num_edges(g) > 3 * t.n - 6) return false; return boost::boyer_myrvold_planarity_test(g); }
    static int find(int* p, int x) { while (p[x] != x) x = p[x]; return x; }
    int join(int* p, Mask s) const { int k = 0, i; EACH(i, s) { int x = find(p, ends[i].first), y = find(p, ends[i].second); if (x != y) { p[x] = y; k++; } } return k; }
    // Is there still a set that satisfies all conditions? If so, `branch` is a set of which at least one element is needed (or 0 when nothing is open).
    bool open(Mask in, Mask cand, Mask& branch) const { branch = 0; int best = 1000;
        if (cnt(in) + cnt(cand) < m || cnt(in) > CAP) return false;
        for (int e = 0; e < m; e++) { int h = cnt(has[e] & in); Mask o = has[e] & cand; int c = cnt(o); if (h < 2) { if (h + c < 2) return false; if (c < best) { best = c; branch = o; } }
            for (int d = 0; d < m; d++) if (d != e && !(has[e] & ~has[d] & in)) { Mask q = has[e] & ~has[d] & cand; int k = cnt(q); if (!k) return false; if (k < best) { best = k; branch = q; } } }
        int p[32]; for (int i = 0; i < t.n; i++) p[i] = i; return join(p, in | cand) >= R; }
    void run(Mask in, Mask cand, const vector<int>& sym) { nodes++; Mask branch;
        int p[32]; for (int i = 0; i < t.n; i++) p[i] = i; int rank = join(p, in), i; if (rank > R) return;
        if (rank == R) EACH(i, cand) if (find(p, ends[i].first) != find(p, ends[i].second)) cand &= ~(one(i));
        if (cnt(in) == CAP) cand = 0;
        if (!open(in, cand, branch)) return;
        EACH(i, cand) if (!planar(i)) cand &= ~(one(i));
        if (!open(in, cand, branch)) return;
        if (!branch) { if (rank == R && (int)chosen.size() >= m) report(); branch = cand; }
        vector<int> keep; for (int s : sym) if (act(swaps[s], in) == in && act(swaps[s], cand) == cand && act(swaps[s], branch) == branch) keep.push_back(s);
        while (branch) { int c = low(branch); Mask orbit = one(c); for (;;) { Mask o = orbit; for (int s : keep) o |= act(swaps[s], o); if (o == orbit) break; orbit = o; }
            chosen.push_back(c); run(in | one(c), cand & compatible[c] & ~(one(c)), keep_all(sym)); chosen.pop_back();
            cand &= ~orbit; branch &= ~orbit; } }
    const vector<int>& keep_all(const vector<int>& s) const { return s; }
    void report() { hits++; vector<u32> rows; for (int c : chosen) rows.push_back(path[c]); Graph g = bipartite(m, rows); CellCounter cc(g.a); Cells r = cc.get((1ull << g.n) - 1); auto& s = tally[{m, (int)rows.size()}]; int f = r.alt(), b = r.sum();
        s.n++; s.f = std::max(s.f, f); s.b = std::max(s.b, b); s.more += b > f; s.several += r.support() > 1; s.deg = std::max(s.deg, r.support()); s.zero += b == 0; s.imperfect += !r.perfect; s.nowedge += !r.wedge; if (r.support() && r.high() - r.low() > 1) s.wide++; if (b > f) s.bmore = std::max(s.bmore, b);
        if (!r.wedge) { printf("NOT CERTIFIED %d %d x rows", R, m); for (u32 x : rows) printf(" %u", x); puts(""); } }
};
int main(int c, char** v) { if (c < 5) return 2; if (getenv("Q_MINF")) MINF = atol(getenv("Q_MINF")); R = atoi(v[1]); CAP = atoi(v[2]); int part = atoi(v[3]), parts = atoi(v[4]), k = 0, first = c > 5 ? atoi(v[5]) : R, last = c > 6 ? atoi(v[6]) : CAP;
    for (int m = first; m <= last; m++) { auto l = trees(m + 1); u64 n0 = nodes, h0 = hits; for (auto& t : l) if (k++ % parts == part) { Search s(t); vector<int> sym(s.swaps.size()); for (size_t i = 0; i < sym.size(); i++) sym[i] = (int)i; Mask all; for (int i = 0; i < s.np; i++) all |= one(i); s.run(0, all, sym); }
        fprintf(stderr, "rank %d, %d edges in T, %zu trees, part %d of %d: %llu nodes, %llu hits, %zu graphs so far\n", R, m, l.size(), part, parts, (unsigned long long)(nodes - n0), (unsigned long long)(hits - h0), found.size); }
    for (auto& [k, x] : tally) printf("sizes %d %d %d graphs %llu largest_f %d largest_b %d b>f %llu (largest %d) several_degrees %llu most_degrees %d contractible_homology %llu torsion_not_excluded %llu wedge_not_shown %llu wide %llu\n", R, k.first, k.second, (unsigned long long)x.n, x.f, x.b, (unsigned long long)x.more, x.bmore, (unsigned long long)x.several, x.deg, (unsigned long long)x.zero, (unsigned long long)x.imperfect, (unsigned long long)x.nowedge, (unsigned long long)x.wide); }
