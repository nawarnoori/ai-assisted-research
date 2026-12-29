// Used for: programs F and G: Theorem thm:twelve and Remark rem:thirteen.
// Build and run: see README.md of the folder code.
// All reduced bipartite circle graphs G with rho(G) = r, class sizes a and b, |f| >= t, no separate single edge and two adjacent vertices of degree 2,
// from complete lists of graphs of smaller rank.   usage: Q2_extend r a b t TABLE LIST...
// Step I of Paper 4: let e, x be the adjacent vertices of degree 2, N(e) = {x,u}, N(x) = {e,e'}. Then f(G) = f(G1) - f(G2) with
// G2 = G - {x,u,e,e'} (classes a-2, b-2, rank <= r-1) and G1 = G2 - N(u) - N(e') (rank <= r-2, each class loses at least 3).
// So |f(G2)| >= t2 = t - M(r-2;a-3,b-3). G2 becomes reduced when dominated vertices are deleted one at a time; the result (the core)
// has the same f, so it is, up to separate single edges, in the lists if they contain all reduced graphs with rank <= r-1, classes at most a-2, b-2 and |f| >= t2.
// The program puts the deleted vertices back in every possible way and then adds x, u, e, e' in every possible way. Sets of
// neighbours are only given up when Naji's equations have no solution, which is impossible for a circle graph.
// Second way (environment Q_FROM_G1=1): start from G1. |f(G1)| >= t1 = t - M(r-1;a-2,b-2), and the core of G1 is a reduced graph of rank
// at most r-2 in the lists. G2 arises from this core by adding vertices with arbitrary neighbours until the classes have a-2 and b-2 vertices.
// Then only graphs G2 with |f(G2)| >= t - M(r-2;a-3,b-3) are used, and the rest is the same. Here TABLE must also have upper bounds for rank r-1.
// TABLE: lines "rank x y largest" from complete lists; ranks up to r-2 are used. LIST: lines "rank m n f rows..." of Q2_list.
#include "Q2_graph.hpp"
#include <bitset>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
typedef std::bitset<1024> Row; const int RIGHT = 1023;
u64 tests = 0;
// Naji's equations: b(x,y)+b(y,x)=1 for an edge xy; b(x,y)=b(x,z) for an edge yz with x adjacent to neither;
// b(y,z)+b(z,y)+b(x,y)+b(x,z)=1 for x adjacent to y and z (never adjacent to each other here, since the graph is bipartite).
static bool naji(const Graph& g) { tests++; int n = g.n; vector<int> up(n * n), par(n * n, 0); for (int i = 0; i < n * n; i++) up[i] = i;
    auto find = [&](int i, int& p) { p = 0; while (up[i] != i) { p ^= par[i]; i = up[i]; } return i; };
    auto tie = [&](int i, int j, int d) { int p, q; int a = find(i, p), b = find(j, q); if (a == b) return (p ^ q) == d; up[a] = b; par[a] = p ^ q ^ d; return true; };
    auto id = [&](int x, int y) { return x * n + y; };
    for (int x = 0; x < n; x++) for (u64 m = g.a[x] >> x >> 1 << x << 1; m; m &= m - 1) if (!tie(id(x, __builtin_ctzll(m)), id(__builtin_ctzll(m), x), 1)) return false;
    for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) if (y != x && !(g.a[x] >> y & 1)) for (u64 m = g.a[y] & ~g.a[x] & ~(1ull << x); m; m &= m - 1) if (int z = __builtin_ctzll(m); z > y && !tie(id(x, y), id(x, z), 0)) return false;
    vector<int> num(n * n, -1); int k = 0; vector<Row> at; vector<int> where(1024, -1);
    for (int x = 0; x < n; x++) for (u64 m = g.a[x]; m; m &= m - 1) for (u64 q = m & (m - 1); q; q &= q - 1) { int y = __builtin_ctzll(m), z = __builtin_ctzll(q); Row row; int right = 1;
        for (int v : {id(y, z), id(z, y), id(x, y), id(x, z)}) { int p; int c = find(v, p); right ^= p; if (num[c] < 0) { num[c] = k++; if (k >= RIGHT) { puts("too many unknowns"); exit(1); } } row.flip(num[c]); }
        if (right) row.flip(RIGHT);
        for (;;) { int f = (int)row._Find_first(); if (f == 1024) break; if (f == RIGHT) return false; if (where[f] < 0) { where[f] = (int)at.size(); at.push_back(row); break; } row ^= at[where[f]]; } }
    return true; }

struct Bip { int p, q; vector<u32> r; Bip swap() const { Bip s{q, p, vector<u32>(q, 0)}; for (int i = 0; i < p; i++) for (int e = 0; e < q; e++) if (r[i] >> e & 1) s.r[e] |= 1u << i; return s; }  // p rows (class X), q columns (class Y)
    Bip plus(u32 row) const { Bip s = *this; s.p++; s.r.push_back(row); return s; } Graph graph() const { return bipartite(q, r); } };
static long f_of(const Graph& g, u64 left) { if (!left) return 1; int v = 0, most = -1; for (u64 m = left; m; m &= m - 1) { int p = __builtin_ctzll(m), d = __builtin_popcountll(g.a[p] & left); if (!d) return 0;
        if (d == 1) { int u = __builtin_ctzll(g.a[p] & left); return -f_of(g, left & ~(1ull << u) & ~g.a[u]); } if (d > most) { most = d; v = p; } }
    return f_of(g, left & ~(1ull << v)) - f_of(g, left & ~(1ull << v) & ~g.a[v]); }
static bool antichain(const vector<u32>& r) { for (size_t i = 0; i < r.size(); i++) for (size_t j = 0; j < r.size(); j++) if (i != j && !(r[i] & ~r[j])) return false; return true; }
static int rank2(vector<u32> r) { int k = 0; for (int b = 31; b >= 0; b--) { size_t i = k; while (i < r.size() && !(r[i] >> b & 1)) i++; if (i == r.size()) continue; std::swap(r[i], r[k]); for (size_t j = 0; j < r.size(); j++) if ((int)j != k && r[j] >> b & 1) r[j] ^= r[k]; k++; } return k; }
// All sets A of columns such that a new row A may still give a circle graph; built up one column at a time.
static vector<u32> addable(const Bip& g, int most = 99) { vector<u32> l{0}; for (int k = 0; k < g.q; k++) { u32 low = (2u << k) - 1; vector<u32> n; Bip h{g.p, k + 1, g.r}; for (auto& x : h.r) x &= low;
        for (u32 A : l) for (u32 bit : {0u, 1u << k}) if (__builtin_popcount(A | bit) <= most && naji(h.plus(A | bit).graph())) n.push_back(A | bit); l = n; } return l; }
// Graphs with classes, up to isomorphisms that respect the pair of classes (they may be exchanged as a whole when `both`).
struct Seen { std::map<u64, vector<std::pair<Graph, vector<u64>>>> all; bool add(const Bip& b) { Graph g = b.graph(); auto c = colours(g); for (int i = 0; i < g.n; i++) c[i] = mix(c[i] + (i < b.q)); auto s = c; std::sort(s.begin(), s.end()); u64 h = b.q; for (u64 x : s) h = mix(h * 5 + x);
        auto& v = all[h]; for (auto& [k, d] : v) if (isomorphic(g, c, k, d)) return false; v.push_back({g, c}); return true; } };
int main(int c, char** v) { int R = atoi(v[1]), a = atoi(v[2]), b = atoi(v[3]); long t = atol(v[4]);
    std::map<std::pair<int, int>, long> table; auto M = [&](int x, int y) { long f = 1; for (auto& [k, g] : table) if ((k.first <= x && k.second <= y) || (k.first <= y && k.second <= x)) f = std::max(f, g); return f; };   // M(r-2; x, y)
    long F1 = 1; { std::ifstream in(v[5]); int q, x, y; long f; while (in >> q >> x >> y >> f) if (q <= R - 2 && ((x <= a - 3 && y <= b - 3) || (y <= a - 3 && x <= b - 3))) F1 = std::max(F1, f); in.clear(); in.seekg(0); while (in >> q >> x >> y >> f) if (q <= R - 2) { long& g = table[{x, y}]; g = std::max(g, f); } }
    bool from1 = getenv("Q_FROM_G1"); int top = from1 ? R - 2 : R - 1; long F2 = 1; { std::ifstream in(v[5]); int q, x, y; long f; while (in >> q >> x >> y >> f) if (q <= R - 1 && ((x <= a - 2 && y <= b - 2) || (y <= a - 2 && x <= b - 2))) F2 = std::max(F2, f); }
    long need2 = t - F1, t2 = from1 ? t - F2 : need2; if (from1 && getenv("Q_T1")) { t2 = atol(getenv("Q_T1")); fprintf(stderr, "TEST: only graphs with |f(G1)| >= %ld are found; ", t2); }   // for Q2_test_from_G1.py
    if (from1) fprintf(stderr, "from G1: bound for f2 %ld, |f(G1)| >= %ld\n", F2, t2); if (t2 < 1 || need2 < 1) { puts("t is too small: G2 could have f = 0"); return 1; } Seen first; vector<Bip> cores; int total = 0;
    auto offer = [&](const Bip& g) { if (g.p <= a - 2 && g.q <= b - 2 && first.add(g)) cores.push_back(g); };
    for (int i = 6; i < c; i++) { std::ifstream in(v[i]); std::string l; while (std::getline(in, l)) { if (!isdigit(l[0])) continue; std::istringstream s(l); int r, m, n; long f; s >> r >> m >> n >> f; if (r > top || f < t2) continue; Bip g{n, m, vector<u32>(n)}; for (auto& x : g.r) s >> x; total++;
      // A reduced graph can have separate single edges (they change f only in sign). The lists leave such graphs out, so they are made here.
      for (int k = 0; r + k <= top; k++) { if (k) { g.r.push_back(1u << g.q); g.p++; g.q++; } n = g.p; m = g.q; if (n + m > a + b - 4) break;   // only the total is tested here; offer tests the sizes for every choice of the classes (Q2_extend_before_fix.cpp tested the stored sizes and lost graphs)
        // The lists hold a graph once, without regard to the classes. For a graph that is not connected every component is turned over as well.
        Graph h = g.graph(); vector<u64> comp; u64 rest = (1ull << h.n) - 1; while (rest) { u64 k = rest & -rest; for (;;) { u64 o = k; for (u64 m2 = k; m2; m2 &= m2 - 1) o |= h.a[__builtin_ctzll(m2)]; if (o == k) break; k = o; } comp.push_back(k); rest &= ~k; }
        for (u32 flip = 0; flip < (1u << comp.size()); flip++) { vector<int> X, Y; for (int w = 0; w < h.n; w++) { int k = 0; while (!(comp[k] >> w & 1)) k++; ((w >= m) ^ (flip >> k & 1) ? X : Y).push_back(w); }
            Bip z{(int)X.size(), (int)Y.size(), vector<u32>(X.size(), 0)}; for (size_t p = 0; p < X.size(); p++) for (size_t q = 0; q < Y.size(); q++) if (h.a[X[p]] >> Y[q] & 1) z.r[p] |= 1u << q; offer(z); } } } }
    fprintf(stderr, "r=%d classes %d,%d t=%ld: bound for f1 %ld, so |f(G2)| >= %ld; %d graphs in the lists, %zu cores with classes\n", R, a, b, t, F1, need2, total, cores.size());
    // Put back dominated vertices until the classes have a-2 and b-2 vertices. The larger neighbourhood is always the deleted one.
    // rows: the sets of columns that a new row may have; cols: the sets of rows that a new column may have. After a vertex has been added,
    // the sets for the larger graph are found among the old ones (with and without the new vertex), because circle graphs stay circle graphs under deletion.
    struct Item { Bip g; vector<u32> rows, cols; };
    auto turn = [](const Item& i) { return Item{i.g.swap(), i.cols, i.rows}; };
    auto with_row = [&](const Item& i, u32 A) { Item n{i.g.plus(A), {}, {}}; for (u32 X : i.rows) if (naji(n.g.plus(X).graph())) n.rows.push_back(X);
        Bip h = n.g.swap(); for (u32 Y : i.cols) for (u32 bit : {0u, 1u << i.g.p}) if (naji(h.plus(Y | bit).graph())) n.cols.push_back(Y | bit); return n; };
    int part = getenv("Q_PART") ? atoi(getenv("Q_PART")) : 0, parts = getenv("Q_PARTS") ? atoi(getenv("Q_PARTS")) : 1, number = 0;   // cores are shared out
    vector<Item> level, full; Seen seen; size_t stage = 0; auto value = [](const Bip& g) { Graph G = g.graph(); return labs(f_of(G, (1ull << G.n) - 1)); };
    for (auto& g : cores) if (number++ % parts == part) { Item i{g, addable(g), addable(g.swap())}; if (g.p == a - 2 && g.q == b - 2) { if (value(g) >= need2) full.push_back(i); } else level.push_back(i); }
    while (!level.empty()) { vector<Item> next; for (auto& it : level) for (int side = 0; side < 2; side++) { if (side == 0 ? it.g.p == a - 2 : it.g.q == b - 2) continue; Item h = side ? turn(it) : it;
            for (u32 A : h.rows) { if (!A && !from1) continue; bool dom = from1; for (u32 w : h.g.r) dom |= !(w & ~A); if (!dom) continue; Bip n = h.g.plus(A); if (side) n = n.swap();
                bool last = n.p == a - 2 && n.q == b - 2; if (last && value(n) < need2) continue; if (!seen.add(n)) continue; Item m = with_row(h, A); if (side) m = turn(m); (last ? full : next).push_back(m); } }
        fprintf(stderr, "  after putting back %zu vertices: %zu graphs, %zu graphs G2 so far\n", stage++, level.size(), full.size()); level = next; }
    Classes out; std::map<long, int> h; u64 pairs = 0, used = 0;
    for (auto& item : full) { const Bip& g = item.g; Graph G = g.graph(); u64 all = (1ull << G.n) - 1; long f2 = f_of(G, all); if (labs(f2) < need2) continue;
        // G1 has g.p - |B| and g.q - |A| vertices, |A|, |B| >= 1, and |f(G1)| >= t - |f2|. This bounds |A| and |B|.
        long t1 = t - labs(f2); int capA = 0, capB = 0; for (int i = 1; i <= g.q; i++) if (M(g.p - 1, g.q - i) >= t1) capA = i; for (int i = 1; i <= g.p; i++) if (M(g.p - i, g.q - 1) >= t1) capB = i;   // i = g.q: no old column is left, f(G1) is 0, 1 or -1, and M is at least 1
        if (!capA || !capB) continue;
        // If N(w) lies in N(v) for two old rows, only e' can separate them: w must be next to e' and v must not. The same for columns and u.
        auto forced = [](const vector<u32>& r, u32& yes, u32& no) { yes = no = 0; for (size_t i = 0; i < r.size(); i++) for (size_t j = 0; j < r.size(); j++) if (i != j && !(r[i] & ~r[j])) { yes |= 1u << i; no |= 1u << j; } };
        u32 yB, nB, yA, nA; forced(g.r, yB, nB); forced(g.swap().r, yA, nA); if ((yA & nA) || (yB & nB) || __builtin_popcount(yA) > capA || __builtin_popcount(yB) > capB) continue; used++;
        auto As = item.rows, Bs = item.cols;   // A: columns next to u; B: rows next to e'
        std::erase_if(As, [&](u32 A) { return !A || __builtin_popcount(A) > capA || (yA & ~A) || (nA & A); }); std::erase_if(Bs, [&](u32 B) { return !B || __builtin_popcount(B) > capB || (yB & ~B) || (nB & B); });
        for (u32 A : As) if (A) for (u32 B : Bs) if (B) { if (M(g.p - __builtin_popcount(B), g.q - __builtin_popcount(A)) < t1) continue; pairs++; u64 gone = A | (u64)B << g.q; long f1 = f_of(G, all & ~gone); if (labs(f1 - f2) < t) continue;
            Bip z{g.p + 2, g.q + 2, g.r}; u32 e = 1u << g.q, e1 = 2u << g.q; for (int i = 0; i < g.p; i++) if (B >> i & 1) z.r[i] |= e1; z.r.push_back(A | e); z.r.push_back(e | e1);   // rows: old, u, x
            bool single = false; for (u32 w : z.r) single |= !(w & (w - 1)); if (single || !antichain(z.r) || !antichain(z.swap().r) || rank2(z.r) != R) continue; Graph Z = z.graph(); if (labs(f_of(Z, (1ull << Z.n) - 1)) != labs(f1 - f2)) { puts("Step I fails"); exit(1); }
            if (!naji(Z)) continue; if (out.add(Z, "")) { h[labs(f1 - f2)]++; printf("%d %d %d %ld", R, z.q, z.p, labs(f1 - f2)); for (u32 r : z.r) printf(" %u", r); puts(""); } } }
    fprintf(stderr, "  %zu graphs G2 (%llu used), %llu pairs, %llu tests; found %zu graphs:", full.size(), (unsigned long long)used, (unsigned long long)pairs, (unsigned long long)tests, out.size); for (auto [f, n] : h) fprintf(stderr, " %ld:%d", f, n); fprintf(stderr, "\n"); printf("end %d %d %d %ld part %d of %d\n", R, a, b, t, part, parts); }
