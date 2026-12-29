// Used for: programs F and G: Theorem thm:twelve and Remark rem:thirteen.
// Build and run: see README.md of the folder code.
// Referee W: the graphs with two adjacent vertices of degree 2, rebuilt from smaller graphs, in the chord model.
// No code is taken from Q2_extend.cpp. A graph is handled together with ALL its chord diagrams, and a vertex is put back by drawing a chord in
// every possible position. So every graph on the way is a circle graph by construction, and Naji's equations are not used.
// Reason for completeness: a chord diagram of Gamma restricts to one of G2, of G1 and of the core, and all diagrams of the core are generated.
// usage: W_extend g2|g1 R a b t F1 F2 LIST...
//   Gamma has rank R, classes of a and b vertices, |f| >= t. F1 is a proved bound for |f(G1)|, F2 one for |f(G2)|.
//   g2: start from cores of G2 (rank <= R-1, |f| >= t-F1), put back dominated vertices.  g1: start from cores of G1 (rank <= R-2, |f| >= t-F2),
//   add chords with any neighbours; only graphs G2 with |f(G2)| >= t-F1 are kept.   LIST: lines "rank m n f rows..."
// W_extend cmp a b t FOUND LIST...  compares FOUND with the graphs of the lists that can have classes a, b, |f| >= t and two adjacent vertices of degree 2.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
typedef uint64_t U;
struct Gr { int n = 0; vector<U> a; };
static U bit(int i) { return U(1) << i; }
static int pop(U x) { return __builtin_popcountll(x); }
static int low(U x) { return __builtin_ctzll(x); }

// f by a vertex v of smallest degree and a neighbour u of v: f(G) = f(G-u) - f(G-N[u]); f = 0 if v is isolated.
static long f_of(const U* a, U s) {
    if (!s) return 1;
    int v = -1, d = 99;
    for (U m = s; m; m &= m - 1) { int x = low(m), k = pop(a[x] & s); if (k < d) { d = k; v = x; if (k <= 1) break; } }
    if (!d) return 0;
    int u = low(a[v] & s);
    U without = s & ~bit(u);
    long second = f_of(a, without & ~a[u]);
    return d == 1 ? -second : f_of(a, without) - second;
}

// A chord diagram: w[p] is the name of the chord that ends at place p; cls says which chords belong to Y (the others belong to X).
struct Dia { int n = 0; vector<uint8_t> w; U cls = 0; };
static vector<U> adjacency(const Dia& d) {
    vector<U> a(d.n, 0); vector<U> open(d.n, 0); vector<char> seen(d.n, 0); U run = 0;
    for (uint8_t c : d.w) { if (!seen[c]) { seen[c] = 1; open[c] = run; run ^= bit(c); } else { run ^= bit(c); a[c] = open[c] ^ run; } }
    // The chords with exactly one end between the two ends of c are those whose state changed in between.
    return a;
}
static Dia insert(const Dia& d, int i, int j, bool y) {   // new chord with ends before place i and before place j, i <= j
    Dia e; e.n = d.n + 1; e.cls = d.cls | (y ? bit(d.n) : 0); e.w.reserve(d.w.size() + 2);
    e.w.insert(e.w.end(), d.w.begin(), d.w.begin() + i); e.w.push_back(d.n);
    e.w.insert(e.w.end(), d.w.begin() + i, d.w.begin() + j); e.w.push_back(d.n);
    e.w.insert(e.w.end(), d.w.begin() + j, d.w.end()); return e;
}
static vector<U> prefix(const Dia& d) { vector<U> p(d.w.size() + 1, 0); for (size_t i = 0; i < d.w.size(); i++) p[i + 1] = p[i] ^ bit(d.w[i]); return p; }
// Normal form under rotations and reflections; the classes are kept.
static string normal(const Dia& d) {
    int L = d.w.size(); if (!L) return "";
    vector<int> first(d.n, -1); vector<uint8_t> x(2 * L), y(2 * L);
    vector<int> mate(L); for (int p = 0; p < L; p++) { int c = d.w[p]; if (first[c] < 0) first[c] = p; else { mate[p] = first[c]; mate[first[c]] = p; } }
    for (int p = 0; p < L; p++) { int o = (mate[p] - p + L) % L, c = d.cls >> d.w[p] & 1; x[p] = x[p + L] = o * 2 + c; int q = L - 1 - p; y[q] = y[q + L] = (L - o) * 2 + c; }
    const uint8_t* best = x.data();
    for (const uint8_t* s : {x.data(), y.data()}) for (int r = 0; r < L; r++) if (memcmp(s + r, best, L) < 0) best = s + r;
    return string((const char*)best, L);
}
static Dia read(const string& s) { Dia d; int L = s.size(); d.w.assign(L, 255); for (int p = 0; p < L; p++) if (d.w[p] == 255) { int v = (uint8_t)s[p]; d.w[p] = d.w[(p + v / 2) % L] = d.n; if (v & 1) d.cls |= bit(d.n); d.n++; } return d; }

// All chord diagrams of a graph with given classes.
static void diagrams(const vector<U>& a, U cls, set<string>& out) {
    int n = a.size(); vector<int> order; U in = 0;
    for (int k = 0; k < n; k++) { int b = -1, q = -1; for (int v = 0; v < n; v++) if (!(in >> v & 1) && pop(a[v] & in) > q) { q = pop(a[v] & in); b = v; } order.push_back(b); in |= bit(b); }
    vector<U> want(n, 0); for (int k = 0; k < n; k++) for (int i = 0; i < k; i++) if (a[order[k]] >> order[i] & 1) want[k] |= bit(i);
    // Level by level; diagrams that differ only by a rotation or reflection are kept once (the names of the chords are part of the comparison).
    set<vector<uint8_t>> level{{}};
    for (int k = 0; k < n; k++) { set<vector<uint8_t>> next;
        for (auto& w : level) { Dia d; d.n = k; d.w = w; auto p = prefix(d); int L = w.size();
            for (int i = 0; i < max(L, 1); i++) for (int j = i; j < max(L, 1); j++) if ((p[i] ^ p[j]) == want[k]) { auto z = insert(d, i, j, false).w; int M = z.size();
                vector<uint8_t> best; for (int s = 0; s < M; s++) if (z[s] == 0) for (int g : {1, M - 1}) { vector<uint8_t> t(M); for (int q = 0; q < M; q++) t[q] = z[(s + (long)g * q) % M]; if (best.empty() || t < best) best = t; }
                next.insert(best); } }
        level.swap(next); }
    for (auto& w : level) { Dia d; d.n = n; d.w = w; for (int k = 0; k < n; k++) if (cls >> order[k] & 1) d.cls |= bit(k); if (n) { auto b = adjacency(d); for (int k = 0; k < n; k++) for (int i = 0; i < n; i++) if ((b[k] >> i & 1) != (a[order[k]] >> order[i] & 1)) { puts("wrong diagram"); exit(1); } } out.insert(normal(d)); }
}

// Exact test for isomorphism of graphs (classes are ignored).
static U mixer(U x) { x ^= x >> 31; x *= 0x7fb5d329728ea185ull; x ^= x >> 27; x *= 0x81dadef4bc2dd44dull; return x ^ x >> 33; }
struct Iso { Gr g; vector<U> c; };
static Iso prepare(const Gr& g) { Iso o{g, vector<U>(g.n, 5)}; for (int k = 0; k < 8; k++) { vector<U> d(g.n); for (int v = 0; v < g.n; v++) { U s = 0; for (U m = g.a[v]; m; m &= m - 1) s += mixer(o.c[low(m)] + 11); d[v] = mixer(s * 3 + o.c[v]); } o.c = d; } return o; }
static bool same(const Iso& p, const Iso& q) { if (p.g.n != q.g.n) return false; int n = p.g.n; vector<int> to(n, -1);
    function<bool(U, U)> go = [&](U done, U used) -> bool { if (pop(done) == n) return true; int b = -1, k = -1; for (int v = 0; v < n; v++) if (!(done >> v & 1) && pop(p.g.a[v] & done) > k) { k = pop(p.g.a[v] & done); b = v; }
        U img = 0; for (U m = p.g.a[b] & done; m; m &= m - 1) img |= bit(to[low(m)]);
        for (int w = 0; w < n; w++) if (!(used >> w & 1) && q.c[w] == p.c[b] && (q.g.a[w] & used) == img) { to[b] = w; if (go(done | bit(b), used | bit(w))) return true; } return false; };
    return go(0, 0); }
struct Bag { map<U, vector<Iso>> all; int size = 0; static U key(const Iso& i) { U h = i.g.n; for (U c : i.c) h += mixer(c); return h; }
    bool has(const Gr& g) { Iso i = prepare(g); for (auto& x : all[key(i)]) if (same(i, x)) return true; return false; }
    bool add(const Gr& g) { Iso i = prepare(g); auto& b = all[key(i)]; for (auto& x : b) if (same(i, x)) return false; b.push_back(i); size++; return true; } };

struct Line { int r, m, n; long f; Gr g; };
static vector<Line> load(const vector<string>& names) { vector<Line> l; for (auto& name : names) { ifstream in(name); if (!in) { printf("cannot read %s\n", name.c_str()); exit(1); } string s; while (getline(in, s)) { if (s.empty() || !isdigit(s[0])) continue; istringstream i(s); Line x; i >> x.r >> x.m >> x.n >> x.f; x.g.n = x.m + x.n; x.g.a.assign(x.g.n, 0);
            for (int k = 0; k < x.n; k++) { U w; if (!(i >> w)) { printf("line cut off in %s\n", name.c_str()); exit(1); } for (int e = 0; e < x.m; e++) if (w >> e & 1) x.g.a[x.m + k] |= bit(e), x.g.a[e] |= bit(x.m + k); }
            if (labs(f_of(x.g.a.data(), bit(x.g.n) - 1)) != x.f) { printf("wrong f in %s\n", name.c_str()); exit(1); } l.push_back(x); } } return l; }
// All choices of the classes: every component may be turned over. Calls use(Y).
static void choices(const Gr& g, const function<void(U)>& use) { vector<pair<U, U>> comp; U rest = bit(g.n) - 1; while (rest) { U side[2] = {rest & -rest, 0}; for (;;) { U s0 = side[0], s1 = side[1]; for (U m = s0; m; m &= m - 1) s1 |= g.a[low(m)]; for (U m = s1; m; m &= m - 1) s0 |= g.a[low(m)]; if (s0 == side[0] && s1 == side[1]) break; side[0] = s0; side[1] = s1; } if (side[0] & side[1]) { puts("not bipartite"); exit(1); } comp.push_back({side[0], side[1]}); rest &= ~(side[0] | side[1]); }
    for (U s = 0; s < bit(comp.size()); s++) { U y = 0; for (size_t k = 0; k < comp.size(); k++) y |= s >> k & 1 ? comp[k].first : comp[k].second; use(y); } }
static int rank2(vector<U> v) { int k = 0; for (size_t i = 0; i < v.size(); i++) if (v[i]) { k++; for (size_t j = i + 1; j < v.size(); j++) if (v[j] & (v[i] & -v[i])) v[j] ^= v[i]; } return k; }

int main(int c, char** v) {
    string mode = v[1];
    if (mode == "cmp") { int a = atoi(v[2]), b = atoi(v[3]); long t = atol(v[4]); Bag want, got; int bad = 0; auto l = load(vector<string>(v + 6, v + c)); auto e = load({v[5]});
        { ifstream in(v[5]); string s, z; while (getline(in, s)) z = s; if (z.substr(0, 3) != "end") { puts("FOUND has no end line"); return 1; } }
        for (auto& x : l) if (x.f >= t) { bool fits = false, pair = false; choices(x.g, [&](U y) { int q = pop(y), p = x.g.n - q; fits |= (p == a && q == b) || (p == b && q == a); });
            for (int i = 0; i < x.g.n; i++) if (pop(x.g.a[i]) == 2) for (U m = x.g.a[i]; m; m &= m - 1) pair |= pop(x.g.a[low(m)]) == 2; if (fits && pair && x.r == (e.empty() ? x.r : e[0].r)) want.add(x.g); }
        for (auto& x : e) got.add(x.g); int missing = 0; for (auto& [k, w] : want.all) for (auto& i : w) missing += !got.has(i.g); for (auto& [k, w] : got.all) for (auto& i : w) bad += !want.has(i.g);
        printf("classes %d,%d |f|>=%ld: list %d, found %d, missing %d, not in the list %d\n", a, b, t, want.size, got.size, missing, bad); return missing || bad; }
    int R = atoi(v[2]), a = atoi(v[3]), b = atoi(v[4]); long t = atol(v[5]), F1 = atol(v[6]), F2 = atol(v[7]); bool from1 = mode == "g1"; int top = from1 ? R - 2 : R - 1, P = a - 2, Q = b - 2; long need2 = t - F1, need = from1 ? t - F2 : need2;
    if (need < 1 || need2 < 1) { puts("t too small"); return 1; }
    // Cores: listed graphs together with separate single edges, all choices of classes, all diagrams.
    set<string> start; int used = 0; for (auto& x : load(vector<string>(v + 8, v + c))) if (x.f >= need && x.r <= top) { Gr g = x.g; for (int k = 0; x.r + k <= top && g.n <= P + Q; k++) { if (k) { g.a.push_back(bit(g.n + 1)); g.a.push_back(bit(g.n)); g.n += 2; }
            bool any = false; choices(g, [&](U y) { if (g.n - pop(y) <= P && pop(y) <= Q) { any = true; diagrams(g.a, y, start); } }); used += any; } }
    if (need <= 1) { string empty; start.insert(empty); Gr g; for (int k = 1; k <= top && k <= P && k <= Q; k++) { g.a.push_back(bit(g.n + 1)); g.a.push_back(bit(g.n)); g.n += 2; U y = 0; for (int i = 0; i < k; i++) y |= bit(2 * i); diagrams(g.a, y, start); } }
    fprintf(stderr, "%s R=%d classes %d,%d t=%ld: cores with |f| >= %ld: %d graphs, %zu diagrams; |f(G2)| >= %ld\n", v[1], R, a, b, t, need, used, start.size(), need2);
    typedef unordered_set<string> Set; Set full; map<pair<int, int>, Set> todo; for (auto& s : start) { Dia d = read(s); int q = pop(d.cls); todo[{d.n - q, q}].insert(s); }
    // Put back chords. Sizes (p,q) are treated in the order of p+q, so every set is complete before it is used.
    for (int n = 0; n <= P + Q; n++) for (int p = 0; p <= min(n, P); p++) { int q = n - p; if (q > Q || !todo.count({p, q})) continue; Set now; now.swap(todo[{p, q}]); vector<string> l(now.begin(), now.end()); now.clear();
        if (p == P && q == Q) { for (auto& s : l) { Dia d = read(s); auto A = adjacency(d); if (labs(f_of(A.data(), bit(d.n) - 1)) >= need2) full.insert(s); } continue; }
        for (int side = 0; side < 2; side++) { // side 0: new vertex of X. Second way: first all vertices of X, then those of Y (any order gives every G2).
            if (side ? q == Q : p == P) continue; if (from1 && side && p < P) continue; bool last = p + q + 1 == P + Q; Set merged;
            #pragma omp parallel
            { Set mine;
              #pragma omp for schedule(dynamic, 8)
              for (size_t k = 0; k < l.size(); k++) { Dia d = read(l[k]); auto A = adjacency(d); auto pm = prefix(d); U all = bit(d.n) - 1, own = side ? d.cls : all & ~d.cls; long f0 = last ? f_of(A.data(), all) : 0; int L = max<int>(d.w.size(), 1); map<U, bool> ok;
                for (int i = 0; i < L; i++) for (int j = i; j < L; j++) { U m = pm[i] ^ pm[j]; if (m & own) continue; auto it = ok.find(m); if (it == ok.end()) { bool g = true; if (!from1) { g = false; if (m) for (U w = own; w; w &= w - 1) g |= !(A[low(w)] & ~m); } if (g && last) g = labs(f0 - f_of(A.data(), all & ~m)) >= need2; it = ok.emplace(m, g).first; }
                    if (it->second) mine.insert(normal(insert(d, i, j, side))); } }
              #pragma omp critical
              merged.insert(mine.begin(), mine.end()); }
            auto& to = todo[{p + !side, q + side}]; to.insert(merged.begin(), merged.end()); }
        fprintf(stderr, "  sizes %d,%d: %zu diagrams\n", p, q, l.size()); }
    vector<string> l(full.begin(), full.end()); Bag found; U pairs = 0, tried = 0; map<long, int> values; int not_circle = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+ : pairs, tried, not_circle)
    for (size_t k = 0; k < l.size(); k++) { Dia d = read(l[k]); auto A = adjacency(d); auto pm = prefix(d); U all = bit(d.n) - 1, Y = d.cls, X = all & ~Y; long f2 = f_of(A.data(), all); int L = d.w.size();
        // Neighbours of u (a set of Y) and of e' (a set of X). Conditions for a reduced graph with at least two neighbours everywhere:
        auto side = [&](U own, U other) { U yes = 0, no = 0; for (U m = own; m; m &= m - 1) { int i = low(m); if (pop(A[i]) < 2) yes |= bit(i); for (U q = own; q; q &= q - 1) if (int j = low(q); j != i && !(A[i] & ~A[j])) yes |= bit(i), no |= bit(j); } set<U> s; if (!(yes & no)) for (int i = 0; i < L; i++) for (int j = i + 1; j < L; j++) { U m = pm[i] ^ pm[j]; if (m && !(m & other) && !(yes & ~m) && !(no & m)) s.insert(m); }
            vector<pair<U, U>> r; for (U m : s) { U must = 0; for (U q = other; q; q &= q - 1) if (!(A[low(q)] & ~m)) must |= bit(low(q)); r.push_back({m, must}); } return r; };   // must: vertices inside m need the other new neighbour
        auto As = side(Y, X), Bs = side(X, Y);
        for (auto& [m, needB] : As) for (auto& [w, needA] : Bs) { if ((needB & ~w) || (needA & ~m)) continue; pairs++; long f1 = f_of(A.data(), all & ~m & ~w); if (labs(f1 - f2) < t) continue; tried++;
            Gr g; g.n = d.n + 4; g.a = A; g.a.resize(g.n, 0); int u = d.n, e1 = u + 1, x = u + 2, e = u + 3; auto tie = [&](int i, int j) { g.a[i] |= bit(j); g.a[j] |= bit(i); }; for (U q = m; q; q &= q - 1) tie(u, low(q)); for (U q = w; q; q &= q - 1) tie(e1, low(q)); tie(x, e); tie(x, e1); tie(e, u);
            for (int i = 0; i < g.n; i++) for (int j = 0; j < g.n; j++) if (i != j && !(g.a[i] & ~g.a[j])) { puts("not reduced"); exit(1); }
            if (labs(f_of(g.a.data(), bit(g.n) - 1)) != labs(f1 - f2)) { puts("Step I fails"); exit(1); }
            vector<U> rows; for (int i = 0; i < g.n; i++) if ((X >> i & 1) || i == u || i == x) rows.push_back(g.a[i]); if (rank2(rows) != R) continue;
            U want[4] = {m, w, bit(e1), bit(u) | bit(x)}; bool ysign[4] = {0, 1, 0, 1};   // draw u, e', x, e one after the other
            function<bool(const Dia&, int)> draw = [&](const Dia& z, int s) -> bool { if (s == 4) return true; auto q = prefix(z); int M = z.w.size(); for (int i = 0; i < M; i++) for (int j = i; j < M; j++) if ((q[i] ^ q[j]) == want[s] && draw(insert(z, i, j, ysign[s]), s + 1)) return true; return false; };
            if (!draw(d, 0)) { not_circle++; continue; }
            #pragma omp critical
            if (found.add(g)) { values[labs(f1 - f2)]++; U yy = Y | bit(e1) | bit(e); vector<int> ys; for (int i = 0; i < g.n; i++) if (yy >> i & 1) ys.push_back(i); printf("%d %zu %zu %ld", R, ys.size(), g.n - ys.size(), labs(f1 - f2)); for (int i = 0; i < g.n; i++) if (!(yy >> i & 1)) { U r = 0; for (size_t j = 0; j < ys.size(); j++) if (g.a[i] >> ys[j] & 1) r |= bit(j); printf(" %llu", (unsigned long long)r); } puts(""); } } }
    fprintf(stderr, "  %zu diagrams of graphs G2, %llu pairs, %llu with |f| >= t (%d not circle graphs in this diagram); found %d graphs:", l.size(), (unsigned long long)pairs, (unsigned long long)tried, not_circle, found.size); for (auto [f, n] : values) fprintf(stderr, " %ld:%d", f, n); fprintf(stderr, "\n");
    printf("end %s %d %d %d %ld %ld %ld\n", v[1], R, a, b, t, F1, F2); }
