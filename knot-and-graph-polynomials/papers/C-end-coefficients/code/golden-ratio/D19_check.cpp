// Used for: Remark rem:golden.
// Build and run: see README.md of the folder code.
// D19: independent referee program for D16 (Conjecture F) and C5. No code of D16_mc.cpp, D13_cases.cpp or D14_cases.cpp is used.
//   D19_check exh N FIRST STEP      all planar pictures on the trees FIRST, FIRST+STEP, ... with N points (labelled sets of chords)
//   D19_check formulas N FIRST STEP the rank formulas of C5 section 1, the reduction order, Lemmas 1-3, S, S2 and Proposition 7
//   D19_check random SEED SECONDS NMIN NMAX       random planar pictures, reduced and split into components
//   D19_check walk SEED SECONDS NMAX              search for a picture with few good steps
//   D19_check file PATH                           pictures in the form "T: 0-1 ... ; H: 1-2 ..."
//   D19_check graphs PATH           lines "rank |Y| |X| f rows...": recompute f and the rank, compare with phi^rank, look for a step
// Compile: g++ -O2 -std=c++17 -o D19_check D19_check.cpp    (Boost headers, used for the planarity test only)
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <map>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
using namespace std;
typedef unsigned long long u64;
typedef long long ll;
#define ONE(i) (1ULL << (i))
#define FOR(i, M) for (u64 m_##i = (M); m_##i && ((i = __builtin_ctzll(m_##i)), true); m_##i &= m_##i - 1)
static int cnt(u64 a) { return __builtin_popcountll(a); }
static int low(u64 a) { return __builtin_ctzll(a); }
static const double PHI = (1 + sqrt(5.0)) / 2;

// ---- the bipartite graph: side 0 is X (chords), side 1 is Y (tree edges); nb[s][i] is a set on the other side
struct G { int n[2]; u64 nb[2][64]; };
struct S { u64 m[2]; };
static u64 full(int n) { return n >= 64 ? ~0ULL : ONE(n) - 1; }
static S all(const G &g) { return {{full(g.n[0]), full(g.n[1])}}; }
static S cut(S s, int side, int v) { s.m[side] &= ~ONE(v); return s; }
static S cutN(const G &g, S s, int side, int v) { s.m[side] &= ~ONE(v); s.m[!side] &= ~g.nb[side][v]; return s; }
static int rnk(const G &g, S s) {
    u64 piv[64] = {0}; int r = 0, i;
    FOR(i, s.m[0]) { u64 w = g.nb[0][i] & s.m[1]; while (w) { int b = low(w); if (!piv[b]) { piv[b] = w; r++; break; } w ^= piv[b]; } }
    return r;
}
struct Red { bool zero; S s; };
// Full reduction. rng != null: a random order of the deletions, to test that the result does not depend on the order.
static Red reduce(const G &g, S s, mt19937_64 *rng = nullptr, vector<string> *trace = nullptr, function<string(int, int)> name = nullptr) {
    while (true) {
        vector<array<int, 3>> moves; int i, j;
        for (int a = 0; a < 2; a++) FOR(i, s.m[a]) if (!(g.nb[a][i] & s.m[!a])) return {true, s};
        for (int a = 0; a < 2 && (moves.empty() || rng); a++) FOR(i, s.m[a]) {
            u64 Ni = g.nb[a][i] & s.m[!a];
            FOR(j, s.m[a]) if (i != j && !(Ni & ~g.nb[a][j])) { moves.push_back({a, j, i}); if (!rng) break; }
            if (moves.size() && !rng) break;
        }
        if (moves.empty() || (rng && (*rng)() % 4 == 0)) {
            bool did = false;
            FOR(i, s.m[0]) { u64 N = g.nb[0][i] & s.m[1]; if (cnt(N) == 1 && (g.nb[1][low(N)] & s.m[0]) == ONE(i)) {
                if (trace) trace->push_back("drop the single edge " + name(0, i) + " / " + name(1, low(N)));
                s = cutN(g, s, 0, i); did = true; break; } }
            if (did) continue;
            if (moves.empty()) return {false, s};
        }
        auto mv = moves[rng ? (*rng)() % moves.size() : 0];
        if (trace) trace->push_back("delete " + name(mv[0], mv[1]) + " (contains the neighbours of " + name(mv[0], mv[2]) + ")");
        s = cut(s, mv[0], mv[1]);
    }
}
static S component(const G &g, S s) {
    S c{{0, 0}}, f{{0, 0}}; int i;
    if (s.m[0]) f.m[0] = s.m[0] & -s.m[0]; else f.m[1] = s.m[1] & -s.m[1];
    while (f.m[0] | f.m[1]) { c.m[0] |= f.m[0]; c.m[1] |= f.m[1]; S h{{0, 0}};
        FOR(i, f.m[0]) h.m[1] |= g.nb[0][i]; FOR(i, f.m[1]) h.m[0] |= g.nb[1][i];
        f.m[0] = h.m[0] & s.m[0] & ~c.m[0]; f.m[1] = h.m[1] & s.m[1] & ~c.m[1]; }
    return c;
}
// f by reduction, components and (T1) at a vertex with the most neighbours; the sign comes from the single edges that are dropped.
static ll fval(const G &g, S s) {
    ll sign = 1; int i, j;
    bool again = true;
    while (again) { again = false;
        for (int a = 0; a < 2; a++) FOR(i, s.m[a]) if (!(g.nb[a][i] & s.m[!a])) return 0;
        for (int a = 0; a < 2 && !again; a++) FOR(i, s.m[a]) { u64 N = g.nb[a][i] & s.m[!a];
            if (cnt(N) == 1) { s = cutN(g, s, !a, low(N)); sign = -sign; again = true; break; } }
    }
    if (!(s.m[0] | s.m[1])) return sign;
    S c = component(g, s);
    if (c.m[0] != s.m[0] || c.m[1] != s.m[1]) return sign * fval(g, c) * fval(g, S{{s.m[0] & ~c.m[0], s.m[1] & ~c.m[1]}});
    int ba = 0, bv = -1, bd = -1;
    for (int a = 0; a < 2; a++) FOR(j, s.m[a]) { int d = cnt(g.nb[a][j] & s.m[!a]); if (d > bd) bd = d, ba = a, bv = j; }
    return sign * (fval(g, cut(s, ba, bv)) - fval(g, cutN(g, s, ba, bv)));
}
// f from the definition, by the sets of X: sum over A of (-1)^|A| times [no vertex of Y is free]
static ll fdef(const G &g) {
    ll t = 0;
    for (u64 A = 0; A < ONE(g.n[0]); A++) { u64 N = 0; int i; FOR(i, A) N |= g.nb[0][i]; if (N == full(g.n[1])) t += cnt(A) & 1 ? -1 : 1; }
    return t;
}
static bool isReduced(const G &g) {
    for (int a = 0; a < 2; a++) for (int i = 0; i < g.n[a]; i++) { if (!g.nb[a][i]) return false;
        for (int j = 0; j < g.n[a]; j++) if (i != j && !(g.nb[a][i] & ~g.nb[a][j])) return false; }
    return !(g.n[0] == 1 && g.n[1] == 1);
}
static bool isConnected(const G &g) { S c = component(g, all(g)); return c.m[0] == full(g.n[0]) && c.m[1] == full(g.n[1]); }
static G induced(const G &g, S s) {
    G h; vector<int> id[2]; int i;
    for (int a = 0; a < 2; a++) { FOR(i, s.m[a]) id[a].push_back(i); h.n[a] = id[a].size(); }
    for (int a = 0; a < 2; a++) for (int p = 0; p < h.n[a]; p++) { u64 N = 0; for (int q = 0; q < h.n[!a]; q++) if (g.nb[a][id[a][p]] >> id[!a][q] & 1) N |= ONE(q); h.nb[a][p] = N; }
    return h;
}

// ---- pictures
struct Pic { int n; vector<pair<int, int>> T, H; };
static string show(const Pic &p) {
    string s = "T:"; for (auto [a, b] : p.T) s += " " + to_string(a) + "-" + to_string(b);
    s += " ; H:"; for (auto [a, b] : p.H) s += " " + to_string(a) + "-" + to_string(b); return s;
}
static string showParents(const Pic &p) {   // point 0 is the root
    vector<vector<int>> a(p.n); for (auto [u, v] : p.T) a[u].push_back(v), a[v].push_back(u);
    vector<int> par(p.n, -1); function<void(int, int)> go = [&](int v, int q) { par[v] = q; for (int w : a[v]) if (w != q) go(w, v); }; go(0, -1);
    string s = "parents of 1.." + to_string(p.n - 1) + ": ["; for (int i = 1; i < p.n; i++) s += (i > 1 ? "," : "") + to_string(par[i]);
    s += "]  chords:"; for (auto [u, v] : p.H) s += " (" + to_string(u) + "," + to_string(v) + ")"; return s;
}
static vector<vector<u64>> paths(const Pic &p) {
    vector<vector<u64>> d(p.n, vector<u64>(p.n, 0)); vector<vector<pair<int, int>>> a(p.n);
    for (int i = 0; i < (int)p.T.size(); i++) a[p.T[i].first].push_back({p.T[i].second, i}), a[p.T[i].second].push_back({p.T[i].first, i});
    for (int r = 0; r < p.n; r++) { function<void(int, int, u64)> go = [&](int v, int q, u64 m) { d[r][v] = m; for (auto [w, e] : a[v]) if (w != q) go(w, v, m | ONE(e)); }; go(r, -1, 0); }
    return d;
}
static G graphOf(const Pic &p, const vector<vector<u64>> &d) {
    G g; g.n[0] = p.H.size(); g.n[1] = p.T.size(); for (int j = 0; j < g.n[1]; j++) g.nb[1][j] = 0;
    for (int i = 0; i < g.n[0]; i++) { u64 N = g.nb[0][i] = d[p.H[i].first][p.H[i].second]; int j; FOR(j, N) g.nb[1][j] |= ONE(i); }
    return g;
}
typedef boost::adjacency_list<boost::vecS, boost::vecS, boost::undirectedS> BG;
static bool planar(const Pic &p) {
    if ((int)(p.T.size() + p.H.size()) > 3 * p.n - 6 && p.n >= 3) { set<pair<int, int>> e; for (auto [a, b] : p.T) e.insert({min(a, b), max(a, b)}); for (auto [a, b] : p.H) if (a != b) e.insert({min(a, b), max(a, b)}); if ((int)e.size() > 3 * p.n - 6) return false; }
    BG b(p.n); for (auto [u, v] : p.T) add_edge(u, v, b); for (auto [u, v] : p.H) add_edge(u, v, b);
    return boost::boyer_myrvold_planarity_test(b);
}
static string code(int v, int q, const vector<vector<int>> &a) { vector<string> c; for (int w : a[v]) if (w != q) c.push_back(code(w, v, a)); sort(c.begin(), c.end()); string s = "("; for (auto &x : c) s += x; return s + ")"; }
static vector<vector<pair<int, int>>> trees(int n) {   // all trees with n points up to isomorphism, by adding leaves
    vector<vector<pair<int, int>>> L{{}};
    for (int k = 2; k <= n; k++) { map<string, vector<pair<int, int>>> M;
        for (auto &t : L) for (int v = 0; v < k - 1; v++) { auto u = t; u.push_back({v, k - 1}); vector<vector<int>> a(k); for (auto [x, y] : u) a[x].push_back(y), a[y].push_back(x);
            string b; for (int r = 0; r < k; r++) { string c = code(r, -1, a); if (b.empty() || c < b) b = c; } M.emplace(b, u); }
        L.clear(); for (auto &kv : M) L.push_back(kv.second); }
    return L;
}
static int comps(int n, const vector<pair<int, int>> &E, vector<int> *lab = nullptr) {
    vector<int> r(n); for (int i = 0; i < n; i++) r[i] = i; function<int(int)> F = [&](int x) { return r[x] == x ? x : r[x] = F(r[x]); };
    int c = n; for (auto [a, b] : E) { a = F(a); b = F(b); if (a != b) r[a] = b, c--; }
    if (lab) { lab->resize(n); for (int i = 0; i < n; i++) (*lab)[i] = F(i); } return c;
}
static bool isStar(const Pic &p) { vector<int> d(p.n, 0); for (auto [a, b] : p.T) d[a]++, d[b]++; return *max_element(d.begin(), d.end()) == p.n - 1; }

// ---- the test
static ll failures = 0;
static void fail(const string &w, const string &what) { if (++failures <= 40) printf("FAILURE %s : %s\n", what.c_str(), w.c_str()); }
struct Step { int side, v, order; bool z[2]; int raw[2], red[2]; };
struct Res { bool P = false, S2[2] = {0, 0}, SS[2] = {0, 0}, al[2] = {0, 0}, in[2] = {0, 0}, red[2] = {0, 0}; int good = 0, steps = 0; bool tight11 = true; Step best{}; };
static ll nIdent = 0, nS = 0, nS2 = 0, nOrder = 0;
static mt19937_64 gRng(12345);
static Res test(const G &g, const function<string()> &nm, bool deep) {
    Res R; S A = all(g); int r = rnk(g, A); ll f0 = deep ? fval(g, A) : 0; int i;
    int bestCost = 1 << 30;
    for (int a = 0; a < 2; a++) for (int v = 0; v < g.n[a]; v++) if (cnt(g.nb[a][v]) == 2) {
        int e[2] = {low(g.nb[a][v]), 63 - __builtin_clzll(g.nb[a][v])};
        for (int t = 0; t < 2; t++) if (cnt(g.nb[!a][e[t]]) == 2) R.P = true;
        for (int o = 0; o < 2; o++) {
            int q = e[o], p = e[1 - o];   // f = - f(G - N[q]) - f(G - q - N[p])
            S t[2] = {cutN(g, A, !a, q), cutN(g, cut(A, !a, q), !a, p)};
            Step st{a, v, o, {0, 0}, {0, 0}, {0, 0}};
            for (int k = 0; k < 2; k++) { st.raw[k] = r - rnk(g, t[k]); Red d = reduce(g, t[k]); st.z[k] = d.zero; st.red[k] = d.zero ? 99 : r - rnk(g, d.s);
                if (st.raw[k] < 1) fail(nm(), "rank loss below 1");
                if (st.raw[k] > 1) R.tight11 = false;
                if (deep) { ll ft = fval(g, t[k]); if (ft != (d.zero ? 0 : ft) || (!d.zero && llabs(fval(g, d.s)) != llabs(ft))) fail(nm(), "reduction changes |f|");
                    Red d2 = reduce(g, t[k], &gRng); nOrder++; if (d2.zero != d.zero || (!d.zero && rnk(g, d2.s) != rnk(g, d.s))) fail(nm(), "the order of the reductions matters"); } }
            if (deep) { nIdent++; if (f0 != -fval(g, t[0]) - fval(g, t[1])) fail(nm(), "identity of Lemma 3"); }
            R.steps++;
            if (st.raw[0] >= 2) R.al[a] = true;                                   // alpha(q) >= 2 at a neighbour q of v
            int alphaP = r - rnk(g, cutN(g, A, !a, p)); if (st.raw[1] - alphaP == 1) R.in[a] = true;
            bool good = st.z[0] || st.z[1] || (st.red[0] >= 2) || (st.red[1] >= 2);
            // Lemma S at (v, q): a vertex u != q of the class of q with exactly one neighbour outside N(q)
            bool hS = false; for (int u = 0; u < g.n[!a]; u++) if (u != q && cnt(g.nb[!a][u] & ~g.nb[!a][q]) == 1) hS = true;
            if (hS) { R.SS[a] = true; nS++; if (st.red[0] < 2) fail(nm(), "Lemma S"); }
            // Lemma S2 at (v, q): w of the class of v with two neighbours and exactly the common neighbour q
            bool h2 = false; FOR(i, g.nb[!a][q]) if (i != v && cnt(g.nb[a][i]) == 2 && !(g.nb[a][i] >> p & 1)) h2 = true;
            if (h2) { R.S2[a] = true; nS2++; if (st.red[1] < 2) fail(nm(), "Lemma S2"); }
            if (good) { R.good++; R.red[a] = true; int c = cnt(A.m[0]) + cnt(A.m[1]); if (st.red[0] >= 2 || st.z[0]) c -= 1; if (c < bestCost) bestCost = c, R.best = st; }
        }
    }
    if (R.P && deep) for (int v = 0; v < g.n[0]; v++) if (cnt(g.nb[0][v]) == 2) { int q; FOR(q, g.nb[0][v]) if (cnt(g.nb[1][q]) == 2) {   // Lemma 2
        int p = low(g.nb[0][v] & ~ONE(q)), u = low(g.nb[1][q] & ~ONE(v)); if (g.nb[0][u] >> p & 1) { fail(nm(), "Lemma 2: u adjacent to p"); continue; }
        S t1 = cutN(g, cutN(g, A, 0, u), 1, p), t2 = cutN(g, cut(A, 0, u), 0, v);
        if (f0 != fval(g, t1) - fval(g, t2) || rnk(g, t1) > r - 2 || rnk(g, t2) > r - 1) fail(nm(), "Lemma 2"); } }
    return R;
}
static ll T_tot = 0, T_none = 0, T_locX = 0, T_locY = 0, T_locE = 0, T_loc1 = 0, T_P = 0, T_deep = 0, T_first = 0, T_raw11 = 0, T_noP = 0, T_noPR[2] = {0, 0};
static ll T_use[2][5] = {{0}};
static ll T_viol = 0, T_star = 0, T_starNoP = 0, T_conn = 0, T_acyc = 0; static double maxQ = 0; static string maxQs;
static map<string, string> deepShown; static map<array<int, 2>, ll> deepBySize;
static u64 invariant(const G &g) {   // the same for isomorphic graphs (classes may be exchanged)
    auto mix = [](u64 x) { x ^= x >> 31; x *= 0x9E3779B97F4A7C15ULL; x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ULL; return x ^ (x >> 32); };
    vector<u64> c[2]; for (int a = 0; a < 2; a++) c[a].assign(g.n[a], 1); int j;
    for (int k = 0; k < 5; k++) { vector<u64> d[2]; for (int a = 0; a < 2; a++) for (int i = 0; i < g.n[a]; i++) { u64 h = mix(c[a][i] + 77); FOR(j, g.nb[a][i]) h += mix(c[!a][j] * 3 + 5); d[a].push_back(mix(h)); } c[0] = d[0]; c[1] = d[1]; }
    u64 s[2] = {0, 0}; for (int a = 0; a < 2; a++) for (u64 x : c[a]) s[a] += mix(x); return mix(s[0]) + mix(s[1]);
}
static function<string(int, int)> namer(const Pic &p) { return [p](int side, int i) { auto e = side ? p.T[i] : p.H[i]; return string(side ? "tree edge " : "chord ") + to_string(e.first) + "-" + to_string(e.second); }; }
static string describe(const G &g, const Pic *p, const Res &R) {
    auto nmf = p ? namer(*p) : function<string(int, int)>([](int s, int i) { return string(s ? "y" : "x") + to_string(i); });
    const Step &s = R.best; if (!R.good) return "NO GOOD STEP"; int a = s.side, e[2] = {low(g.nb[a][s.v]), 63 - __builtin_clzll(g.nb[a][s.v])}; int q = e[s.order], pp = e[1 - s.order];
    auto L = [&](int k) { return s.z[k] ? string("vanishes") : "loss " + to_string(s.raw[k]) + " becomes " + to_string(s.red[k]); };
    string o = "step at " + nmf(a, s.v) + ", q = " + nmf(!a, q) + ", p = " + nmf(!a, pp) + "; term G-N[q]: " + L(0) + "; term G-q-N[p]: " + L(1);
    int k = (s.z[0] || s.red[0] >= 2) ? 0 : 1; S A = all(g), t = k ? cutN(g, cut(A, !a, q), !a, pp) : cutN(g, A, !a, q); vector<string> tr; reduce(g, t, nullptr, &tr, nmf);
    o += "\n      reductions of the " + string(k ? "second" : "first") + " term:"; for (auto &x : tr) o += " " + x + ";"; return o;
}
static Res account(const G &g, const Pic *p, bool deep) {
    auto nm = [&]() { if (p) return show(*p); string s = "rows"; for (int i = 0; i < g.n[0]; i++) s += " " + to_string(g.nb[0][i]); return s; };
    Res R = test(g, nm, deep); T_tot++; S A = all(g); int r = rnk(g, A); ll f = fval(g, A);
    double q = llabs(f) / pow(PHI, r); if (q > maxQ) maxQ = q, maxQs = nm(); if (q > 1 + 1e-9) { T_viol++; fail(nm(), "|f| > phi^rank"); }
    if (!R.P && !R.good) { T_none++; printf("NO STEP (P) OR (R): %s\n", nm().c_str()); fflush(stdout); }
    T_P += R.P; if (!R.P) { T_noP++; T_noPR[0] += R.red[0]; T_noPR[1] += R.red[1]; } T_raw11 += R.tight11;
    bool lx = R.P || R.S2[0] || R.SS[0] || R.al[0] || R.in[0], ly = R.P || R.S2[1] || R.SS[1] || R.al[1] || R.in[1];
    T_locX += lx; T_locY += ly; T_locE += lx || ly;
    for (int a = 0; a < 2; a++) { T_use[a][0] += R.P; T_use[a][1] += R.S2[a]; T_use[a][2] += R.SS[a]; T_use[a][3] += R.al[a]; T_use[a][4] += R.in[a]; }
    if (!lx && !ly) { T_deep++; deepBySize[{g.n[1] + 1, g.n[0]}]++;
        char b[64]; snprintf(b, 64, "%02d %02d %016llx", g.n[1] + 1, g.n[0], invariant(g));
        if (!deepShown.count(b) && (deepShown.size() < 400 || string(b) < deepShown.rbegin()->first)) { deepShown[b] = (p ? showParents(*p) : nm()) + "  rank " + to_string(r) + " f " + to_string(f) + "\n      " + describe(g, p, R) + (p ? "\n      " + show(*p) : ""); if (deepShown.size() > 400) deepShown.erase(prev(deepShown.end())); } }
    return R;
}
static void summary() {
    printf("SUM reduced_connected %lld no_step %lld phi_violations %lld local_X %lld local_Y %lld local_either %lld deeper %lld with_P %lld without_P %lld without_P_good_R_at_X %lld without_P_good_R_at_Y %lld all_raw_losses_1 %lld failures %lld\n", T_tot, T_none, T_viol, T_locX, T_locY, T_locE, T_deep, T_P, T_noP, T_noPR[0], T_noPR[1], T_raw11, failures);
    for (int a = 0; a < 2; a++) printf("USE side_%s P %lld S2 %lld S %lld alpha %lld indicator %lld\n", a ? "Y" : "X", T_use[a][0], T_use[a][1], T_use[a][2], T_use[a][3], T_use[a][4]);
    printf("CHECKS identity3 %lld lemmaS %lld lemmaS2 %lld orders %lld star %lld star_without_P %lld H_connected_places %lld H_acyclic %lld\n", nIdent, nS, nS2, nOrder, T_star, T_starNoP, T_conn, T_acyc);
    printf("MAXQ %.6f %s\n", maxQ, maxQs.c_str());
    for (auto &kv : deepBySize) printf("DEEPSIZE points %d chords %d count %lld\n", kv.first[0], kv.first[1], kv.second);
    int k = 0; for (auto &kv : deepShown) { if (++k > 60) break; printf("DEEP %s | %s\n", kv.first.c_str(), kv.second.c_str()); }
}
// Proposition 7 on a reduced connected planar picture
static void prop7(const Pic &p, const G &g, const Res &R) {
    int c = comps(p.n, p.H); if (isStar(p)) { T_star++; if (!R.P) { T_starNoP++; fail(show(p), "Proposition 7: star without (P)"); } }
    if ((int)p.H.size() == p.n - c) { T_acyc++; if (!R.red[1] && !R.P) fail(show(p), "Proposition 7: H without a cycle, no good step in the second picture"); }
    if (c == 1) { vector<int> dg(p.n, 0); for (auto [a, b] : p.T) dg[a]++, dg[b]++; S A = all(g); int r = rnk(g, A);
        for (int x = 0; x < g.n[0]; x++) if (cnt(g.nb[0][x]) == 2 && dg[p.H[x].first] == 1 && dg[p.H[x].second] == 1) { int e1 = low(g.nb[0][x]), e2 = low(g.nb[0][x] & ~ONE(e1)); T_conn++;
            if (rnk(g, cutN(g, cut(A, 1, e2), 1, e1)) > r - 2 || rnk(g, cutN(g, cut(A, 1, e1), 1, e2)) > r - 2) fail(show(p), "Proposition 7: H connected"); } }
}
// The formulas of C5 section 1, for any picture without chords that are loops
static ll fA = 0, fX = 0, fI1 = 0, fI2 = 0, fG = 0, fL1 = 0, fDeg = 0;
static void formulas(const Pic &p, const G &g) {
    S A = all(g); int r = rnk(g, A), c0 = comps(p.n, p.H); string w; auto bad = [&](const char *m) { fail(show(p), m); };
    fL1++; if (r != p.n - c0) bad("Lemma 1"); { G h; h.n[0] = g.n[1]; h.n[1] = g.n[0]; for (int a = 0; a < 2; a++) for (int i = 0; i < h.n[a]; i++) h.nb[a][i] = g.nb[!a][i]; if (rnk(h, all(h)) != r) bad("rank of the transpose"); }
    auto without = [&](u64 del) { vector<pair<int, int>> E; for (int i = 0; i < g.n[0]; i++) if (!(del >> i & 1)) E.push_back(p.H[i]); return E; };
    vector<int> al(g.n[1]); vector<vector<int>> lab(g.n[1]), lab0(1); comps(p.n, p.H, &lab0[0]);
    for (int y = 0; y < g.n[1]; y++) { al[y] = comps(p.n, without(g.nb[1][y]), &lab[y]) - c0; fA++; if (r - rnk(g, cutN(g, A, 1, y)) != al[y]) bad("alpha of a tree edge");
        // alpha(y) = 1 exactly when the crossing chords join one component of H[S] to one component of H[S']
        set<pair<int, int>> J; int i; FOR(i, g.nb[1][y]) { int a = lab[y][p.H[i].first], b = lab[y][p.H[i].second]; J.insert({min(a, b), max(a, b)}); } if ((al[y] == 1) != (J.size() == 1)) bad("alpha(y) = 1 criterion"); }
    vector<vector<pair<int, int>>> HP(g.n[0]); vector<int> ax(g.n[0]);
    for (int x = 0; x < g.n[0]; x++) { HP[x] = p.H; int j; FOR(j, g.nb[0][x]) HP[x].push_back(p.T[j]); int k = cnt(g.nb[0][x]), cc = comps(p.n, HP[x]); ax[x] = k - (c0 - cc); fX++; if (r - rnk(g, cutN(g, A, 0, x)) != ax[x]) bad("alpha of a chord");
        set<int> pts, labs; FOR(j, g.nb[0][x]) { pts.insert(p.T[j].first); pts.insert(p.T[j].second); } for (int v : pts) labs.insert(lab0[0][v]); if ((ax[x] == 1) != ((int)labs.size() == k)) bad("alpha(x) = 1 criterion"); }
    for (int x = 0; x < g.n[0]; x++) if (cnt(g.nb[0][x]) == 2) for (int o = 0; o < 2; o++) { int e1 = low(g.nb[0][x]), e2 = low(g.nb[0][x] & ~ONE(e1)); if (o) swap(e1, e2);
        auto E1 = p.T[e1], E2 = p.T[e2]; int m = (E1.first == E2.first || E1.first == E2.second) ? E1.first : E1.second; int q = E2.first == m ? E2.second : E2.first; fI1++;
        if (r - rnk(g, cutN(g, cut(A, 1, e2), 1, e1)) != al[e1] + (lab[e1][m] == lab[e1][q])) bad("second term at a chord"); }
    for (int y = 0; y < g.n[1]; y++) if (cnt(g.nb[1][y]) == 2) for (int o = 0; o < 2; o++) { int x1 = low(g.nb[1][y]), x2 = low(g.nb[1][y] & ~ONE(x1)); if (o) swap(x1, x2);
        vector<pair<int, int>> E; for (int i = 0; i < (int)HP[x1].size(); i++) if (i != x2) E.push_back(HP[x1][i]); fI2++;
        if (r - rnk(g, cutN(g, cut(A, 0, x2), 0, x1)) != ax[x1] + (comps(p.n, E) > comps(p.n, HP[x1]))) bad("second term at a tree edge"); }
}
static vector<Pic> readFile(const char *path) {
    ifstream in(path); string l; vector<Pic> v; while (getline(in, l)) { size_t a = l.find("T:"), b = l.find("H:"); if (a == string::npos || b == string::npos) continue; Pic p; p.n = 0;
        auto rd = [&](string s, vector<pair<int, int>> &E) { stringstream ss(s); string t; while (ss >> t) { int x, y; char z; if (sscanf(t.c_str(), "%d-%d%c", &x, &y, &z) == 2) { E.push_back({x, y}); p.n = max(p.n, max(x, y) + 1); } } };
        rd(l.substr(a + 2, b - a - 2), p.T); rd(l.substr(b + 2), p.H); if ((int)p.T.size() == p.n - 1 && comps(p.n, p.T) == 1 && p.H.size() <= 63) v.push_back(p); }
    return v;
}
// The picture of an induced subgraph: tree edges that are deleted are contracted, chords that are deleted are left out.
static Pic contracted(const Pic &p, S c) {
    vector<pair<int, int>> E; for (int j = 0; j < (int)p.T.size(); j++) if (!(c.m[1] >> j & 1)) E.push_back(p.T[j]); vector<int> lab; comps(p.n, E, &lab); map<int, int> id; for (int x : lab) id.emplace(x, 0); int k = 0; for (auto &x : id) x.second = k++;
    Pic q; q.n = k; int i; FOR(i, c.m[1]) q.T.push_back({id[lab[p.T[i].first]], id[lab[p.T[i].second]]}); FOR(i, c.m[0]) q.H.push_back({id[lab[p.H[i].first]], id[lab[p.H[i].second]]}); return q;
}
static ll nodes = 0;
static void enumerate(const Pic &base, const function<void(const Pic &, const G &)> &leaf) {
    auto d = paths(base); int n = base.n; vector<pair<int, int>> C; vector<u64> P;
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) if (cnt(d[u][v]) >= 2) C.push_back({u, v}), P.push_back(d[u][v]);
    int M = C.size(); vector<u64> clash(M, 0); for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) if (i != j && (!(P[i] & ~P[j]) || !(P[j] & ~P[i]))) clash[i] |= ONE(j);
    Pic p = base; function<void(int, u64)> rec = [&](int i, u64 no) {   // sets of chords with incomparable paths; planar supersets need planar subsets
        nodes++; if (p.H.size()) leaf(p, graphOf(p, d));
        for (int k = i; k < M; k++) if (!(no >> k & 1)) { p.H.push_back(C[k]); if (planar(p)) rec(k + 1, no | clash[k]); p.H.pop_back(); } };
    rec(0, 0);
}
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static set<u64> seenBig;
static bool randomPic(mt19937_64 &g, int nmin, int nmax, Pic &p) {
    p.n = nmin + g() % (nmax - nmin + 1); p.T.clear(); p.H.clear(); int kind = g() % 4; int core = kind == 0 ? p.n : max(2, (int)(p.n / (2 + g() % 3)));
    for (int i = 1; i < p.n; i++) p.T.push_back({i < core ? (kind == 1 ? i - 1 : (int)(g() % i)) : (int)(g() % core), i});
    auto d = paths(p); vector<pair<int, int>> C; for (int u = 0; u < p.n; u++) for (int v = u + 1; v < p.n; v++) if (cnt(d[u][v]) >= 2) C.push_back({u, v});
    shuffle(C.begin(), C.end(), g); int mode = g() % 3; if (mode) stable_sort(C.begin(), C.end(), [&](auto &a, auto &b) { return cnt(d[a.first][a.second]) / (mode + 1) < cnt(d[b.first][b.second]) / (mode + 1); });
    int goal = p.n * (60 + g() % 120) / 100; vector<u64> used;
    for (auto &c : C) { if ((int)p.H.size() >= goal || p.H.size() >= 60) break; u64 P = d[c.first][c.second]; bool ok = true; for (u64 q : used) if (!(P & ~q) || !(q & ~P)) { ok = false; break; } if (!ok) continue;
        p.H.push_back(c); if (planar(p)) used.push_back(P); else p.H.pop_back(); }
    return p.H.size() > 0;
}
int main(int argc, char **argv) {
    string mode = argc > 1 ? argv[1] : ""; double t0 = now();
    if (mode == "exh" || mode == "formulas") { int n = atoi(argv[2]), a = atoi(argv[3]), st = atoi(argv[4]); auto L = trees(n); printf("trees %zu\n", L.size());
        for (int t = a; t < (int)L.size(); t += st) { Pic b; b.n = n; b.T = L[t]; if (n >= 10 && isStar(b)) { printf("TREE %d star skipped\n", t); continue; } ll before = T_tot, nb = nodes; double t1 = now();
            enumerate(b, [&](const Pic &p, const G &g) { if (mode == "formulas") formulas(p, g); if (!isReduced(g) || !isConnected(g)) return;
                if (g.n[0] <= 16 && mode == "formulas" && fdef(g) != fval(g, all(g))) fail(show(p), "f against the definition"); Res R = account(g, &p, mode == "formulas"); prop7(p, g, R); });
            printf("TREE %d %s star %d nodes %lld reduced %lld seconds %.1f\n", t, show(b).c_str(), (int)isStar(b), nodes - nb, T_tot - before, now() - t1); fflush(stdout); }
        if (mode == "formulas") { mt19937_64 g(n * 1000 + a);   // random sets of chords, not planar in general, chords parallel to tree edges and repeated chords allowed
            for (int k = 0; k < 200000 / st; k++) { Pic p; p.n = n; p.T = L[g() % L.size()]; int m = 1 + g() % (2 * n); for (int i = 0; i < m; i++) { int u = g() % n, v = g() % n; if (u != v) p.H.push_back({u, v}); } if (p.H.empty()) continue; formulas(p, graphOf(p, paths(p))); } }
        printf("FORMULAS lemma1 %lld alpha_y %lld alpha_x %lld indicator_chord %lld indicator_tree_edge %lld\n", fL1, fA, fX, fI1, fI2);
    } else if (mode == "random") { mt19937_64 g(atoll(argv[2])); double T = atof(argv[3]); ll made = 0, big = 0; map<int, ll> sz;
        while (now() - t0 < T) { Pic p; made++; if (!randomPic(g, atoi(argv[4]), atoi(argv[5]), p)) continue; G h = graphOf(p, paths(p)); Red d = reduce(h, all(h)); if (d.zero) continue; S s = d.s;
            while (s.m[0] | s.m[1]) { S c = component(h, s); s.m[0] &= ~c.m[0]; s.m[1] &= ~c.m[1]; if (cnt(c.m[1]) < 9) continue; big++; G k = induced(h, c); if (!isReduced(k) || !isConnected(k)) fail(show(p), "component"); sz[k.n[1] + 1]++;
                if (seenBig.size() < 6000000) seenBig.insert(invariant(k)); bool whole = k.n[0] == h.n[0] && k.n[1] == h.n[1]; account(k, whole ? &p : nullptr, big % 50 == 0); } }
        printf("RANDOM made %lld components_with_10_or_more_points %lld different_invariants %zu\n", made, big, seenBig.size()); for (auto &x : sz) printf("SIZE points %d count %lld\n", x.first, x.second);
    } else if (mode == "walk") { mt19937_64 g(atoll(argv[2])); double T = atof(argv[3]); int N = atoi(argv[4]); ll seen = 0; int least = 999; double lowest = 9;
        while (now() - t0 < T) { Pic p; G h; double cur = -1; for (int tries = 0; tries < 100000 && cur < 0; tries++) { if (!randomPic(g, 7, 12, p)) continue; h = graphOf(p, paths(p)); if (isReduced(h) && isConnected(h)) cur = 9; } if (cur < 0) continue; double temp = 0.02 + 0.1 * (g() % 100) / 100;
            for (int s = 0; s < 6000 && now() - t0 < T; s++) { Pic q = p; int k = 1 + g() % 3;
                while (k--) { int w = g() % 6;
                    if (w == 0 && q.n < N) { q.T.push_back({(int)(g() % q.n), q.n}); q.n++; int m = 1 + g() % 2; while (m--) { int u = g() % (q.n - 1); q.H.push_back({u, q.n - 1}); } }
                    else if (w == 1 && q.n > 5) { int v = q.n - 1 - g() % q.n; int d = 0; for (auto &e : q.T) d += e.first == v || e.second == v; if (d != 1) continue; Pic z; z.n = q.n - 1; auto mv = [&](int u) { return u == q.n - 1 ? v : u; };
                        for (auto e : q.T) if (e.first != v && e.second != v) z.T.push_back({mv(e.first), mv(e.second)}); for (auto e : q.H) if (e.first != v && e.second != v) z.H.push_back({mv(e.first), mv(e.second)}); q = z; }
                    else if (w <= 3) { int u = g() % q.n, v = g() % q.n; if (u != v) q.H.push_back({u, v}); } else if (q.H.size()) q.H.erase(q.H.begin() + g() % q.H.size()); }
                if (q.H.empty() || q.H.size() > 50) continue; G z = graphOf(q, paths(q)); if (!isReduced(z) || !isConnected(z) || !planar(q)) continue; seen++; Res R = account(z, &q, false);
                double val = (R.P ? 0.3 : 0) + (double)R.good / max(1, R.steps) + 0.02 * R.good; if (R.steps == 0) val = R.P; if (!R.P) { least = min(least, R.good); lowest = min(lowest, val); }
                if (val <= cur || exp((cur - val) / temp) > (g() % 1000000) / 1e6) p = q, cur = val; if (R.steps == 0) printf("NO VERTEX WITH TWO NEIGHBOURS %s\n", show(q).c_str()); } }
        printf("WALK visited %lld fewest_good_orders_without_P %d lowest_value %.3f\n", seen, least, lowest);
    } else if (mode == "file") { ll skip = 0, np = 0; vector<Pic> L; for (auto &p : readFile(argv[2])) { G g = graphOf(p, paths(p)); if (isReduced(g) && isConnected(g)) { L.push_back(p); continue; } skip++;
            Red d = reduce(g, all(g)); if (d.zero) continue; S s = d.s; while (s.m[0] | s.m[1]) { S c = component(g, s); s.m[0] &= ~c.m[0]; s.m[1] &= ~c.m[1]; L.push_back(contracted(p, c)); } }
        for (auto &p : L) { G g = graphOf(p, paths(p)); if (!isReduced(g) || !isConnected(g)) { fail(show(p), "component of a picture"); continue; } if (!planar(p)) { np++; continue; } Res R = account(g, &p, true); prop7(p, g, R);
            if (argc > 3) { formulas(p, g); printf("PIC %s rank %d f %lld P %d S2 %d%d S %d%d alpha %d%d ind %d%d good %d of %d all_raw_losses_1 %d reduced_good X%d Y%d\n", show(p).c_str(), rnk(g, all(g)), fval(g, all(g)), R.P, R.S2[0], R.S2[1], R.SS[0], R.SS[1], R.al[0], R.al[1], R.in[0], R.in[1], R.good, R.steps, R.tight11, R.red[0], R.red[1]); } }
        printf("FILE pictures_that_were_reduced_and_split_first %lld skipped_not_planar %lld\n", skip, np);
    } else if (mode == "graphs") { ifstream in(argv[2]); string l; map<int, array<ll, 3>> B; ll bad = 0, nred = 0; while (getline(in, l)) { stringstream ss(l); ll r, a, b, f; if (!(ss >> r >> a >> b >> f)) continue; vector<u64> R; u64 v; while (ss >> v) R.push_back(v);
            // the numbers after f are the rows of one class; which class is told by their count
            G g; g.n[0] = R.size(); g.n[1] = 0; for (u64 q : R) g.n[1] = max(g.n[1], 64 - __builtin_clzll(q)); if (!((g.n[0] == a && g.n[1] == b) || (g.n[0] == b && g.n[1] == a))) { bad++; continue; }
            for (int i = 0; i < g.n[1]; i++) g.nb[1][i] = 0; for (int i = 0; i < g.n[0]; i++) { g.nb[0][i] = R[i]; int j; FOR(j, R[i]) g.nb[1][j] |= ONE(i); }
            if (rnk(g, all(g)) != r) fail(l, "stored rank"); if (llabs(fval(g, all(g))) != llabs(f)) fail(l, "stored f"); auto &x = B[r]; x[0]++; x[1] = max(x[1], (ll)llabs(f)); if (!isReduced(g)) { nred++; continue; } if (!isConnected(g)) { x[2]++; continue; } account(g, nullptr, false); }
        printf("GRAPHS bad_lines %lld not_reduced %lld\n", bad, nred); for (auto &x : B) printf("RANK %d graphs %lld largest_f %lld not_connected %lld phi^rank %.3f\n", x.first, x.second[0], x.second[1], x.second[2], pow(PHI, x.first));
    } else { printf("see the head of the source\n"); return 1; }
    summary(); printf("NODES %lld SECONDS %.1f\n", nodes, now() - t0); return 0;
}
