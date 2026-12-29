// Used for: Theorem thm:twelve and Remark rem:thirteen (kappa(13) = 377), and the last row of Table tab:refined.
// Build and run: see README.md of the folder code. The method is explained in METHOD.md.
// Program W of the paper. Written from the statements of Section 9 of Paper C; no code of programs A to G is used.
//
// It lists, for rank r and a smaller class Y of n vertices, every drawing of a graph in L(r) with |X| >= n.
// Model: Y is a plane tree T with n edges (the regions of the disc are its points). X is a set of chords outside the disc between corners
// of the regions. H is the graph on the points of T with edge set X, and it has n+1-r components.
// What is different from programs C, D and E: the points of T without an edge of X ("empty points") are chosen first.
//   (1) |X| <= 2r - q, where q is the number of components of H with an edge (formula eq:blocks of the paper). As |X| >= n, q <= 2r-n.
//   (2) So exactly z = n+1-r-q points are empty, z >= 2n+1-3r, and an empty point has at least three tree edges (otherwise one of its
//       edges would be isolated or two of its edges would have the same neighbours).
//   (3) The other points carry a polygon whose corners are their corners; X is a set of sides and diagonals of it without crossings.
//       With k corners there are at most k-3 diagonals, so |X| <= (number of sides that are still allowed) + k - 3.
// For each choice of T and of the empty points, X is found by a search over the conditions "N(e) is not inside N(g)" for tree edges e, g that
// meet (enough by the argument: if N(e) lies in N(g), then it lies in N(h) for the edge h next to e on the way to g).
// usage: W_direct r n minf part parts     output: "G r n m |f| rows" for |f| >= minf, then "sizes r n m count max|f|" and "done".
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;
static int R, N, MINF; static long PART, PARTS, treeNo = 0, treesUsed = 0, searches = 0; static u64 nodes = 0;
static u64 cnt[64]; static int best[64];

// ---------- f, by a vertex of smallest degree ----------
static u32 rx[32], cy[32];
static int fval(u32 X, u32 Y) {
    int sign = 1;
    for (;;) {
        if (!X && !Y) return sign;
        int bd = 99, bv = -1; bool inX = true;
        for (u32 m = X; m; m &= m - 1) { int v = __builtin_ctz(m), d = __builtin_popcount(rx[v] & Y); if (d < bd) { bd = d; bv = v; if (d < 2) break; } }
        if (bd > 1) for (u32 m = Y; m; m &= m - 1) { int v = __builtin_ctz(m), d = __builtin_popcount(cy[v] & X); if (d < bd) { bd = d; bv = v; inX = false; if (d < 2) break; } }
        if (!bd) return 0;
        const u32 *a = inX ? rx : cy, *b = inX ? cy : rx; u32 &P = inX ? X : Y, &Q = inX ? Y : X;  // v lies in P, its neighbours in Q
        u32 nb = a[bv] & Q;
        if (bd == 1) { int u = __builtin_ctz(nb); Q &= ~nb; P &= ~b[u]; sign = -sign; continue; }
        u32 common = P; for (u32 m = nb; m; m &= m - 1) common &= b[__builtin_ctz(m)];
        P &= ~common | (1u << bv);                       // vertices with all neighbours of v can be deleted
        int s = 0;
        while (nb & (nb - 1)) { int u = __builtin_ctz(nb); nb &= nb - 1; Q &= ~(1u << u); s += inX ? fval(X & ~b[u], Y) : fval(X, Y & ~b[u]); }
        int u = __builtin_ctz(nb); Q &= ~nb; P &= ~b[u]; s += fval(X, Y);
        return -sign * s;
    }
}

// ---------- the search for X ----------
struct Tree { int np; vector<vector<int>> at; vector<array<int, 2>> ends; vector<int> cornerPoint; vector<int> cornerEdge; };
// cornerPoint: the 2n corners in the order around the circle. ends[e]: the two points of edge e.
template <int W> struct Search {
    struct B { u64 w[W]; };
    static bool any(const B& a) { u64 r = 0; for (int i = 0; i < W; i++) r |= a.w[i]; return r; }
    static int cap(const B& a, const B& b) { int c = 0; for (int i = 0; i < W; i++) c += __builtin_popcountll(a.w[i] & b.w[i]); return c; }
    static bool hit(const B& a, const B& b) { u64 r = 0; for (int i = 0; i < W; i++) r |= a.w[i] & b.w[i]; return r; }
    static int first(const B& a) { for (int i = 0; i < W; i++) if (a.w[i]) return 64 * i + __builtin_ctzll(a.w[i]); return -1; }
    static void set(B& a, int i) { a.w[i >> 6] |= 1ull << (i & 63); }
    static void clr(B& a, int i) { a.w[i >> 6] &= ~(1ull << (i & 63)); }
    vector<u32> row; vector<array<int, 2>> pt; vector<B> bad; vector<B> cond; B sides; int k, q, lo, hi, np; u32 allY;
    void leaf(const B& S, int size) {
        int m = 0; u32 r[32];
        for (int i = 0; i < W; i++) for (u64 w = S.w[i]; w; w &= w - 1) r[m++] = row[64 * i + __builtin_ctzll(w)];
        for (int j = 0; j < N; j++) cy[j] = 0;
        for (int i = 0; i < m; i++) { rx[i] = r[i]; for (u32 w = r[i]; w; w &= w - 1) cy[__builtin_ctz(w)] |= 1u << i; }
        int v = abs(fval((m == 32 ? ~0u : (1u << m) - 1), allY)); cnt[m]++; if (v > best[m]) best[m] = v;
        if (v >= MINF) { printf("G %d %d %d %d", R, N, m, v); for (int i = 0; i < m; i++) printf(" %u", r[i]); puts(""); }
    }
    // S chosen, A = chosen or still allowed, comp[p] = name of the component, nc = number of components, open = conditions not yet met.
    void go(B S, B A, int size, array<int8_t, 40> comp, int nc, bool cut, const uint8_t* open, int no) {
        nodes++;
        uint8_t mine[256]; int mn = 0; 
        for (;;) {
            if (cap(A, sides) + k - 3 < lo && k >= 3) return;
            if (size + nc - q > hi) return;
            int tot = 0; for (int i = 0; i < W; i++) tot += __builtin_popcountll(A.w[i]); if (tot < lo) return;
            if (nc == q && !cut) { cut = true; for (int i = 0; i < W; i++) for (u64 w = A.w[i] & ~S.w[i]; w; w &= w - 1) { int c = 64 * i + __builtin_ctzll(w); if (comp[pt[c][0]] != comp[pt[c][1]]) clr(A, c); } continue; }
            int pick = -1, small = 1 << 30; mn = 0;
            for (int j = 0; j < no; j++) { const B& c = cond[open[j]]; if (hit(c, S)) continue; int h = cap(c, A); if (!h) return; mine[mn++] = open[j]; if (h < small) { small = h; pick = open[j]; } }
            B free; for (int i = 0; i < W; i++) free.w[i] = A.w[i] & ~S.w[i];
            int p;
            if (pick >= 0) { B t; for (int i = 0; i < W; i++) t.w[i] = free.w[i] & cond[pick].w[i]; p = first(t); }
            else { p = first(free); if (p < 0) { if (nc == q && size >= lo && size <= hi) leaf(S, size); return; } }
            if (size == hi) { if (pick >= 0) return; A = S; continue; }
            // sets with p
            { B S2 = S, A2; set(S2, p); for (int i = 0; i < W; i++) A2.w[i] = A.w[i] & ~bad[p].w[i];
              auto c2 = comp; int nc2 = nc, a = comp[pt[p][0]], b = comp[pt[p][1]]; bool cut2 = cut;
              if (a != b) { nc2--; for (int i = 0; i < np; i++) if (c2[i] == b) c2[i] = a; }
              if (nc2 >= q) go(S2, A2, size + 1, c2, nc2, cut2, mine, mn); }
            // sets without p
            clr(A, p); open = mine; no = mn;
            // mine is rewritten in place: entries are only removed, so reading and writing the same array is safe.
        }
    }
};
template <int W> static void runW(const Tree& T, const vector<int>& corners, const vector<array<int, 2>>& pairs, const vector<u32>& rows, const vector<char>& isSide, u32 used, int q, int lo, int hi) {
    typedef typename Search<W>::B B; Search<W> s; int c = pairs.size(); B zero; memset(&zero, 0, sizeof zero);
    s.k = corners.size(); s.q = q; s.lo = lo; s.hi = hi; s.np = T.np; s.allY = N == 32 ? ~0u : (1u << N) - 1; s.row = rows; s.bad.assign(c, zero); s.sides = zero; s.pt.resize(c);
    B all = zero;
    for (int i = 0; i < c; i++) { Search<W>::set(all, i); if (isSide[i]) Search<W>::set(s.sides, i); s.pt[i] = {T.cornerPoint[corners[pairs[i][0]]], T.cornerPoint[corners[pairs[i][1]]]};
        for (int j = 0; j < i; j++) { int a = pairs[i][0], b = pairs[i][1], x = pairs[j][0], y = pairs[j][1];
            bool cross = (a < x && x < b && b < y) || (x < a && a < y && y < b); u32 m = rows[i] & rows[j];
            if (cross || m == rows[i] || m == rows[j]) { Search<W>::set(s.bad[i], j); Search<W>::set(s.bad[j], i); } } }
    vector<B> cond; auto add = [&](const B& b) { for (auto& o : cond) if (!memcmp(&o, &b, sizeof b)) return; cond.push_back(b); };
    for (int p = 0; p < T.np; p++) for (int e : T.at[p]) for (int g : T.at[p]) if (e != g) { B b = zero; for (int i = 0; i < c; i++) if (rows[i] >> e & 1 && !(rows[i] >> g & 1)) Search<W>::set(b, i); if (!Search<W>::any(b)) return; add(b); }
    for (int p = 0; p < T.np; p++) if (used >> p & 1) { B b = zero; for (int i = 0; i < c; i++) if (s.pt[i][0] == p || s.pt[i][1] == p) Search<W>::set(b, i); if (!Search<W>::any(b)) return; add(b); }
    if (cond.size() > 255) { puts("too many conditions"); exit(1); }
    // Smaller conditions make larger ones superfluous.
    for (auto& a : cond) { bool sup = false; for (auto& b : cond) if (&a != &b) { bool in = true; for (int i = 0; i < W; i++) in &= !(b.w[i] & ~a.w[i]); sup |= in; } if (!sup) s.cond.push_back(a); }
    uint8_t open[256]; for (size_t i = 0; i < s.cond.size(); i++) open[i] = i;
    array<int8_t, 40> comp; for (int i = 0; i < 40; i++) comp[i] = i; searches++;
    s.go(zero, all, 0, comp, __builtin_popcount(used), false, open, s.cond.size());
}
static void withEmpty(const Tree& T, u32 empty, int q) {
    u32 used = ((T.np == 32 ? 0 : (1u << T.np)) - 1) & ~empty; vector<int> corners; for (int i = 0; i < 2 * N; i++) if (used >> T.cornerPoint[i] & 1) corners.push_back(i);
    int k = corners.size(); vector<array<int, 2>> pairs; vector<u32> rows; vector<char> side; 
    // The path between two points is the set of tree edges which are met an odd number of times on the way round the circle.
    vector<u32> pre(2 * N + 1, 0); for (int i = 0; i < 2 * N; i++) pre[i + 1] = pre[i] ^ (1u << T.cornerEdge[i]);
    for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) { u32 r = pre[corners[a]] ^ pre[corners[b]]; if (__builtin_popcount(r) < 2) continue; pairs.push_back({a, b}); rows.push_back(r); side.push_back(b == a + 1 || (a == 0 && b == k - 1)); }
    int hi = 2 * R - q, lo = N; if (lo > hi) return; int c = pairs.size();
    if (c <= 64) runW<1>(T, corners, pairs, rows, side, used, q, lo, hi); else if (c <= 128) runW<2>(T, corners, pairs, rows, side, used, q, lo, hi);
    else if (c <= 192) runW<3>(T, corners, pairs, rows, side, used, q, lo, hi); else if (c <= 320) runW<5>(T, corners, pairs, rows, side, used, q, lo, hi);
    else if (c <= 512) runW<8>(T, corners, pairs, rows, side, used, q, lo, hi); else if (c <= 1024) runW<16>(T, corners, pairs, rows, side, used, q, lo, hi); else { puts("too many pairs"); exit(1); }
}

// ---------- plane trees, planted at a leaf, one for each class under re-planting and reflection ----------
static int word[40];   // number of children in depth-first order, for the points after the root leaf
static void tree() {
    Tree T; T.np = N + 1; T.at.resize(N + 1); T.ends.resize(N); T.cornerPoint.resize(2 * N); T.cornerEdge.resize(2 * N);
    // walk round the tree; corner i lies before the crossing of side i. Point 0 is the root leaf, edge v-1 joins v to its parent.
    int step = 0, next = 1; vector<vector<int>> nb(N + 1);   // neighbours in cyclic order
    struct F { int v, left; }; vector<F> st; st.push_back({0, 1});
    while (!st.empty()) { F& f = st.back(); int v = f.v; T.cornerPoint[step % (2 * N)] = v;
        if (f.left) { f.left--; int c = next++; nb[v].push_back(c); nb[c].push_back(v); T.at[v].push_back(c - 1); T.at[c].push_back(c - 1); T.ends[c - 1] = {v, c}; T.cornerEdge[step++] = c - 1; st.push_back({c, word[c - 1]}); }
        else { st.pop_back(); if (!st.empty()) T.cornerEdge[step++] = v - 1; } }
    // canonical test: word is the smallest among all words read from leaves in both directions
    { static thread_local vector<array<int, 3>> stack; 
      for (int root = 0; root <= N; root++) if (nb[root].size() == 1) for (int dir : {1, -1}) { if (!root && dir == 1) continue;
        int i = 0, c = 0; stack.clear(); stack.push_back({nb[root][0], root, 0});
        while (!stack.empty()) { auto [v, from, unused] = stack.back(); stack.pop_back(); int d = nb[v].size(), w = d - 1; if (w != word[i]) { c = w < word[i] ? -1 : 1; break; } i++;
            int s = find(nb[v].begin(), nb[v].end(), from) - nb[v].begin(); for (int j = d - 1; j >= 1; j--) stack.push_back({nb[v][((s + dir * j) % d + d) % d], v, 0}); }
        if (c < 0) return; } }
    if (treeNo++ % PARTS != PART) return; treesUsed++;
    vector<int> big; for (int p = 0; p <= N; p++) if (nb[p].size() >= 3) big.push_back(p); int D = big.size();
    for (int q = 1; q <= 2 * R - N; q++) { int z = N + 1 - R - q; if (z < 0 || z > D) continue;
        for (u32 s = 0; s < 1u << D; s++) if (__builtin_popcount(s) == z) { u32 e = 0; for (int i = 0; i < D; i++) if (s >> i & 1) e |= 1u << big[i]; withEmpty(T, e, q); } }
}
static int needD;
static void grow(int i, int open, int D, bool parentThin) {   // open: points still to be written; parentThin: the parent has two tree edges or is the root leaf
    if (i == N) { if (!open && D >= needD) tree(); return; }
    if (!open) return; int rest = N - i - 1;                 // points after this one
    // A bound for the number of points with three or more edges: each needs two children at least.
    for (int c = 0; open - 1 + c <= rest; c++) { if (c == 0 && parentThin) continue; if (c == 1 && i == 0) continue;   // no leaf next to a point with two edges (rule T1, proved in METHOD.md)
        int d2 = D + (c >= 2); int more = max(0, (rest - (open - 1 + c)) / 2 ); if (d2 + more < needD) continue;
        word[i] = c; grow(i + 1, open - 1 + c, d2, c == 1); }
}
int main(int c, char** v) {
    if (c < 6) { puts("usage: W_direct r n minf part parts"); return 1; }
    R = atoi(v[1]); N = atoi(v[2]); MINF = atoi(v[3]); PART = atol(v[4]); PARTS = atol(v[5]); needD = max(0, 2 * N + 1 - 3 * R);
    if (R < 2 || N < R || N > 2 * R - 1 || N > 30) { puts("sizes out of range"); return 1; }
    grow(0, 1, 0, true);
    for (int m = 0; m < 64; m++) if (cnt[m]) printf("sizes %d %d %d %llu %d\n", R, N, m, (unsigned long long)cnt[m], best[m]);
    printf("done %d %d part %ld/%ld trees %ld of %ld searches %ld nodes %llu\n", R, N, PART, PARTS, treesUsed, treeNo, searches, (unsigned long long)nodes);
}
