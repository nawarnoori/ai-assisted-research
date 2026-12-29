// Used for: Remark rem:golden.
// Build and run: see README.md of the folder code.
// D16_mc.cpp: D14_cases.cpp (the referee's program for Theorem A') with additions for D16. All checks and modes of
// D14_cases.cpp are unchanged. A "place" is a triple (picture, cluster, x in B); an "option" is a case of the proof of
// Theorem A' applied at a place with one naming of the leaves; every option writes f as a signed sum of terms.
// The additions are switched on by environment variables:
//   D16_OUT=FILE  write records to FILE: for every place its options, and for every term of an option the exact change of
//                 the rank and of the numbers of vertices of X and of Y with 1, 2, ..., 7-or-more neighbours. These are
//                 the input of D16_opt.py. With D16_STAT=1 (needs D16_RED=1) the classes of vertices are the 14 classes
//                 named in the line COORDS of the record file; these are the input of D16_opt2.py.
//   D16_RED=1     reduce every term fully before its losses are measured (the program checks that |f| does not change);
//                 terms with f = 0 are dropped. Without it the terms are taken as the proof names them.
//   D16_DUAL=1    for a picture whose T and H together are planar, also build the second picture of the same bipartite
//                 circle graph (the class X as tree, the class Y as the other edges), check that it has the same bipartite
//                 graph, run all checks on it, and count its places as places of the picture. In records the two
//                 classes of the second picture are written in the order of the first. Not together with D16_STAT.
//   D16_W=a,b,g   weights for the value of an option: the sum over its terms of a^(-rank loss) b^(-loss in X) g^(-loss in Y).
//                 The value of a picture is the smallest value of an option at any of its places.
//   D16_SHOW=1    print every place with its options, the losses of the terms and the values.
//   D16_COUNT=1   (needs D16_DUAL=1) write no records; count the planar pictures of value above 1 with the first picture
//                 alone and with both pictures, the pictures in which every place is in case S1, and the pictures of
//                 value above 1 in the first picture that have no two adjacent vertices with exactly two neighbours each.
//                 It also counts the pictures that have no good step at a vertex with two neighbours (function
//                 d16TwoValue; this test uses the bipartite graph only, not the pictures).
//                 Lines that begin with ABOVE, EVERY or NO GOOD STEP print the pictures concerned.
//   D16_PAIR=1    two adjacent vertices with exactly two neighbours each count as one more place of value a^-2 + a^-1
//                 (Lemma 2 of the D16 report). Meant for the mode walk; the counts of D16_COUNT are made without it.
//   D16_PAIR=2    for the mode walk without D16_DUAL: the walk looks for pictures of value above 1 that have no such
//                 pair. A picture of value above 1 with k such pairs gets the score value - 0.01 k, and it is counted
//                 and written as a picture of value above 1 only if k = 0.
// One new mode:
//   D16_mc walk SEED STEPS NMAX a b g [FILE [STARTFILE]]   a random walk over reduced connected pictures with T and H
//                 together planar that looks for pictures of value above 1 at the weights a, b, g (terms fully reduced).
//                 It moves to a changed picture if the score does not fall, and with probability exp(-fall/0.01) if it
//                 falls; the score is the value if that is above 1,
//                 and otherwise the value minus 0.02 for every place of value at most 1. Half of its starts are
//                 pictures of STARTFILE; it starts again after 30000 steps without gain. Pictures of value above 1 are
//                 written to FILE (at most 5000 different ones).
// Compile: g++ -O2 -std=c++17 -o D16_mc D16_mc.cpp      (needs the Boost headers for the planarity test)
//
// D14 (referee of D12, sections 9 to 15). Extends D13_cases.cpp (same referee side; no code of D12_check.py or D12b_*.py).
// Changes against D13_cases.cpp: the weights are those of Theorem A'; after case I2 the case is chosen from the wording
// of section 10 of D12 (I3', I4.0, T.a2, T.a3, I4.b, I4.c, N.a1, N.a2, N.b, N.c); for every case the program also stores
// the largest sum of weights formed with the TRUE losses; new modes "planted", "dbl" and "places".
//   D14_cases exh N PART PARTS | all N | file PATH | climb SEED STEPS NMAX        as in D13_cases.cpp
//   D14_cases random  SEED COUNT NMIN NMAX   random pictures as in D13_cases.cpp
//   D14_cases planted SEED COUNT NMIN NMAX   the same, but most planted pairs of leaves have short paths (k1 = k2 = 2)
//   D14_cases rich    SEED COUNT NMIN NMAX   a random core tree (NMIN to NMAX points) with leaves in clusters; most stay large when reduced
//   D14_cases dbl     SEED COUNT NMIN NMAX   the operation Dbl of D12 section 12 on the reduced pictures so obtained
//   D14_cases places  PATH                   every case at every cluster of the pictures in PATH, with true losses and sums
// Compile: g++ -O2 -std=c++17 -o D14_cases D14_cases.cpp      (needs the Boost headers for the planarity test)
#include <bits/stdc++.h>
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
using namespace std;
typedef unsigned long long u64;
typedef long long ll;
static inline int pc(u64 x) { return __builtin_popcountll(x); }
static inline int lo(u64 x) { return __builtin_ctzll(x); }
#define BIT(i) (1ULL << (i))

static const long double Wt = 1000.0L / 1677.0L, Wb = 2000.0L / 1677.0L, Wg = 263.0L / 250.0L;
static const long double Wa = 1.0L / (Wt * Wb * Wb * Wg * Wg);

struct Pic {
    int n = 0;
    vector<array<int, 2>> T, H;
};
// The bipartite graph of a picture: row[x] is the set of tree edges on the path of x, col[y] the set of x through y.
struct Bip {
    int nx = 0, ny = 0;
    u64 row[64], col[64];
    u64 XM = 0, YM = 0;
};
struct Sub {
    u64 x, y;
};

static string show(const Pic &p) {
    string s = "T:";
    for (auto &e : p.T) s += " " + to_string(e[0]) + "-" + to_string(e[1]);
    s += " ; H:";
    for (auto &e : p.H) s += " " + to_string(e[0]) + "-" + to_string(e[1]);
    return s;
}

// Returns false if T is not a tree on the points 0..n-1 or the picture is too large for 63-bit sets.
static bool makeBip(const Pic &p, Bip &b) {
    int n = p.n;
    b.ny = p.T.size();
    b.nx = p.H.size();
    if (b.ny > 63 || b.nx > 63 || b.ny != n - 1) return false;
    vector<vector<pair<int, int>>> adj(n);
    for (int k = 0; k < b.ny; k++) {
        adj[p.T[k][0]].push_back({p.T[k][1], k});
        adj[p.T[k][1]].push_back({p.T[k][0], k});
    }
    vector<u64> up(n, 0);
    vector<char> seen(n, 0);
    vector<int> st = {0};
    seen[0] = 1;
    int cnt = 1;
    while (!st.empty()) {
        int v = st.back();
        st.pop_back();
        for (auto &e : adj[v])
            if (!seen[e.first]) {
                seen[e.first] = 1;
                cnt++;
                up[e.first] = up[v] | BIT(e.second);
                st.push_back(e.first);
            }
    }
    if (cnt != n) return false;
    for (int y = 0; y < b.ny; y++) b.col[y] = 0;
    for (int x = 0; x < b.nx; x++) {
        b.row[x] = up[p.H[x][0]] ^ up[p.H[x][1]];
        for (u64 m = b.row[x]; m; m &= m - 1) b.col[lo(m)] |= BIT(x);
    }
    b.XM = BIT(b.nx) - 1;
    b.YM = BIT(b.ny) - 1;
    return true;
}

static int rankOf(const Bip &b, u64 xm, u64 ym) {
    u64 basis[64];
    int r = 0;
    for (u64 m = xm; m; m &= m - 1) {
        u64 v = b.row[lo(m)] & ym;
        for (int i = 0; i < r; i++) v = min(v, v ^ basis[i]);
        if (v) basis[r++] = v;
    }
    return r;
}

// f by deleting vertices: f(G) = f(G - v) - f(G - N[v]); isolated vertex gives 0; components multiply.
struct Eval {
    const Bip *b;
    unordered_map<u64, ll> memo[1];
    struct KeyHash {
        size_t operator()(const pair<u64, u64> &k) const { return k.first * 0x9E3779B97F4A7C15ULL ^ (k.second + 0x7F4A7C15ULL + (k.first << 6)); }
    };
    unordered_map<pair<u64, u64>, ll, KeyHash> mem;
    ll f(u64 xm, u64 ym) {
        if (!xm && !ym) return 1;
        const Bip &B = *b;
        int bestd = -1, bestv = -1;
        bool bestx = true;
        for (u64 m = xm; m; m &= m - 1) {
            int x = lo(m);
            u64 nb = B.row[x] & ym;
            int d = pc(nb);
            if (d == 0) return 0;
            if (d == 1) return -f(xm & ~B.col[lo(nb)], ym & ~nb);
            if (d > bestd) bestd = d, bestv = x, bestx = true;
        }
        for (u64 m = ym; m; m &= m - 1) {
            int y = lo(m);
            u64 nb = B.col[y] & xm;
            int d = pc(nb);
            if (d == 0) return 0;
            if (d == 1) return -f(xm & ~nb, ym & ~B.row[lo(nb)]);
            if (d > bestd) bestd = d, bestv = y, bestx = false;
        }
        // the component of the first vertex of X
        u64 cx = xm & -xm, cy = 0;
        while (true) {
            u64 ny = cy, nx = cx;
            for (u64 m = cx; m; m &= m - 1) ny |= B.row[lo(m)] & ym;
            for (u64 m = ny; m; m &= m - 1) nx |= B.col[lo(m)] & xm;
            if (nx == cx && ny == cy) break;
            cx = nx, cy = ny;
        }
        if (cx != xm || cy != ym) {
            ll v = f(cx, cy);
            return v ? v * f(xm & ~cx, ym & ~cy) : 0;
        }
        bool big = pc(xm) + pc(ym) >= 14;
        if (big) {
            auto it = mem.find({xm, ym});
            if (it != mem.end()) return it->second;
        }
        ll v;
        if (bestx)
            v = f(xm & ~BIT(bestv), ym) - f(xm & ~BIT(bestv), ym & ~B.row[bestv]);
        else
            v = f(xm, ym & ~BIT(bestv)) - f(xm & ~B.col[bestv], ym & ~BIT(bestv));
        if (big) mem[{xm, ym}] = v;
        return v;
    }
};

// f as the signed number of sets F in Y such that every vertex of X has a neighbour in F (second evaluator).
static ll fD(const Bip &b, u64 xm, u64 ym) {
    ll s = 0;
    u64 F = ym;
    while (true) {
        bool ok = true;
        for (u64 m = xm; m; m &= m - 1)
            if (!(b.row[lo(m)] & F)) {
                ok = false;
                break;
            }
        if (ok) s += (pc(F) & 1) ? -1 : 1;
        if (!F) break;
        F = (F - 1) & ym;
    }
    return s;
}
// f straight from the definition: the sum of (-1)^|S| over all independent sets S (third evaluator, tiny graphs).
static ll fDef(const Bip &b, u64 xm, u64 ym) {
    vector<int> xs, ys;
    for (u64 m = xm; m; m &= m - 1) xs.push_back(lo(m));
    for (u64 m = ym; m; m &= m - 1) ys.push_back(lo(m));
    int a = xs.size(), c = ys.size();
    ll s = 0;
    for (u64 S = 0; S < BIT(a + c); S++) {
        u64 sy = 0;
        for (int j = 0; j < c; j++)
            if (S >> (a + j) & 1) sy |= BIT(ys[j]);
        bool ok = true;
        for (int i = 0; i < a && ok; i++)
            if ((S >> i & 1) && (b.row[xs[i]] & sy)) ok = false;
        if (ok) s += (pc(S) & 1) ? -1 : 1;
    }
    return s;
}

// The picture of an induced subgraph: contract the tree edges that are deleted, delete the edges of H that are deleted.
static Pic subPic(const Pic &p, u64 xm, u64 ym) {
    vector<int> rep(p.n);
    iota(rep.begin(), rep.end(), 0);
    function<int(int)> find = [&](int v) { return rep[v] == v ? v : rep[v] = find(rep[v]); };
    for (int k = 0; k < (int)p.T.size(); k++)
        if (!(ym >> k & 1)) rep[find(p.T[k][0])] = find(p.T[k][1]);
    vector<int> id(p.n, -1);
    Pic q;
    for (int v = 0; v < p.n; v++)
        if (find(v) == v) id[v] = q.n++;
    for (int k = 0; k < (int)p.T.size(); k++)
        if (ym >> k & 1) q.T.push_back({id[find(p.T[k][0])], id[find(p.T[k][1])]});
    for (int k = 0; k < (int)p.H.size(); k++)
        if (xm >> k & 1) q.H.push_back({id[find(p.H[k][0])], id[find(p.H[k][1])]});
    return q;
}

static bool reducedBip(const Bip &b) {
    for (int i = 0; i < b.nx; i++) {
        if (!b.row[i]) return false;
        for (int j = 0; j < b.nx; j++)
            if (i != j && !(b.row[i] & ~b.row[j])) return false;
    }
    for (int i = 0; i < b.ny; i++) {
        if (!b.col[i]) return false;
        for (int j = 0; j < b.ny; j++)
            if (i != j && !(b.col[i] & ~b.col[j])) return false;
    }
    return true;
}
static bool connectedBip(const Bip &b) {
    if (!b.nx) return b.ny <= 1 && b.ny + b.nx <= 1;
    u64 cx = 1, cy = 0;
    while (true) {
        u64 ny = cy, nx = cx;
        for (u64 m = cx; m; m &= m - 1) ny |= b.row[lo(m)];
        for (u64 m = ny; m; m &= m - 1) nx |= b.col[lo(m)];
        if (nx == cx && ny == cy) break;
        cx = nx, cy = ny;
    }
    return cx == b.XM && cy == b.YM;
}

static void d16Stats(const Pic &q, int *h) {
    Bip b;
    makeBip(q, b);
    vector<int> td(q.n, 0);
    for (auto &e : q.T) td[e[0]]++, td[e[1]]++;
    vector<int> leafOf(b.ny, -1), parOf(b.ny, -1);
    for (int k = 0; k < b.ny; k++) {
        int u = q.T[k][0], v = q.T[k][1];
        if (td[u] == 1) leafOf[k] = u, parOf[k] = v;
        else if (td[v] == 1) leafOf[k] = v, parOf[k] = u;
    }
    vector<char> isB(b.nx, 0);
    for (int x = 0; x < b.nx; x++) {
        int d = pc(b.row[x]);
        if (d == 2) {
            int e1 = lo(b.row[x]), e2 = lo(b.row[x] & (b.row[x] - 1));
            isB[x] = leafOf[e1] >= 0 && leafOf[e2] >= 0 && parOf[e1] == parOf[e2];
            h[isB[x] ? 0 : 1]++;
        } else h[min(d, 5) - 1]++;
    }
    for (int k = 0; k < b.ny; k++) {
        int d = pc(b.col[k]);
        if (leafOf[k] >= 0) {
            if (d == 2) {
                bool inner = false;
                for (u64 m = b.col[k]; m; m &= m - 1) inner = inner || isB[lo(m)];
                h[inner ? 6 : 5]++;
            } else h[4 + min(d, 5)]++;
        } else h[8 + min(d, 5)]++;
    }
}

// ---------------------------------------------------------------------------------------------------------------
// statistics
// limit weights of section 13: a = 1, b = 2t, g = u^3/2, t = 1/u^2 with u^7(u^2-1) = 4
static const long double Lu = [] { long double lo = 1.2L, hi = 1.4L; for (int i = 0; i < 200; i++) { long double m = (lo + hi) / 2; (powl(m, 7) * (m * m - 1) < 4 ? lo : hi) = m; } return lo; }();
static const long double Lb = 2 / (Lu * Lu), Lg = Lu * Lu * Lu / 2;
static long double wA(int i, int j, int k) { return powl(Wa, -i) * powl(Wb, -j) * powl(Wg, -k); }
static long double wL(int, int j, int k) { return powl(Lb, -j) * powl(Lg, -k); }
static map<string, array<long double, 2>> maxTrue;   // largest sum with the true losses: weights of A', limit weights
static bool places = false, collecting = false;
static vector<Pic> collected;
static long long nLiteralNTfailsForTwins = 0, nTwins = 0, nOverlap = 0;
static map<string, ll> casesSeen;
static map<string, array<int, 3>> minLoss;   // smallest losses seen for each term of each case
static map<string, array<int, 3>> claimLoss;
static ll nChecked = 0, nInstances = 0, nTerms = 0, nPicturesTested = 0, nSecond = 0, nThird = 0, nSingleEdge = 0;
static long double bestRatio = 0;
static string bestRatioPic;
static long double bestRatioByRank[64];
static string bestPicByRank[64];
static ll failures = 0;

static bool planar(const Pic &p);
// ---- D16: records ----
static const int DCAP = 7;                 // degrees are capped at DCAP
static bool d16Red = false;
static unordered_map<string, int> d16PlaceId;          // place record -> id
static vector<string> d16PlaceRec, d16PlaceExample;
static vector<ll> d16PlaceCount;
static map<vector<int>, pair<ll, string>> d16PicRec;   // sorted set of place ids of a picture -> count, example
static ll d16RedChecks = 0;
static bool d16Dual = false, d16Swap = false, d16Hold = false;
static vector<int> d16Acc;
static bool d16NoRec = false;                    // walk: no records, only values
static long double d16W[3] = {1, 1, 1}, d16PicVal = 0;
static bool d16Show = false;                     // D16_SHOW=1: print every place with the values of its options
static bool d16Count = false;
static ll d16NPlanar = 0, d16AboveFirst = 0, d16AboveBoth = 0, d16NonPlanar = 0, d16AboveNonPlanar = 0;
static long double d16MaxBoth = 0, d16MaxFirst = 0;
static bool d16NonS1 = false;                    // the current picture has a place that is not in case S1
static ll d16LockedFirst = 0, d16LockedBoth = 0; // planar pictures in which every place is in case S1: first picture, both pictures
static string d16LockedExample;
// pictures whose value with the first picture alone is above 1 and whose graph has no two adjacent vertices with exactly two
// neighbours each (for such a pair Lemma "stepone" (T6) gives two terms with rank losses 2 and 1, without any cluster)
static ll d16AboveNoPair = 0, d16AboveNoPairNonPlanar = 0, d16BothAboveNoPair = 0;
static string d16MaxBothPic;
static int d16Good = 0;                          // places of the current picture with value at most 1
static ll d16DualBuilt = 0, d16DualFailed = 0;
static bool d16Stat = false;               // D16_STAT=1: finer classes of vertices in place of capped degrees (needs D16_RED=1)
static const int NSTAT = 14;
static const char *d16StatNames = "X:B2 X:O2 X:3 X:4 X:5+ Y:LE2 Y:LI2 Y:L3 Y:L4 Y:L5+ Y:I2 Y:I3 Y:I4 Y:I5+";
static bool makeBip(const Pic &p, struct Bip &b);
// The classes of the vertices of a reduced connected picture. X: B2 = joins two leaves at one point; O2 = other vertices
// with two neighbours; 3, 4, 5+ by degree. Y: leaf edges with two neighbours, LI2 if one of the two edges of H at the leaf
// goes to another leaf at the same point and LE2 if not; L3, L4, L5+ leaf edges by degree; I2..I5+ the other tree edges.
static void d16Stats(const Pic &q, int *h);
static ll nLarge = 0;
static map<string, array<ll, 3>> tight;   // places where the true sum at the limit weights is 1: all, terms reduced and connected, and T with H planar
static map<string, string> tightPlanarExample;
static void fail(const Pic &p, const string &msg) {
    failures++;
    printf("FAILURE: %s\n   picture %s\n", msg.c_str(), show(p).c_str());
    fflush(stdout);
    if (failures >= 20) {
        printf("stopping after 20 failures\n");
        exit(1);
    }
}

static long double boundOf(int r, int nx, int ny) { return powl(Wa, r) * powl(Wb, nx) * powl(Wg, ny); }

// The direct test of the inequality for one picture (any picture). Returns the ratio.
static long double testInequality(const Pic &p, const Bip &b, ll fval) {
    int r = rankOf(b, b.XM, b.YM);
    long double ratio = fabsl((long double)fval) / boundOf(r, b.nx, b.ny);
    nPicturesTested++;
    if (b.nx + b.ny > 0) {
        if (ratio > bestRatio) bestRatio = ratio, bestRatioPic = show(p);
        if (ratio > bestRatioByRank[r]) bestRatioByRank[r] = ratio, bestPicByRank[r] = show(p);
    }
    if (ratio > 1 - 1e-9L && b.nx + b.ny > 0) fail(p, "inequality of Theorem A' violated or too close to call, ratio " + to_string((double)ratio));
    return ratio;
}

struct Term {
    int sign;
    Sub s;
    int i, j, k;
    const char *name;
};

struct Checker {
    const Pic &p;
    Bip b;
    Eval ev;
    ll fG;
    int rG;
    bool crossCheck;
    int curC = -1, curX = -1;
    vector<long double> optVals;
    vector<string> optNames;
    vector<string> opts;        // D16: the options (cases with their naming) at the current place
    vector<int> placeIds;       // D16: the places of this picture
    int histG[2][DCAP + 1], statG[NSTAT];
    // D16: make the term reduced. Returns false if a vertex without neighbours appears (then f = 0).
    bool reduceSub(Sub &s) {
        while (true) {
            bool ch = false;
            for (u64 m = s.x; m && !ch; m &= m - 1) {
                int i = lo(m);
                u64 ri = b.row[i] & s.y;
                if (!ri) return false;
                for (u64 m2 = s.x; m2; m2 &= m2 - 1) {
                    int j = lo(m2);
                    if (j != i && !((b.row[j] & s.y) & ~ri)) { s.x &= ~BIT(i); ch = true; break; }
                }
            }
            for (u64 m = s.y; m && !ch; m &= m - 1) {
                int i = lo(m);
                u64 ci = b.col[i] & s.x;
                if (!ci) return false;
                for (u64 m2 = s.y; m2; m2 &= m2 - 1) {
                    int j = lo(m2);
                    if (j != i && !((b.col[j] & s.x) & ~ci)) { s.y &= ~BIT(i); ch = true; break; }
                }
            }
            if (!ch) break;
        }
        for (u64 m = s.x; m; m &= m - 1) {
            int i = lo(m);
            u64 ri = b.row[i] & s.y;
            if (pc(ri) == 1 && pc(b.col[lo(ri)] & s.x) == 1) s.x &= ~BIT(i), s.y &= ~ri;
        }
        return true;
    }
    Checker(const Pic &pp) : p(pp) {}
    ll F(Sub s) {
        ll v = ev.f(s.x, s.y);
        if (crossCheck && pc(s.y) <= 10) {
            nSecond++;
            if (fD(b, s.x, s.y) != v) fail(p, "the two evaluators of f disagree");
        }
        return v;
    }
    Sub full() { return {b.XM, b.YM}; }
    Sub rmNx(Sub s, int x) { return {s.x & ~BIT(x), s.y & ~b.row[x]}; }   // delete x and its neighbours
    Sub rmNy(Sub s, int y) { return {s.x & ~b.col[y], s.y & ~BIT(y)}; }   // delete y and its neighbours
    Sub rmx(Sub s, int x) { return {s.x & ~BIT(x), s.y}; }
    Sub rmy(Sub s, int y) { return {s.x, s.y & ~BIT(y)}; }
    int degx(Sub s, int x) { return pc(b.row[x] & s.y); }
    int degy(Sub s, int y) { return pc(b.col[y] & s.x); }

    void verify(const string &cs, vector<Term> ts) {
        ll sum = 0;
        long double sA = 0, sL = 0, cA = 0;
        string line;
        for (auto &t : ts) {
            ll v = F(t.s);
            sum += t.sign * v;
            int li = rG - rankOf(b, t.s.x, t.s.y), lj = b.nx - pc(t.s.x), lk = b.ny - pc(t.s.y);
            string key = cs + " / " + t.name;
            sA += wA(li, lj, lk), sL += wL(li, lj, lk), cA += wA(t.i, t.j, t.k);
            if (places) line += string("  ") + t.name + " f=" + to_string(v) + " (" + to_string(li) + ";" + to_string(lj) + ";" + to_string(lk) + ")";
            if (places) { Bip bq; makeBip(subPic(p, t.s.x, t.s.y), bq); if (reducedBip(bq) && connectedBip(bq)) line += " reduced"; }
            if (li < t.i || lj < t.j || lk < t.k)
                fail(p, "case " + key + ": claimed loss (" + to_string(t.i) + ";" + to_string(t.j) + ";" + to_string(t.k) + "), true loss (" + to_string(li) + ";" + to_string(lj) + ";" + to_string(lk) + ")");
            auto it = minLoss.find(key);
            if (it == minLoss.end()) {
                minLoss[key] = {li, lj, lk};
                claimLoss[key] = {t.i, t.j, t.k};
            } else {
                it->second[0] = min(it->second[0], li);
                it->second[1] = min(it->second[1], lj);
                it->second[2] = min(it->second[2], lk);
            }
            if (lj + lk < 1) fail(p, "case " + key + ": the term is not smaller than the picture");
            // the term is a picture whose bipartite graph is the induced subgraph
            Pic q = subPic(p, t.s.x, t.s.y);
            Bip bq;
            if (!makeBip(q, bq)) fail(p, "case " + key + ": the term is not a picture");
            int i = 0;
            for (u64 m = t.s.x; m; m &= m - 1, i++) {
                u64 want = 0;
                int j = 0;
                for (u64 m2 = t.s.y; m2; m2 &= m2 - 1, j++)
                    if (b.row[lo(m)] >> lo(m2) & 1) want |= BIT(j);
                if (bq.row[i] != want) fail(p, "case " + key + ": the contracted picture differs from the induced subgraph");
            }
            nTerms++;
        }
        if (sum != fG) fail(p, "case " + cs + ": the identity fails, f = " + to_string(fG) + ", sum of terms = " + to_string(sum));
        {   // D16: the record of this option
            vector<string> tv;
            long double optVal = 0;
            string optLoss;
            for (auto &t : ts) {
                Sub s = t.s;
                if (d16Red) {
                    ll before = F(s);
                    bool alive = reduceSub(s);
                    d16RedChecks++;
                    if (!alive) { if (before != 0) fail(p, "D16: a term with an isolated vertex after reduction has f != 0"); continue; }
                    ll after = F(s);
                    if (after != before && after != -before) fail(p, "D16: reduction changed |f| of a term");
                } else {
                    bool iso = false;
                    for (u64 m = s.x; m; m &= m - 1) iso = iso || !(b.row[lo(m)] & s.y);
                    for (u64 m = s.y; m; m &= m - 1) iso = iso || !(b.col[lo(m)] & s.x);
                    if (iso) continue;
                }
                {
                    int lj = b.nx - pc(s.x), lk = b.ny - pc(s.y);
                    if (d16Swap) swap(lj, lk);
                    optVal += powl(d16W[0], rankOf(b, s.x, s.y) - rG) * powl(d16W[1], -lj) * powl(d16W[2], -lk);
                    optLoss += " (" + to_string(rG - rankOf(b, s.x, s.y)) + ";" + to_string(lj) + ";" + to_string(lk) + ")";
                }
                if (d16NoRec) continue;
                string v = to_string(rankOf(b, s.x, s.y) - rG);
                if (d16Stat) {
                    int hs[NSTAT];
                    memset(hs, 0, sizeof hs);
                    u64 leftx = s.x;
                    while (leftx) {   // the components of the reduced term
                        u64 cx = leftx & -leftx, cy = 0;
                        while (true) {
                            u64 ny = cy, nx = cx;
                            for (u64 m = cx; m; m &= m - 1) ny |= b.row[lo(m)] & s.y;
                            for (u64 m = ny; m; m &= m - 1) nx |= b.col[lo(m)] & s.x;
                            if (nx == cx && ny == cy) break;
                            cx = nx, cy = ny;
                        }
                        leftx &= ~cx;
                        d16Stats(subPic(p, cx, cy), hs);
                    }
                    for (int c = 0; c < NSTAT; c++) v += "," + to_string(hs[c] - statG[c]);
                } else {
                    int h[2][DCAP + 1];
                    memset(h, 0, sizeof h);
                    for (u64 m = s.x; m; m &= m - 1) h[0][min(DCAP, pc(b.row[lo(m)] & s.y))]++;
                    for (u64 m = s.y; m; m &= m - 1) h[1][min(DCAP, pc(b.col[lo(m)] & s.x))]++;
                    for (int c = 0; c < 2; c++) for (int d = 1; d <= DCAP; d++) v += "," + to_string(h[c ^ d16Swap][d] - histG[c ^ d16Swap][d]);
                }
                tv.push_back(v);
            }
            if (cs != "S1") d16NonS1 = true;
            optVals.push_back(optVal);
            optNames.push_back(cs + optLoss);
            if (d16NoRec) return (void)casesSeen[cs]++;
            sort(tv.begin(), tv.end());
            string o = cs;
            for (auto &ch : o) if (ch == ' ') ch = '_';
            o += ":";
            for (auto &v : tv) o += " " + v;
            opts.push_back(o);
        }
        if (cs.find("shorter") == string::npos && cA > 1 + 1e-15L) fail(p, "case " + cs + ": the claimed losses give a sum above 1");
        if ((cs == "S1" || cs == "I3'") && sL > 1 - 1e-9L) {
            auto &q = tight[cs];
            q[0]++;
            bool ok = true;
            for (auto &t : ts) {
                Bip bq;
                makeBip(subPic(p, t.s.x, t.s.y), bq);
                ok = ok && reducedBip(bq) && connectedBip(bq);
            }
            if (ok) {
                q[1]++;
                if (planar(p)) {
                    q[2]++;
                    if (tightPlanarExample[cs].empty() || show(p).size() < tightPlanarExample[cs].size()) tightPlanarExample[cs] = show(p);
                }
            }
        }
        auto &mt = maxTrue[cs];
        mt[0] = max(mt[0], sA), mt[1] = max(mt[1], sL);
        if (places) printf("   cluster %d, x = %d: %-24s sum with true losses %.4Lf at A', %.4Lf at the limit;%s\n", curC, curX, cs.c_str(), sA, sL, line.c_str());
        casesSeen[cs]++;
    }

    // ---- the cases; all vertex names as in D12, section 3 ----
    void caseS1(int x, int e1, int e2, bool star, int w) {
        // e1 has no neighbour in B other than x; e1 and e2 have at least three neighbours.
        if (star) return fail(p, "S1: the tree is a star");
        Sub A0 = rmNy(full(), e2), A = rmy(A0, w), Bt = rmNy(rmy(full(), e2), e1);
        if (A0.x >> x & 1) fail(p, "S1: x is still present after deleting N[e2]");
        if ((b.col[e1] & A0.x) & ~b.col[w]) fail(p, "S1: a remaining neighbour of e1 is not adjacent to w");
        if (F(A0) != F(A)) fail(p, "S1: deleting w changes f");
        verify("S1", {{-1, A, 1, 3, 2, "G-N[e2]-w"}, {-1, Bt, 1, 3, 2, "G-e2-N[e1]"}});
    }
    void caseS2(int x, int e1, int e2, int x2) {
        // x2 is a second neighbour of e1 in B; both e1 and e2 have at least three neighbours.
        if (pc(b.row[x2]) != 2 || !(b.row[x2] >> e1 & 1)) return fail(p, "S2: x' does not have the two neighbours e1, e3");
        int e3 = lo(b.row[x2] & ~BIT(e1));
        if (e3 == e2) return fail(p, "S2: e3 = e2");
        Sub A = rmNy(full(), e1), G1 = rmNy(rmy(full(), e1), e2);
        if (!(G1.x >> x2 & 1) || (b.row[x2] & G1.y) != BIT(e3)) return fail(p, "S2: x' is not a vertex with the single neighbour e3");
        Sub Bt = rmNy(G1, e3);
        if (F(G1) != -F(Bt)) fail(p, "S2: the second step fails");
        verify("S2", {{-1, A, 1, 3, 1, "G-N[e1]"}, {+1, Bt, 2, 4, 3, "G-e1-N[e2]-N[e3]"}});
    }
    void caseI1(int x, int e1, int e2, int u1) {
        if (b.row[u1] >> e2 & 1) return fail(p, "I1: u1 is adjacent to e2");
        Sub A = rmNy(rmNx(full(), u1), e2), Bt = rmNx(rmx(full(), u1), x);
        verify("I1", {{+1, A, 2, 4, 3, "G-N[u1]-N[e2]"}, {-1, Bt, 1, 2, 2, "G-u1-N[x]"}});
    }
    void caseI2(int x, int e1, int e2, int u1, int u2) {
        // N(u1) = {e1, y}
        int y = lo(b.row[u1] & ~BIT(e1));
        if (y == e2) return fail(p, "I2: y = e2");
        Sub A = rmNy(rmNx(full(), x), y), G1 = rmNx(rmx(full(), x), u1);
        if (!(G1.y >> e2 & 1) || (b.col[e2] & G1.x) != BIT(u2)) return fail(p, "I2: e2 does not have the single neighbour u2");
        Sub Bt = rmNx(G1, u2);
        if (F(full()) != F(A) - F(G1)) fail(p, "I2: the first formula fails");
        verify("I2", {{+1, A, 2, 3, 3, "G-N[x]-N[y]"}, {+1, Bt, 2, 3, 3, "G-x-N[u1]-N[u2]"}});
    }
    // returns 1 if a case was applied with this naming
    int caseI(int x, int e1, int e2, u64 Bm, bool star, int w) {
        // N(e1) = {x, u1}
        int u1 = lo(b.col[e1] & ~BIT(x));
        if (pc(b.col[e2]) >= 3) {
            caseI1(x, e1, e2, u1);
            return 1;
        }
        int u2 = lo(b.col[e2] & ~BIT(x));
        if (u1 == u2) {
            fail(p, "I: u1 = u2");
            return 1;
        }
        int g1 = pc(b.row[u1]), g2 = pc(b.row[u2]);
        if (g1 == 2 || g2 == 2) {
            if (g1 != 2) return 0;   // the other naming does it
            caseI2(x, e1, e2, u1, u2);
            return 1;
        }
        // both chain ends have at least three neighbours
        if ((Bm >> u1 & 1) || (Bm >> u2 & 1)) {
            fail(p, "type B: a chain end lies in B");
            return 1;
        }
        if (star) {
            fail(p, "type B: the tree is a star");
            return 1;
        }
        if (!(b.row[u1] >> w & 1) || !(b.row[u2] >> w & 1)) {
            fail(p, "type B: a chain end is not adjacent to w");
            return 1;
        }
        u64 P1 = b.row[u1] & ~BIT(e1), P2 = b.row[u2] & ~BIT(e2);
        int k1 = pc(P1), k2 = pc(P2);
        Sub R = {b.XM & ~(BIT(x) | BIT(u1) | BIT(u2)), b.YM & ~(BIT(e1) | BIT(e2))};
        Sub RP1 = {R.x, R.y & ~P1}, RP2 = {R.x, R.y & ~P2};
        ll fR = F(R), fRP1 = F(RP1), fRP2 = F(RP2);
        if (fG != -fR + fRP1 + fRP2) fail(p, "type B: the three-term formula fails");
        if (rankOf(b, R.x, R.y) > rG - 2) fail(p, "type B: rank of R is too large");
        Sub alt1 = rmNy(rmNx(full(), u1), e2), alt2 = rmNy(rmNx(full(), u2), e1);
        if (alt1.x != RP1.x || alt1.y != RP1.y || alt2.x != RP2.x || alt2.y != RP2.y) fail(p, "type B: R-P1 or R-P2 is not the graph named");

        // ---- from here on: D12, section 10 ----
        if (k1 >= 3) {
            Sub Bt = rmNx(rmx(full(), u1), x);
            verify("I3'", {{+1, RP1, 2, 3, k1 + 2, "R-P1"}, {-1, Bt, 1, 2, 2, "G-u1-N[x]"}});
            return 1;
        }
        if (k2 >= 3) return 0;   // the other naming has k1 >= 3
        // k1 = k2 = 2
        if (pc(P1) != 2 || pc(P2) != 2) return fail(p, "k1 = k2 = 2 expected"), 1;
        int y1 = lo(P1 & ~BIT(w)), y2 = lo(P2 & ~BIT(w));
        int dw = pc(b.col[w] & R.x), d1 = pc(b.col[y1] & R.x), d2 = pc(b.col[y2] & R.x);
        if (d1 < 1 || d2 < 1) return fail(p, "d1 = 0 or d2 = 0"), 1;
        if (b.row[x] & (BIT(y1) | BIT(y2) | BIT(w))) return fail(p, "x is adjacent to y1, y2 or w"), 1;
        // the identity (NT), and its form for y1 = y2, whenever k1 = k2 = 2 (also for d_w = 0)
        Sub Rw = rmy(R, w), A = rmy(rmy(Rw, y1), y2), RNw = rmNy(R, w);
        Sub Mid = {R.x & ~(b.col[y1] | b.col[y2]), A.y};
        if (y1 != y2) {
            if (fG != F(A) - F(Mid) + F(RNw)) fail(p, "(NT) fails for y1 != y2");
            if (b.col[y1] & b.col[y2] & R.x) nOverlap++;
            if ((b.row[u2] >> y1 & 1) || (b.row[u1] >> y2 & 1)) fail(p, "N: y1 ~ u2 or y2 ~ u1");
        } else {
            nTwins++;
            if (fG != F(A) + F(Mid) + F(RNw)) fail(p, "the twin form of (NT) fails");
            if (fG != F(A) - F(Mid) + F(RNw)) nLiteralNTfailsForTwins++;
        }
        if (dw == 0) {
            if (fR != 0) fail(p, "I4.0: f(R) is not 0");
            verify("I4.0", {{+1, RP1, 2, 3, 4, "R-P1"}, {+1, RP2, 2, 3, 4, "R-P2"}});
            return 1;
        }
        // cases I4.b and I4.c of section 3 for a given y = y2
        auto caseB = [&](const string &nm, int y) {
            Sub RNy = rmNy(R, y), RyNw = rmNy(rmy(R, y), w);
            int dy = pc(b.col[y] & R.x), z = lo(b.col[w] & R.x);
            if (dy < 2 || dw != 1) return fail(p, nm + ": hypotheses");
            if (b.row[z] >> y & 1) {
                if (F(RNy) != 0) fail(p, nm + ": the term that should vanish does not");
                return verify(nm + " (second term vanishes)", {{+1, RP1, 2, 3, 4, "R-P1"}, {+1, RyNw, 3, 4, 4, "R-y-N[w]"}});
            }
            if (!(RNy.y >> w & 1) || (b.col[w] & RNy.x) != BIT(z)) return fail(p, nm + ": w does not have the single neighbour z");
            verify(nm, {{+1, RP1, 2, 3, 4, "R-P1"}, {-1, rmNx(RNy, z), 4, 6, 5, "R-N[y]-N[z]"}, {+1, RyNw, 3, 4, 4, "R-y-N[w]"}});
        };
        if (y1 == y2) {
            int y = y1;
            Sub RwNy = rmNy(Rw, y);
            if (d1 == 1) {
                int z = lo(b.col[y] & R.x);
                if (b.row[z] >> w & 1) return fail(p, "T.a: z is adjacent to w"), 1;
                if (!(RNw.y >> y & 1) || (b.col[y] & RNw.x) != BIT(z)) return fail(p, "T.a: y does not have the single neighbour z in R-N[w]"), 1;
                Sub Bt = rmNx(RNw, z);
                int dz = pc(b.row[z]);
                if (dz >= 3) {
                    verify("T.a3", {{+1, RP1, 2, 3, 4, "R-w-y"}, {-1, Bt, 4, 4 + dw, 3 + dz, "R-N[w]-N[z]"}, {+1, RwNy, 3, 4, 4, "R-w-N[y]"}});
                } else {
                    int yy = lo(b.row[z] & ~BIT(y));
                    if (yy == w || yy == e1 || yy == e2) return fail(p, "T.a2: y' is w, e1 or e2"), 1;
                    if (b.col[yy] & (BIT(x) | BIT(u1) | BIT(u2))) return fail(p, "T.a2: y' is adjacent to x, u1 or u2"), 1;
                    if ((b.row[z] & RP1.y) != BIT(yy)) return fail(p, "T.a2: z does not have the single neighbour y'"), 1;
                    verify("T.a2", {{-1, rmNy(RP1, yy), 3, 5, 5, "R-w-y-N[y']"}, {-1, Bt, 4, 4 + dw, 5, "R-N[w]-N[z]"}, {+1, RwNy, 3, 4, 4, "R-w-N[y]"}});
                }
                return 1;
            }
            if (dw == 1) return caseB("T I4.b", y), 1;
            verify("T I4.c", {{+1, RP1, 2, 3, 4, "R-P1"}, {+1, RNw, 3, 3 + dw, 3, "R-N[w]"}, {+1, RwNy, 3, 3 + d1, 4, "R-w-N[y]"}});
            return 1;
        }
        // y1 != y2
        if (d1 == 1 || d2 == 1) {
            if (d1 != 1) return 0;   // the other naming has d1 = 1
            int z = lo(b.col[y1] & R.x);
            if (b.row[z] >> w & 1) return fail(p, "N.a: z is adjacent to w"), 1;
            if (b.col[y1] != (BIT(u1) | BIT(z))) return fail(p, "N.a: N(y1) is not {u1, z}"), 1;
            if (!(RNw.y >> y1 & 1) || (b.col[y1] & RNw.x) != BIT(z)) return fail(p, "N.a: y1 does not have the single neighbour z in R-N[w]"), 1;
            Sub Bt = rmNx(RNw, z);
            if ((b.col[y2] & R.x) == BIT(z)) {
                verify("N.a1", {{-1, rmNx(Rw, z), 2, 4, 5, "R-w-N[z]"}, {-1, Bt, 4, 5, 5, "R-N[w]-N[z]"}});
            } else {
                verify("N.a2", {{+1, A, 2, 3, 5, "R-w-y1-y2"}, {-1, Mid, 4, 5, 5, "R-w-N[y1]-N[y2]"}, {-1, Bt, 4, 5, 5, "R-N[w]-N[z]"}});
            }
            return 1;
        }
        if (dw == 1) return caseB("N.b", y2), 1;
        verify("N.c", {{+1, A, 2, 3, 5, "R-w-y1-y2"}, {-1, Mid, 3, 5, 5, "R-w-N[y1]-N[y2]"}, {+1, RNw, 3, 5, 3, "R-N[w]"}});
        return 1;
    }

    // The whole check for one reduced connected picture that is not empty and not a single edge.
    void run(bool cross) {
        crossCheck = cross;
        if (!makeBip(p, b)) return fail(p, "not a picture");
        ev.b = &b;
        fG = ev.f(b.XM, b.YM);
        rG = rankOf(b, b.XM, b.YM);
        nChecked++;
        nLarge += p.n >= 9;
        if (cross && b.ny <= 12 && fD(b, b.XM, b.YM) != fG) fail(p, "the two evaluators of f disagree on the picture");
        if (cross && b.nx + b.ny <= 16) {
            nThird++;
            if (fDef(b, b.XM, b.YM) != fG) fail(p, "f from the definition disagrees");
        }
        testInequality(p, b, fG);
        memset(statG, 0, sizeof statG);
        if (d16Stat) d16Stats(p, statG);
        memset(histG, 0, sizeof histG);
        for (int x = 0; x < b.nx; x++) histG[0][min(DCAP, pc(b.row[x]))]++;
        for (int y = 0; y < b.ny; y++) histG[1][min(DCAP, pc(b.col[y]))]++;
        // every vertex has at least two neighbours (T5)
        for (int x = 0; x < b.nx; x++)
            if (pc(b.row[x]) < 2) return fail(p, "T5 fails for a vertex of X");
        for (int y = 0; y < b.ny; y++)
            if (pc(b.col[y]) < 2) return fail(p, "T5 fails for a vertex of Y");
        // rank = points - components of H (formula of the paper)
        {
            vector<int> rep(p.n);
            iota(rep.begin(), rep.end(), 0);
            function<int(int)> find = [&](int v) { return rep[v] == v ? v : rep[v] = find(rep[v]); };
            int comps = p.n;
            for (auto &e : p.H)
                if (find(e[0]) != find(e[1])) rep[find(e[0])] = find(e[1]), comps--;
            if (rG != p.n - comps) fail(p, "rank is not points minus components of H");
        }
        // size bound |Y| <= 2 rank - 1 for reduced pictures (used by D12 for Theorem B)
        if (b.ny > 2 * rG - 1) fail(p, "|Y| > 2 rank - 1 in a reduced picture");
        vector<vector<pair<int, int>>> adj(p.n);
        for (int k = 0; k < b.ny; k++) {
            adj[p.T[k][0]].push_back({p.T[k][1], k});
            adj[p.T[k][1]].push_back({p.T[k][0], k});
        }
        int clusters = 0;
        for (int c = 0; c < p.n; c++) {
            int nonleaf = 0, w = -1;
            vector<int> leaves;
            u64 em = 0;
            vector<int> edgeOfLeaf(p.n, -1);
            for (auto &e : adj[c]) {
                if (adj[e.first].size() == 1)
                    leaves.push_back(e.first), em |= BIT(e.second), edgeOfLeaf[e.first] = e.second;
                else
                    nonleaf++, w = e.second;
            }
            if (leaves.empty() || nonleaf >= 2) continue;
            bool star = nonleaf == 0;
            clusters++;
            // B: the edges of H with both ends among c and the leaves at c
            u64 Bm = 0;
            for (int x = 0; x < b.nx; x++) {
                int a = p.H[x][0], d = p.H[x][1];
                bool ina = a == c || edgeOfLeaf[a] >= 0, ind = d == c || edgeOfLeaf[d] >= 0;
                if (ina && ind) {
                    Bm |= BIT(x);
                    if (a == c || d == c || a == d) fail(p, "(C1): an element of B does not join two leaves");
                    else if (b.row[x] != (BIT(edgeOfLeaf[a]) | BIT(edgeOfLeaf[d]))) fail(p, "(C1): wrong neighbours of an element of B");
                }
            }
            for (u64 m = em; m; m &= m - 1) {
                int e = lo(m);
                if (!(b.col[e] & Bm)) fail(p, "(C2): a leaf edge has no neighbour in B");
                if (!star && (b.col[e] & ~Bm & ~b.col[w])) fail(p, "(C3): a neighbour of a leaf edge outside B is not adjacent to w");
            }
            if (star && Bm != b.XM) fail(p, "(C3): star, but B is not X");
            if (!Bm) fail(p, "(C2): B is empty");
            for (u64 m = Bm; m; m &= m - 1) {
                int x = lo(m);
                if (pc(b.row[x]) != 2) continue;   // already reported under (C1)
                int ea = lo(b.row[x]), eb = lo(b.row[x] & (b.row[x] - 1));
                int dA = pc(b.col[ea]), dB = pc(b.col[eb]);
                int applied = 0;
                nInstances++;
                curC = c, curX = x;
                opts.clear();
                optVals.clear();
                optNames.clear();
                if (dA >= 3 && dB >= 3) {
                    int nA = pc(b.col[ea] & Bm), nB = pc(b.col[eb] & Bm);
                    if (nA == 1 || nB == 1) {
                        if (nA == 1) caseS1(x, ea, eb, star, w), applied++;
                        if (nB == 1) caseS1(x, eb, ea, star, w), applied++;
                    } else {
                        for (int o = 0; o < 2; o++) {
                            int e1 = o ? eb : ea, e2 = o ? ea : eb;
                            for (u64 m2 = b.col[e1] & Bm & ~BIT(x); m2; m2 &= m2 - 1) caseS2(x, e1, e2, lo(m2)), applied++;
                        }
                    }
                } else {
                    if (dA == 2) applied += caseI(x, ea, eb, Bm, star, w);
                    if (dB == 2) applied += caseI(x, eb, ea, Bm, star, w);
                }
                if (!applied) fail(p, "no case of the proof applies at x = " + to_string(x) + ", cluster centre " + to_string(c));
                if (!optVals.empty()) {
                    long double pv = *min_element(optVals.begin(), optVals.end());
                    d16PicVal = min(d16PicVal, pv);
                    if (d16Show) {
                        printf("   %s cluster %d, x = %d (%d-%d):", d16Swap ? "second picture," : "first picture,", c, x, p.H[x][0], p.H[x][1]);
                        for (size_t q = 0; q < optVals.size(); q++) printf(" %s = %.4Lf;", optNames[q].c_str(), optVals[q]);
                        printf("\n");
                    }
                    d16Good += pv <= 1 + 1e-9L;
                }
                if (!d16NoRec) {   // D16: the record of this place
                    sort(opts.begin(), opts.end());
                    opts.erase(unique(opts.begin(), opts.end()), opts.end());
                    string rec;
                    for (auto &o : opts) rec += (rec.empty() ? "" : " | ") + o;
                    auto it = d16PlaceId.find(rec);
                    int id;
                    if (it == d16PlaceId.end()) {
                        id = d16PlaceRec.size();
                        d16PlaceId[rec] = id;
                        d16PlaceRec.push_back(rec), d16PlaceExample.push_back(string(d16Swap ? "SECOND PICTURE " : "") + show(p) + " @c=" + to_string(c) + ",x=" + to_string(x)), d16PlaceCount.push_back(0);
                    } else id = it->second;
                    d16PlaceCount[id]++;
                    placeIds.push_back(id);
                }
            }
        }
        if (!clusters) fail(p, "no cluster of leaves exists");
        if (d16NoRec) return;
        sort(placeIds.begin(), placeIds.end());
        placeIds.erase(unique(placeIds.begin(), placeIds.end()), placeIds.end());
        if (d16Hold) {
            d16Acc.insert(d16Acc.end(), placeIds.begin(), placeIds.end());
        } else {
            auto &pr = d16PicRec[placeIds];
            if (!pr.first++) pr.second = string(planar(p) ? "P " : "N ") + show(p);
        }
    }
};

// ---------------------------------------------------------------------------------------------------------------
// D16: the second picture of a bipartite circle graph. From a planar drawing of T with H the chords are read off by
// walking once around the tree; then the chords of X cut the disc into the points of the new tree, and every chord of Y
// joins the two regions at its ends. Returns false if T with H is not planar. Every step is checked.
static bool d16DualPic(const Pic &p, const Bip &b, Pic &q) {
    using namespace boost;
    typedef adjacency_list<vecS, vecS, undirectedS, property<vertex_index_t, int>, property<edge_index_t, int>> EG;
    EG g(p.n);
    int ny = p.T.size(), nx = p.H.size();
    for (int k = 0; k < ny; k++) add_edge(p.T[k][0], p.T[k][1], k, g);
    for (int k = 0; k < nx; k++) add_edge(p.H[k][0], p.H[k][1], ny + k, g);
    typedef std::vector<graph_traits<EG>::edge_descriptor> vec_t;
    std::vector<vec_t> emb(p.n);
    if (!boyer_myrvold_planarity_test(boyer_myrvold_params::graph = g, boyer_myrvold_params::embedding = &emb[0])) return false;
    vector<vector<array<int, 2>>> rot(p.n);   // (edge index, other end)
    for (int v = 0; v < p.n; v++)
        for (auto &e : emb[v]) {
            int s = source(e, g), t = target(e, g);
            rot[v].push_back({(int)get(edge_index, g, e), s == v ? t : s});
        }
    auto posOf = [&](int v, int e) { for (int i = 0; i < (int)rot[v].size(); i++) if (rot[v][i][0] == e) return i; return -1; };
    vector<int> seq;   // labels: tree edge k -> k, edge of H k -> ny + k
    int cur = p.T[0][1], i = posOf(cur, 0);
    seq.push_back(0);
    while ((int)seq.size() < 2 * (nx + ny)) {
        i = (i + 1) % rot[cur].size();
        int e = rot[cur][i][0];
        seq.push_back(e);
        if (e < ny) {
            cur = rot[cur][i][1];
            i = posOf(cur, e);
        }
    }
    vector<array<int, 2>> pos(nx + ny, {-1, -1});
    for (int k = 0; k < (int)seq.size(); k++) {
        if (pos[seq[k]][0] < 0) pos[seq[k]][0] = k;
        else if (pos[seq[k]][1] < 0) pos[seq[k]][1] = k;
        else return d16DualFailed++, false;
    }
    for (auto &q2 : pos) if (q2[1] < 0) return d16DualFailed++, false;
    auto cross = [&](int a, int c) { bool i1 = pos[c][0] > pos[a][0] && pos[c][0] < pos[a][1], i2 = pos[c][1] > pos[a][0] && pos[c][1] < pos[a][1]; return i1 != i2; };
    for (int x = 0; x < nx; x++) {
        for (int y = 0; y < ny; y++) if (cross(ny + x, y) != (bool)(b.row[x] >> y & 1)) return d16DualFailed++, false;
        for (int x2 = 0; x2 < x; x2++) if (cross(ny + x, ny + x2)) return d16DualFailed++, false;
    }
    // regions cut out by the chords of X
    q = Pic();
    q.n = nx + 1;
    q.T.assign(nx, {0, 0});
    q.H.assign(ny, {-1, -1});
    vector<int> st = {0};
    int next = 1;
    vector<int> child(nx, -1);
    for (int k = 0; k < (int)seq.size(); k++) {
        int e = seq[k];
        if (e >= ny) {
            int x = e - ny;
            if (child[x] < 0) { child[x] = next++; q.T[x] = {st.back(), child[x]}; st.push_back(child[x]); }
            else { if (st.back() != child[x]) return d16DualFailed++, false; st.pop_back(); }
        } else {
            if (q.H[e][0] < 0) q.H[e][0] = st.back(); else q.H[e][1] = st.back();
        }
    }
    Bip bq;
    if (!makeBip(q, bq)) return d16DualFailed++, false;
    for (int y = 0; y < ny; y++) if (bq.row[y] != b.col[y]) return d16DualFailed++, false;
    d16DualBuilt++;
    return true;
}
// one reduced connected picture: the checks of the proof, and with D16_DUAL=1 the same for the second picture
// The step at a vertex v with exactly two neighbours p, q (D16 report, Lemma 3): f(G) = -f(G - N[q]) - f(G - q - N[p]).
// This needs no picture, and v can be in either class. The function reduces both terms fully, checks the identity and
// that the reduction keeps |f|, and returns the smallest value a^(-loss of rank) summed over the terms that do not
// vanish, over all such v and both orders of p, q. It returns 1e30 if no vertex has exactly two neighbours.
static bool d16ReduceFree(const Bip &b, Sub &s) {
    while (true) {
        bool ch = false;
        for (u64 m = s.x; m && !ch; m &= m - 1) {
            int i = lo(m);
            u64 ri = b.row[i] & s.y;
            if (!ri) return false;
            for (u64 m2 = s.x; m2; m2 &= m2 - 1) {
                int j = lo(m2);
                if (j != i && !((b.row[j] & s.y) & ~ri)) { s.x &= ~BIT(i); ch = true; break; }
            }
        }
        for (u64 m = s.y; m && !ch; m &= m - 1) {
            int i = lo(m);
            u64 ci = b.col[i] & s.x;
            if (!ci) return false;
            for (u64 m2 = s.y; m2; m2 &= m2 - 1) {
                int j = lo(m2);
                if (j != i && !((b.col[j] & s.x) & ~ci)) { s.y &= ~BIT(i); ch = true; break; }
            }
        }
        if (!ch) break;
    }
    for (u64 m = s.x; m; m &= m - 1) {
        int i = lo(m);
        u64 ri = b.row[i] & s.y;
        if (pc(ri) == 1 && pc(b.col[lo(ri)] & s.x) == 1) s.x &= ~BIT(i), s.y &= ~ri;
    }
    return true;
}
static long double d16TwoValue(const Pic &p, const Bip &b) {
    int r = rankOf(b, b.XM, b.YM);
    Eval ev;
    ev.b = &b;
    ll f0 = ev.f(b.XM, b.YM);
    long double best = 1e30L;
    auto step = [&](Sub t1, Sub t2) {
        ll f1 = ev.f(t1.x, t1.y), f2 = ev.f(t2.x, t2.y);
        if (f0 != -f1 - f2) fail(p, "D16: the identity at a vertex with two neighbours fails");
        long double sum = 0;
        for (int k = 0; k < 2; k++) {
            Sub t = k ? t2 : t1;
            ll ft = k ? f2 : f1;
            bool alive = d16ReduceFree(b, t);
            ll fr = alive ? ev.f(t.x, t.y) : 0;
            if (llabs(fr) != llabs(ft)) fail(p, "D16: reducing a term at a vertex with two neighbours changes |f|");
            int loss = r - rankOf(b, t.x, t.y);
            if (alive && loss < 1) fail(p, "D16: a term at a vertex with two neighbours does not lose rank");
            if (alive && fr != 0) sum += powl(d16W[0], -loss);
        }
        best = min(best, sum);
    };
    for (int x = 0; x < b.nx; x++)
        if (pc(b.row[x]) == 2) {
            int e1 = lo(b.row[x]), e2 = lo(b.row[x] & (b.row[x] - 1));
            for (int o = 0; o < 2; o++, swap(e1, e2))
                step(Sub{b.XM & ~b.col[e2], b.YM & ~BIT(e2)}, Sub{b.XM & ~b.col[e1], b.YM & ~BIT(e2) & ~BIT(e1)});
        }
    for (int y = 0; y < b.ny; y++)
        if (pc(b.col[y]) == 2) {
            int e1 = lo(b.col[y]), e2 = lo(b.col[y] & (b.col[y] - 1));
            for (int o = 0; o < 2; o++, swap(e1, e2))
                step(Sub{b.XM & ~BIT(e2), b.YM & ~b.row[e2]}, Sub{b.XM & ~BIT(e2) & ~BIT(e1), b.YM & ~b.row[e1]});
        }
    return best;
}
static ll d16NoStepPlanar = 0, d16NoStepNonPlanar = 0, d16NoTwoVertex = 0;
static long double d16MaxTwoPlanar = 0;
// With D16_PAIR=1 two adjacent vertices with exactly two neighbours each count as one more place of the picture. Its two terms
// are those of Lemma "stepone" (T6) and lose rank at least 2 and 1 in a reduced graph (D16 report, Lemma 2), so its sum is
// a^-2 + a^-1; the terms are not computed here, the proved lower limits of the losses are used.
static int d16Pair = 0, d16NPairs = 0;
static void d16PairPlace(bool pair22) {
    if (d16Pair != 1 || !pair22) return;
    d16PicVal = min(d16PicVal, 1 / (d16W[0] * d16W[0]) + 1 / d16W[0]);
    d16Good += 1 / (d16W[0] * d16W[0]) + 1 / d16W[0] <= 1 + 1e-12L;
}
static void d16CheckPicture(const Pic &p, bool cross) {
    d16PicVal = 1e30L;
    d16Good = 0;
    d16NonS1 = false;
    Bip b;
    makeBip(p, b);
    d16NPairs = 0;
    for (int x = 0; x < b.nx; x++)
        if (pc(b.row[x]) == 2)
            for (u64 m = b.row[x]; m; m &= m - 1) d16NPairs += pc(b.col[lo(m)]) == 2;
    bool pair22 = d16NPairs > 0;
    if (!d16Dual) {
        Checker ch(p);
        ch.run(cross);
        d16PairPlace(pair22);
        return;
    }
    d16Hold = true;
    d16Acc.clear();
    {
        Checker ch(p);
        ch.run(cross);
    }
    d16PairPlace(pair22);
    long double firstVal = d16PicVal > 1e29L ? 0 : d16PicVal;
    bool firstNonS1 = d16NonS1;
    Pic q;
    bool pl = d16DualPic(p, b, q);
    if (pl && d16Show) printf("   second picture: %s\n", show(q).c_str());
    if (pl) {
        Bip bq;
        makeBip(q, bq);
        if (!reducedBip(bq) || !connectedBip(bq)) fail(p, "D16: the second picture is not reduced and connected");
        d16Swap = true;
        Checker ch(q);
        ch.run(cross);
        d16Swap = false;
    }
    d16Hold = false;
    if (d16Count) {
        long double both = d16PicVal > 1e29L ? 0 : d16PicVal;
        long double two = d16TwoValue(p, b);
        if (two > 1e29L) d16NoTwoVertex++;
        if (pair22) two = min(two, 1 / (d16W[0] * d16W[0]) + 1 / d16W[0]);
        if (two > 1 + 1e-9L) {
            (pl ? d16NoStepPlanar : d16NoStepNonPlanar)++;
            if (pl || d16NoStepNonPlanar <= 20) printf("NO GOOD STEP AT A VERTEX WITH TWO NEIGHBOURS (%s): %s\n", pl ? "planar" : "not planar", show(p).c_str());
        }
        if (pl) d16MaxTwoPlanar = max(d16MaxTwoPlanar, two);
        if (pl) {
            d16NPlanar++;
            d16AboveFirst += firstVal > 1 + 1e-9L;
            d16LockedFirst += !firstNonS1;
            if (firstVal > 1 + 1e-9L && !pair22) {
                d16AboveNoPair++;
                printf("ABOVE 1 WITH THE FIRST PICTURE AND NO ADJACENT PAIR WITH TWO NEIGHBOURS EACH: %.6Lf (both pictures %.6Lf) %s\n", firstVal, both, show(p).c_str());
            }
            d16BothAboveNoPair += both > 1 + 1e-9L && !pair22;
            if (!d16NonS1) {
                d16LockedBoth++;
                if (d16LockedExample.empty()) d16LockedExample = show(p);
                printf("EVERY PLACE OF BOTH PICTURES IS IN CASE S1: value %.6Lf %s\n", both, show(p).c_str());
            }
            d16MaxFirst = max(d16MaxFirst, firstVal);
            if (both > d16MaxBoth) d16MaxBoth = both, d16MaxBothPic = show(p);
            if (both > 1 + 1e-9L) {
                d16AboveBoth++;
                printf("ABOVE 1 WITH BOTH PICTURES: %.6Lf %s\n", both, show(p).c_str());
            }
        } else {
            d16NonPlanar++;
            d16AboveNonPlanar += firstVal > 1 + 1e-9L;
            d16AboveNoPairNonPlanar += firstVal > 1 + 1e-9L && !pair22;
        }
    }
    if (d16NoRec) return;
    sort(d16Acc.begin(), d16Acc.end());
    d16Acc.erase(unique(d16Acc.begin(), d16Acc.end()), d16Acc.end());
    auto &pr = d16PicRec[d16Acc];
    if (!pr.first++) pr.second = string(pl ? "P " : "N ") + show(p);
}

// ---------------------------------------------------------------------------------------------------------------
// unlabelled trees on n points
static string enc(int v, int par, const vector<vector<int>> &adj) {
    vector<string> ch;
    for (int u : adj[v])
        if (u != par) ch.push_back(enc(u, v, adj));
    sort(ch.begin(), ch.end());
    string s = "(";
    for (auto &c : ch) s += c;
    return s + ")";
}
static string canon(int n, const vector<int> &par) {
    vector<vector<int>> adj(n);
    for (int i = 1; i < n; i++) adj[i].push_back(par[i]), adj[par[i]].push_back(i);
    string best;
    for (int v = 0; v < n; v++) {   // smallest code over all roots: simple and safe for n <= 9
        string s = enc(v, -1, adj);
        if (best.empty() || s < best) best = s;
    }
    return best;
}
static vector<vector<int>> allTrees(int n) {
    vector<vector<int>> res;
    set<string> seen;
    vector<int> par(n, 0);
    function<void(int)> rec = [&](int i) {
        if (i == n) {
            string c = canon(n, par);
            if (seen.insert(c).second) res.push_back(par);
            return;
        }
        for (int q = 0; q < i; q++) par[i] = q, rec(i + 1);
    };
    rec(1);
    return res;
}

// Reduce a picture (delete isolated vertices and vertices v with N(w) inside N(v)), split it into its components,
// and call the checker for each component that is not a single edge.
static void reduceAndCheck(const Pic &p0, bool cross) {
    Pic p = p0;
    Bip b;
    while (true) {
        if (!makeBip(p, b)) return;
        int delx = -1, dely = -1;
        for (int i = 0; i < b.nx && delx < 0; i++) {
            if (!b.row[i]) delx = i;
            for (int j = 0; j < b.nx && delx < 0; j++)
                if (i != j && !(b.row[j] & ~b.row[i])) delx = i;
        }
        for (int i = 0; i < b.ny && delx < 0 && dely < 0; i++) {
            if (!b.col[i]) dely = i;
            for (int j = 0; j < b.ny && dely < 0; j++)
                if (i != j && !(b.col[j] & ~b.col[i])) dely = i;
        }
        if (delx < 0 && dely < 0) break;
        p = subPic(p, delx >= 0 ? b.XM & ~BIT(delx) : b.XM, dely >= 0 ? b.YM & ~BIT(dely) : b.YM);
    }
    u64 leftx = b.XM;
    while (leftx) {
        u64 cx = leftx & -leftx, cy = 0;
        while (true) {
            u64 ny = cy, nx = cx;
            for (u64 m = cx; m; m &= m - 1) ny |= b.row[lo(m)];
            for (u64 m = ny; m; m &= m - 1) nx |= b.col[lo(m)];
            if (nx == cx && ny == cy) break;
            cx = nx, cy = ny;
        }
        leftx &= ~cx;
        if (pc(cx) == 1 && pc(cy) == 1) {
            nSingleEdge++;
            continue;
        }
        Pic q = subPic(p, cx, cy);
        Bip bq;
        if (!makeBip(q, bq) || !reducedBip(bq) || !connectedBip(bq)) {
            fail(q, "a component of a reduced picture is not a reduced connected picture");
            continue;
        }
        if (collecting) {
            collected.push_back(q);
            continue;
        }
        d16CheckPicture(q, cross);
    }
}

static bool planar(const Pic &p) {
    typedef boost::adjacency_list<boost::vecS, boost::vecS, boost::undirectedS> G;
    G g(p.n);
    for (auto &e : p.T) add_edge(e[0], e[1], g);
    for (auto &e : p.H) if (e[0] != e[1]) add_edge(e[0], e[1], g);
    return boost::boyer_myrvold_planarity_test(g);
}
// the numbers of ends of edges of H at the points, and the leaves of the tree
static vector<int> endsAt(const Pic &p) {
    vector<int> d(p.n, 0);
    for (auto &e : p.H) d[e[0]]++, d[e[1]]++;
    return d;
}
static vector<int> treeDeg(const Pic &p) {
    vector<int> d(p.n, 0);
    for (auto &e : p.T) d[e[0]]++, d[e[1]]++;
    return d;
}
// Dbl at the leaf c, for any number m >= 1 of edges of H at c (D12 has m = 2): the edges at c move to l2, copies go to l1.
static Pic Dbl(const Pic &G, int c) {
    Pic q = G;
    int l1 = q.n++, l2 = q.n++;
    q.T.push_back({c, l1});
    q.T.push_back({c, l2});
    int m = q.H.size();
    vector<array<int, 2>> cp;
    for (int i = 0; i < m; i++)
        for (int s = 0; s < 2; s++)
            if (G.H[i][s] == c) q.H[i][s] = l2, cp.push_back({l1, G.H[i][1 - s]});
    for (auto &e : cp) q.H.push_back(e);
    q.H.push_back({l1, l2});
    return q;
}
struct Val { ll f; int r, nx, ny; bool red, con; };
static Val valueOf(const Pic &p) {
    Bip b;
    if (!makeBip(p, b)) { printf("too large\n"); exit(1); }
    Eval ev;
    ev.b = &b;
    Val v = {ev.f(b.XM, b.YM), rankOf(b, b.XM, b.YM), b.nx, b.ny, reducedBip(b), connectedBip(b)};
    if (b.ny <= 14 && fD(b, b.XM, b.YM) != v.f) fail(p, "the two evaluators of f disagree");
    return v;
}
static ll dN = 0, dNonzero = 0, dOther = 0, dPlanarG = 0, dPlanarDbl = 0, dSizeG = 0, dSizeBroken = 0, dGen = 0, dSameLeaf = 0, dLess = 0, dPlanarNoCut = 0;
static map<int, ll> dStepsPossible, dStepsUntilBroken;
static void doDbl(const Pic &G) {
    auto en = endsAt(G), td = treeDeg(G);
    Val g = valueOf(G);
    int twoLeaves = 0;
    for (int c = 0; c < G.n; c++) twoLeaves += td[c] == 1 && en[c] == 2;
    for (int c = 0; c < G.n; c++) {
        if (td[c] != 1) continue;
        int m = en[c];
        Pic D = Dbl(G, c);
        if (D.H.size() > 60) continue;
        Val d = valueOf(D);
        if (d.f != -2 * g.f || d.r != g.r + 1 || d.nx != g.nx + m + 1 || d.ny != g.ny + 2) fail(D, "Dbl: a number is wrong");
        if (!d.red || !d.con) fail(D, "Dbl: the result is not reduced and connected");
        if (m != 2) { dGen++; continue; }
        dN++, dNonzero += g.f != 0;
        // the two terms of S1 at (l1, l2) are copies of G: compare the matrices
        Bip bg, bd;
        makeBip(G, bg), makeBip(D, bd);
        int e1 = G.T.size(), e2 = e1 + 1, w = -1;
        for (int k = 0; k < e1; k++) if (G.T[k][0] == c || G.T[k][1] == c) w = k;
        u64 yg = bg.YM;
        auto rowsOf = [&](const Bip &b, u64 xm, u64 ym, int from, int to) {
            multiset<u64> s;
            for (u64 q = xm; q; q &= q - 1) { u64 r = b.row[lo(q)] & ym; if (from >= 0 && (r >> from & 1)) r = (r & ~BIT(from)) | BIT(to); s.insert(r); }
            return s;
        };
        auto target = rowsOf(bg, bg.XM, yg, -1, 0);
        // G - N[e2] - w: what is left has e1 in the place of w; and G - e2 - N[e1] keeps w
        auto t1 = rowsOf(bd, bd.XM & ~bd.col[e2], bd.YM & ~BIT(e2) & ~BIT(w), e1, w);
        auto t2 = rowsOf(bd, bd.XM & ~bd.col[e1], bd.YM & ~BIT(e1) & ~BIT(e2), -1, 0);
        if (t1 != target || t2 != target) fail(D, "Dbl: a term of S1 is not a copy of G");
        // leaves with exactly two edges afterwards
        auto en2 = endsAt(D), td2 = treeDeg(D);
        int two2 = 0;
        for (int v = 0; v < D.n; v++) two2 += td2[v] == 1 && en2[v] == 2;
        if (en2[G.n] == 2 || en2[G.n + 1] == 2 || two2 >= twoLeaves) dSameLeaf++;
        dStepsPossible[two2]++;
        bool pg = planar(G), pd = planar(D);
        dPlanarG += pg, dPlanarDbl += pd;
        if (pd && !pg) dOther++;
        // is there a connected set in G - c - alpha - beta that meets the tree neighbour of c and is adjacent to both alpha and beta?
        {
            vector<int> ab;
            for (auto &e : G.H) { if (e[0] == c) ab.push_back(e[1]); if (e[1] == c) ab.push_back(e[0]); }
            int v = G.T[w][0] == c ? G.T[w][1] : G.T[w][0];
            bool bad = v == ab[0] || v == ab[1] || ab[0] == ab[1], hit[2] = {false, false};
            if (!bad) {
                vector<vector<int>> adj(G.n);
                for (auto *L : {&G.T, &G.H}) for (auto &e : *L) adj[e[0]].push_back(e[1]), adj[e[1]].push_back(e[0]);
                vector<char> seen(G.n, 0);
                vector<int> st = {v};
                seen[v] = 1;
                while (!st.empty()) { int q = st.back(); st.pop_back(); for (int n : adj[q]) { if (n == ab[0]) hit[0] = true; else if (n == ab[1]) hit[1] = true; else if (n != c && !seen[n]) seen[n] = 1, st.push_back(n); } }
            }
            if (bad) fail(G, "Dbl: unexpected coincidence at the leaf c");
            if (hit[0] && hit[1]) { dPlanarNoCut++; if (pd) fail(D, "Dbl: planar although the K33 argument applies"); }
        }
        if (g.nx <= 2 * g.r - 1) { dSizeG++; dSizeBroken += d.nx > 2 * d.r - 1; dStepsUntilBroken[2 * g.r - 1 - g.nx + 1]++; }
    }
}
static void summary() {
    printf("reduced connected pictures checked: %lld; instances (picture, cluster, x in B): %lld; terms checked: %lld\n", nChecked, nInstances, nTerms);
    printf("pictures on which the inequality was tested: %lld; second evaluator used %lld times, definition used %lld times; single edges skipped: %lld\n", nPicturesTested, nSecond, nThird, nSingleEdge);
    printf("of the reduced connected pictures checked, with at least 9 points: %lld\n", nLarge);
    for (auto &q : tight) printf("tight places of %s: %lld, both terms reduced and connected: %lld, and the picture is a circle graph: %lld; smallest such: %s\n", q.first.c_str(), q.second[0], q.second[1], q.second[2], tightPlanarExample[q.first].c_str());
    printf("cases (number of times checked):\n");
    for (auto &c : casesSeen) printf("   %-30s %lld\n", c.first.c_str(), c.second);
    printf("smallest losses seen, as (rank; X; Y), against the claimed losses:\n");
    for (auto &c : minLoss) {
        auto &q = claimLoss[c.first];
        printf("   %-48s claimed (%d;%d;%d)  smallest seen (%d;%d;%d)\n", c.first.c_str(), q[0], q[1], q[2], c.second[0], c.second[1], c.second[2]);
    }
    printf("largest sum of weights with the TRUE losses, at the weights of A' and at the limit weights:\n");
    for (auto &c : maxTrue) printf("   %-30s %.6Lf  %.6Lf\n", c.first.c_str(), c.second[0], c.second[1]);
    printf("places with y1 = y2: %lld, at %lld of them (NT) as printed gives a wrong value; places with y1 != y2 whose neighbourhoods in R overlap: %lld\n", nTwins, nLiteralNTfailsForTwins, nOverlap);
    printf("largest |f|/bound over non-empty pictures: %.6Lf at %s\n", bestRatio, bestRatioPic.c_str());
    printf("largest |f|/bound by rank:\n");
    for (int r = 0; r < 64; r++)
        if (bestRatioByRank[r] > 0) printf("   rank %2d: %.6Lf at %s\n", r, bestRatioByRank[r], bestPicByRank[r].c_str());
    printf("FAILURES: %lld\n", failures);
    if (d16Count) {
        printf("D16 count at the weights a = %.10Lf, b = %.10Lf, g = %.10Lf (value of a picture: smallest sum over its places, %s)\n", d16W[0], d16W[1], d16W[2], d16Red ? "terms fully reduced" : "terms as named, not reduced");
        printf("D16 planar pictures: %lld; value above 1 with the first picture alone: %lld (largest value %.6Lf); value above 1 with both pictures: %lld (largest value %.6Lf at %s)\n", d16NPlanar, d16AboveFirst, d16MaxFirst, d16AboveBoth, d16MaxBoth, d16MaxBothPic.c_str());
        printf("D16 planar pictures in which every place is in case S1: in the first picture %lld; in both pictures %lld %s\n", d16LockedFirst, d16LockedBoth, d16LockedExample.c_str());
        printf("D16 pictures that are not planar: %lld; value above 1: %lld\n", d16NonPlanar, d16AboveNonPlanar);
        printf("D16 value above 1 with the first picture alone and no two adjacent vertices with two neighbours each: planar %lld; not planar %lld\n", d16AboveNoPair, d16AboveNoPairNonPlanar);
        printf("D16 pictures without a good step at a vertex with two neighbours (no two adjacent vertices with two neighbours each, and the step of Lemma 3 has value above 1 at every vertex with two neighbours): planar %lld (largest value of the best step in a planar picture %.6Lf); not planar %lld; pictures with no vertex with two neighbours: %lld\n", d16NoStepPlanar, d16MaxTwoPlanar, d16NoStepNonPlanar, d16NoTwoVertex);
    }
    if (const char *fn = getenv("D16_OUT")) {
        FILE *o = fopen(fn, "w");
        if (d16Stat) fprintf(o, "COORDS %s\n", d16StatNames);
        else fprintf(o, "DCAP %d RED %d\n", DCAP, (int)d16Red);
        for (size_t i = 0; i < d16PlaceRec.size(); i++) fprintf(o, "PLACE %zu %lld # %s # %s\n", i, d16PlaceCount[i], d16PlaceRec[i].c_str(), d16PlaceExample[i].c_str());
        for (auto &q : d16PicRec) {
            fprintf(o, "PIC %lld #", q.second.first);
            for (int id : q.first) fprintf(o, " %d", id);
            fprintf(o, " # %s\n", q.second.second.c_str());
        }
        fclose(o);
        if (d16Dual) printf("D16: second pictures built and compared with the transposed matrix: %lld; construction failed: %lld\n", d16DualBuilt, d16DualFailed);
        printf("D16: %zu different place records, %zu different picture records, %lld reductions of terms checked, written to %s\n", d16PlaceRec.size(), d16PicRec.size(), d16RedChecks, fn);
    }
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    string mode = argv[1];
    d16Red = getenv("D16_RED") && atoi(getenv("D16_RED"));
    d16Stat = getenv("D16_STAT") && atoi(getenv("D16_STAT"));
    d16Dual = getenv("D16_DUAL") && atoi(getenv("D16_DUAL"));
    d16Show = getenv("D16_SHOW") && atoi(getenv("D16_SHOW"));
    d16Count = getenv("D16_COUNT") && atoi(getenv("D16_COUNT"));
    d16Pair = getenv("D16_PAIR") ? atoi(getenv("D16_PAIR")) : 0;
    if (d16Count) d16NoRec = true;
    if (const char *w = getenv("D16_W")) sscanf(w, "%Lf,%Lf,%Lf", &d16W[0], &d16W[1], &d16W[2]);
    if (d16Dual && d16Stat) { printf("D16_DUAL does not work with D16_STAT\n"); return 1; }
    if (d16Stat && !d16Red) { printf("D16_STAT needs D16_RED\n"); return 1; }
    if (mode == "exh") {
        int n = atoi(argv[2]), part = atoi(argv[3]), parts = atoi(argv[4]);
        static const int known[] = {0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106};
        auto trees = allTrees(n);
        if ((int)trees.size() != known[n]) {
            printf("wrong number of trees\n");
            return 1;
        }
        ll leaves = 0;
        for (int ti = 0; ti < (int)trees.size(); ti++) {
            if (ti % parts != part) continue;
            auto &par = trees[ti];
            Pic base;
            base.n = n;
            for (int i = 1; i < n; i++) base.T.push_back({par[i], i});
            // all pairs of points and their paths
            Pic allp = base;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) allp.H.push_back({u, v});
            // rows of all pairs: compute by two-point pictures to stay within 63 bits
            int np = allp.H.size();
            vector<u64> prow(np);
            {
                Pic one = base;
                one.H.push_back({0, 0});
                for (int i = 0; i < np; i++) {
                    one.H[0] = allp.H[i];
                    Bip bb;
                    makeBip(one, bb);
                    prow[i] = bb.row[0];
                }
            }
            vector<int> chosen;
            function<void(int)> rec = [&](int idx) {
                if (idx == np) {
                    leaves++;
                    int m = chosen.size();
                    if (m == 0) return;
                    u64 col[16] = {0};
                    for (int i = 0; i < m; i++)
                        for (u64 q = prow[chosen[i]]; q; q &= q - 1) col[lo(q)] |= BIT(i);
                    for (int i = 0; i < n - 1; i++) {
                        if (!col[i]) return;
                        for (int j = 0; j < n - 1; j++)
                            if (i != j && !(col[i] & ~col[j])) return;
                    }
                    Pic p = base;
                    for (int i : chosen) p.H.push_back(allp.H[i]);
                    Bip b;
                    makeBip(p, b);
                    if (!reducedBip(b)) {
                        fail(p, "enumeration error");
                        return;
                    }
                    if (!connectedBip(b)) return;
                    if (b.nx == 1 && b.ny == 1) {
                        nSingleEdge++;
                        return;
                    }
                    d16CheckPicture(p, true);
                    return;
                }
                rec(idx + 1);
                for (int i : chosen)
                    if (!(prow[i] & ~prow[idx]) || !(prow[idx] & ~prow[i])) return;
                chosen.push_back(idx);
                rec(idx + 1);
                chosen.pop_back();
            };
            ll before = nChecked, leavesBefore = leaves;
            rec(0);
            printf("tree %d, parents", ti);
            for (int i = 1; i < n; i++) printf(" %d", par[i]);
            printf(": sets with pairwise incomparable paths %lld, reduced connected pictures %lld\n", leaves - leavesBefore, nChecked - before);
        }
        printf("mode exh, %d points, part %d of %d, %d trees in all; sets of edges of H with pairwise incomparable paths: %lld\n", n, part, parts, (int)trees.size(), leaves);
        summary();
    } else if (mode == "all") {
        int n = atoi(argv[2]);
        auto trees = allTrees(n);
        ll count = 0, zero = 0;
        for (auto &par : trees) {
            Pic base;
            base.n = n;
            for (int i = 1; i < n; i++) base.T.push_back({par[i], i});
            vector<array<int, 2>> pairs;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) pairs.push_back({u, v});
            int np = pairs.size();
            for (u64 S = 0; S < BIT(np); S++) {
                Pic p = base;
                for (int i = 0; i < np; i++)
                    if (S >> i & 1) p.H.push_back(pairs[i]);
                Bip b;
                makeBip(p, b);
                Eval ev;
                ev.b = &b;
                ll v = ev.f(b.XM, b.YM);
                if ((S & 1023) == 77 && b.ny <= 12) {
                    nSecond++;
                    if (fD(b, b.XM, b.YM) != v) fail(p, "the two evaluators of f disagree");
                }
                if (!v) zero++;
                testInequality(p, b, v);
                count++;
            }
        }
        printf("mode all, %d points: %d trees, %lld pictures (every simple graph H), of these %lld with f = 0\n", n, (int)trees.size(), count, zero);
        summary();
    } else if (mode == "rich") {
        mt19937_64 rng(atoi(argv[2]) + 1000);
        ll count = atoll(argv[3]);
        int nmin = atoi(argv[4]), nmax = atoi(argv[5]);
        auto rnd = [&](int k) { return (int)(rng() % (u64)k); };
        for (ll it = 0; it < count; it++) {
            Pic p;
            int m = nmin + rnd(nmax - nmin + 1);
            p.n = m;
            for (int i = 1; i < m; i++) p.T.push_back({rnd(2) ? i - 1 : rnd(i), i});
            auto td = treeDeg(p);
            vector<int> leaves;
            for (int c = 0; c < m; c++) {
                int k = td[c] <= 1 ? 2 + (rnd(4) == 0) : rnd(5) < 2;
                int first = p.n;
                for (int j = 0; j < k; j++) p.T.push_back({c, p.n}), leaves.push_back(p.n), p.n++;
                if (td[c] <= 1) for (int j = 0; j + 1 < k; j++) p.H.push_back({first + j, first + j + 1});
            }
            int two = 5 + rnd(5);
            for (int l : leaves) {
                int have = endsAt(p)[l], want = rnd(10) < two ? 2 : 3;
                while (have < want) { int q = rnd(p.n); if (q != l) p.H.push_back({l, q}), have++; }
            }
            for (int j = rnd(m + 1); j > 0; j--) { int u = rnd(p.n), v = rnd(p.n); if (u != v) p.H.push_back({u, v}); }
            Bip b;
            if (p.H.size() > 60 || !makeBip(p, b)) continue;
            reduceAndCheck(p, it % 4 == 0);
        }
        printf("mode rich, seed %s, %lld pictures, core tree with %d to %d points\n", argv[2], count, nmin, nmax);
        summary();
    } else if (mode == "places") {
        places = true;
        ifstream in(argv[2]);
        string line;
        while (getline(in, line)) {
            size_t a = line.find("T:"), h = line.find("; H:");
            if (a == string::npos || h == string::npos) continue;
            Pic p;
            int u, v;
            char ch;
            stringstream s1(line.substr(a + 2, h - a - 2)), s2(line.substr(h + 4));
            while (s1 >> u >> ch >> v) p.T.push_back({u, v});
            while (s2 >> u >> ch >> v) p.H.push_back({u, v});
            p.n = p.T.size() + 1;
            Val q = valueOf(p);
            printf("%s: rank %d, |X| %d, |Y| %d, f = %lld, reduced %d, connected %d, T and H together planar (circle graph) %d, |f|/bound %.4Lf\n", line.substr(0, a).c_str(), q.r, q.nx, q.ny, q.f, q.red, q.con, planar(p), fabsl(q.f) / boundOf(q.r, q.nx, q.ny));
            Checker c(p);
            c.run(true);
            // the terms of I3 with x = 0, u1 = 1, u2 = 2, e1 = 0, e2 = 1 (order used in the file), from both ends
            for (int o = 0; o < 2 && p.H.size() > 6; o++) {
                int u1 = 1 + o, e2 = 1 - o, x = 0;
                Sub t1 = c.rmNy(c.rmNx(c.full(), u1), e2), t2 = c.rmNx(c.rmx(c.full(), u1), x);
                for (Sub t : {t1, t2}) {
                    Pic tp = subPic(p, t.x, t.y);
                    Val q2 = valueOf(tp);
                    printf("   term from end %d: rank %d, |X| %d, |Y| %d, f = %lld, reduced %d, connected %d, loss (%d;%d;%d), |f|/bound %.4Lf, planar %d\n", o + 1, q2.r, q2.nx, q2.ny, q2.f, q2.red, q2.con, q.r - q2.r, q.nx - q2.nx, q.ny - q2.ny, fabsl(q2.f) / boundOf(q2.r, q2.nx, q2.ny), planar(tp));
                }
            }
        }
        printf("FAILURES: %lld\n", failures);
    } else if (mode == "random" || mode == "planted" || mode == "dbl") {
        bool plant = mode == "planted";
        collecting = mode == "dbl";
        unsigned seed = atoi(argv[2]);
        ll count = atoll(argv[3]);
        int nmin = atoi(argv[4]), nmax = atoi(argv[5]);
        mt19937_64 rng(seed);
        auto rnd = [&](int k) { return (int)(rng() % (u64)k); };
        for (ll it = 0; it < count; it++) {
            Pic p;
            int n0 = nmin + rnd(nmax - nmin + 1);
            p.n = 1;
            int style = rnd(3);
            // a random tree; style 0 uniform attachment, style 1 long branches, style 2 mixed
            while (p.n < n0) {
                int par = (style == 0 || (style == 2 && rnd(2))) ? rnd(p.n) : max(0, p.n - 1 - rnd(2));
                p.T.push_back({par, p.n});
                p.n++;
            }
            // cherries: a new point with two (sometimes three) new leaves, the leaves joined, each leaf with one or two edges going away
            int cher = plant ? 1 + rnd(3) : rnd(4);
            vector<int> planted;
            for (int q = 0; q < cher && p.n + 4 <= 40; q++) {
                int at = rnd(p.n), c = p.n++;
                p.T.push_back({at, c});
                int nl = plant ? 2 : 2 + (rnd(4) == 0);
                vector<int> nbrs;
                for (auto &e : p.T) {
                    if (e[0] == at && e[1] != c) nbrs.push_back(e[1]);
                    if (e[1] == at && e[0] != c) nbrs.push_back(e[0]);
                }
                vector<int> ls;
                for (int j = 0; j < nl; j++) {
                    ls.push_back(p.n);
                    p.T.push_back({c, p.n});
                    p.n++;
                }
                for (int j = 0; j + 1 < nl; j++) p.H.push_back({ls[j], ls[j + 1]});
                for (int l : ls) {
                    if (plant && !nbrs.empty() && rnd(10) < 9) {
                        p.H.push_back({l, nbrs[rnd(nbrs.size())]});
                        planted.push_back(l);
                        continue;
                    }
                    int k = 1 + (rnd(3) == 0);
                    for (int j = 0; j < k; j++) {
                        int far = rnd(p.n);
                        if (far != l) p.H.push_back({l, far});
                    }
                    planted.push_back(l);
                }
            }
            vector<int> deg(p.n, 0);
            for (auto &e : p.T) deg[e[0]]++, deg[e[1]]++;
            vector<int> lv;
            for (int v = 0; v < p.n; v++)
                if (deg[v] == 1) lv.push_back(v);
            int m = p.n / 2 + rnd(p.n + 1);
            for (int j = 0; j < m && (int)p.H.size() < 60; j++) {
                int a = (rnd(10) < 6 && !lv.empty()) ? lv[rnd(lv.size())] : rnd(p.n);
                int d = (rnd(10) < 6 && !lv.empty()) ? lv[rnd(lv.size())] : rnd(p.n);
                if (a == d) continue;
                if ((plant ? rnd(12) : rnd(3)) && (find(planted.begin(), planted.end(), a) != planted.end() || find(planted.begin(), planted.end(), d) != planted.end())) continue;
                p.H.push_back({a, d});
            }
            Bip b;
            if (!makeBip(p, b)) continue;
            Eval ev;
            ev.b = &b;
            testInequality(p, b, ev.f(b.XM, b.YM));
            reduceAndCheck(p, it % 4 == 0);
            if (collecting) {
                for (auto &q : collected) doDbl(q);
                collected.clear();
            }
        }
        if (collecting) {
            printf("Dbl at a leaf with exactly two edges of H: %lld times on reduced connected pictures (f not 0: %lld); f -> -2f, rank+1, |X|+3, |Y|+2, reduced, connected, both terms of S1 copies of G\n", dN, dNonzero);
            printf("the same operation at a leaf with m != 2 edges (|X| + m + 1): %lld times\n", dGen);
            printf("times that one of the new leaves has exactly two edges, or the number of such leaves did not fall: %lld\n", dSameLeaf);
            printf("leaves with exactly two edges that are left after one Dbl (number: times):");
            for (auto &q : dStepsPossible) printf(" %d: %lld,", q.first, q.second);
            printf("\nG a circle graph (planar): %lld; Dbl(G) a circle graph: %lld; Dbl(G) but not G: %lld; K33 argument applies: %lld\n", dPlanarG, dPlanarDbl, dOther, dPlanarNoCut);
            printf("G with |X| <= 2 rank - 1: %lld; of these Dbl(G) breaks the bound: %lld; number of steps until it is broken (number: times):", dSizeG, dSizeBroken);
            for (auto &q : dStepsUntilBroken) printf(" %d: %lld,", q.first, q.second);
            printf("\n");
        }
        printf("mode %s, seed %u, %lld pictures with %d to %d points before the cherries\n", mode.c_str(), seed, count, nmin, nmax);
        summary();
    } else if (mode == "file") {
        ifstream in(argv[2]);
        string line;
        ll parsed = 0, skipped = 0;
        while (getline(in, line)) {
            size_t a = line.find("T:"), h = line.find("; H:");
            if (a == string::npos || h == string::npos || h < a) continue;
            auto parse = [&](const string &s, vector<array<int, 2>> &out) {
                stringstream ss(s);
                string tok;
                while (ss >> tok) {
                    int u, v;
                    char extra;
                    if (sscanf(tok.c_str(), "%d-%d%c", &u, &v, &extra) != 2) return false;
                    out.push_back({u, v});
                }
                return true;
            };
            Pic p;
            if (!parse(line.substr(a + 2, h - a - 2), p.T) || !parse(line.substr(h + 4), p.H)) {
                skipped++;
                continue;
            }
            p.n = p.T.size() + 1;
            bool ok = true;
            for (auto &e : p.T) ok = ok && e[0] >= 0 && e[1] >= 0 && e[0] < p.n && e[1] < p.n;
            for (auto &e : p.H) ok = ok && e[0] >= 0 && e[1] >= 0 && e[0] < p.n && e[1] < p.n;
            Bip b;
            if (!ok || !makeBip(p, b)) {
                skipped++;
                continue;
            }
            parsed++;
            Eval ev;
            ev.b = &b;
            ll v = b.ny <= 20 ? fD(b, b.XM, b.YM) : ev.f(b.XM, b.YM);
            if (b.ny <= 20 && b.nx + b.ny <= 40 && ev.f(b.XM, b.YM) != v) fail(p, "the two evaluators of f disagree");
            long double ratio = testInequality(p, b, v);
            printf("rank %2d |X| %2d |Y| %2d f %8lld |f|/bound %.4Lf : %s\n", rankOf(b, b.XM, b.YM), b.nx, b.ny, v, ratio, line.substr(0, a).c_str());
            reduceAndCheck(p, true);
        }
        printf("mode file %s: %lld pictures read, %lld lines with T: and H: skipped (not a tree-and-graph picture in plain form)\n", argv[2], parsed, skipped);
        summary();
    } else if (mode == "walk") {
        unsigned seed = atoi(argv[2]);
        ll steps = atoll(argv[3]);
        int nmax = atoi(argv[4]);
        d16W[0] = strtold(argv[5], 0), d16W[1] = strtold(argv[6], 0), d16W[2] = strtold(argv[7], 0);
        FILE *out = argc > 8 ? fopen(argv[8], "w") : nullptr;
        d16Red = d16NoRec = true;
        mt19937_64 rng(seed);
        auto rnd = [&](int k) { return (int)(rng() % (u64)k); };
        auto uni = [&]() { return (rng() >> 11) * (1.0 / 9007199254740992.0); };
        ll evaluated = 0, above = 0, restarts = 0;
        long double best = 0;
        string bestPic;
        map<int, long double> bestByN;
        set<string> seenAbove;
        // value of a candidate: reduce it, take the component of largest value; returns -1 if not usable
        auto value = [&](const Pic &q, Pic &comp) -> long double {
            Bip b;
            if (q.H.size() > 60 || !makeBip(q, b) || !planar(q)) return -1e9L;
            collecting = true;
            collected.clear();
            reduceAndCheck(q, false);
            collecting = false;
            long double v = -1e9L;
            comp = Pic();
            if (collected.empty()) return -1e9L;
            for (auto &c : collected) {
                d16CheckPicture(c, false);
                evaluated++;
                long double cv = d16PicVal > 1e29L ? 0 : d16PicVal;
                long double sc = cv > 1 + 1e-9L ? cv : min(cv, (long double)1) - 0.02L * d16Good;   // the score the walk raises
                if (d16Pair == 2 && cv > 1 + 1e-9L) {
                    sc -= 0.01L * d16NPairs;
                    if (d16NPairs > 0) cv = 1;   // such a picture is not counted or written as one of value above 1
                }
                if (sc > v || comp.n == 0) v = sc, comp = c;
                if (cv > bestByN[c.n]) bestByN[c.n] = cv;
                if (cv > best) best = cv, bestPic = show(c);
                if (cv > 1 + 1e-9L) {
                    above++;
                    if (out && seenAbove.size() < 5000 && seenAbove.insert(show(c)).second) fprintf(out, "%.5Lf %s\n", cv, show(c).c_str()), fflush(out);
                }
            }
            collected.clear();
            return v;
        };
        auto fresh = [&]() {
            Pic p;
            p.n = 4 + rnd(6);
            for (int i = 1; i < p.n; i++) p.T.push_back({rnd(i), i});
            int m = 3 + rnd(2 * p.n);
            for (int j = 0; j < m; j++) {
                int a = rnd(p.n), d = rnd(p.n);
                if (a != d) p.H.push_back({a, d});
            }
            return p;
        };
        vector<Pic> starts;
        if (argc > 9) {
            ifstream in(argv[9]);
            string line;
            while (getline(in, line)) {
                size_t a = line.find("T:"), h = line.find("; H:");
                if (a == string::npos || h == string::npos) continue;
                Pic p;
                int u, v;
                char ch;
                stringstream s1(line.substr(a + 2, h - a - 2)), s2(line.substr(h + 4));
                while (s1 >> u >> ch >> v) p.T.push_back({u, v});
                while (s2 >> u >> ch >> v) p.H.push_back({u, v});
                p.n = p.T.size() + 1;
                if (p.n <= nmax) starts.push_back(p);
            }
        }
        Pic cur, tmp;
        long double curv = -1e9L;
        ll sinceGain = 0;
        for (ll it = 0; it < steps; it++) {
            if (curv < -1e8L) {
                Pic q = (!starts.empty() && rnd(2)) ? starts[rnd(starts.size())] : fresh();
                curv = value(q, tmp);
                if (curv > -1e8L) cur = tmp;
                sinceGain = 0;
                continue;
            }
            Pic q = cur;
            int moves = 1 + rnd(3);
            for (int mv = 0; mv < moves; mv++) {
                int kind = rnd(9);
                if (kind == 0 && q.H.size() < 56) {
                    int a = rnd(q.n), d = rnd(q.n);
                    if (a != d) q.H.push_back({a, d});
                } else if (kind == 1 && !q.H.empty()) {
                    q.H.erase(q.H.begin() + rnd(q.H.size()));
                } else if (kind == 2 && !q.H.empty()) {
                    int i = rnd(q.H.size()), s = rnd(2), v = rnd(q.n);
                    if (v != q.H[i][1 - s]) q.H[i][s] = v;
                } else if (kind == 3 && q.n < nmax) {
                    int at = rnd(q.n);
                    q.T.push_back({at, q.n});
                    q.H.push_back({q.n, rnd(q.n)});
                    q.H.push_back({q.n, rnd(q.n)});
                    q.n++;
                } else if (kind == 4 && q.n < nmax && !q.T.empty()) {
                    int k = rnd(q.T.size()), bq = q.T[k][1];
                    q.T[k][1] = q.n;
                    q.T.push_back({q.n, bq});
                    q.n++;
                } else if (kind == 5 && q.n > 4) {
                    u64 xm = BIT(q.H.size()) - 1, ym = (BIT(q.T.size()) - 1) & ~BIT(rnd(q.T.size()));
                    q = subPic(q, xm, ym);
                    vector<array<int, 2>> h2;
                    for (auto &e : q.H)
                        if (e[0] != e[1]) h2.push_back(e);
                    q.H = h2;
                } else if (kind == 6 && q.n > 3) {
                    vector<int> deg(q.n, 0);
                    for (auto &e : q.T) deg[e[0]]++, deg[e[1]]++;
                    int k = rnd(q.T.size());
                    int s = deg[q.T[k][0]] == 1 ? 0 : deg[q.T[k][1]] == 1 ? 1 : -1;
                    if (s >= 0) {
                        int v = rnd(q.n);
                        if (v != q.T[k][s]) q.T[k][1 - s] = v;
                    }
                } else if (kind == 7 && q.n + 3 <= nmax) {
                    int at = rnd(q.n), c = q.n, l1 = q.n + 1, l2 = q.n + 2;
                    q.n += 3;
                    q.T.push_back({at, c});
                    q.T.push_back({c, l1});
                    q.T.push_back({c, l2});
                    q.H.push_back({l1, l2});
                    q.H.push_back({l1, rnd(c)});
                    q.H.push_back({l1, rnd(c)});
                    q.H.push_back({l2, rnd(c)});
                    q.H.push_back({l2, rnd(c)});
                } else if (kind == 8 && q.n + 1 <= nmax) {
                    // a new leaf with three edges
                    int at = rnd(q.n);
                    q.T.push_back({at, q.n});
                    for (int j = 0; j < 3; j++) q.H.push_back({q.n, rnd(q.n)});
                    q.n++;
                }
            }
            long double v = value(q, tmp);
            if (v < -1e8L) continue;
            if (v >= curv || uni() < exp((double)((v - curv) / 0.01L))) {
                if (v > curv + 1e-12L) sinceGain = 0;
                cur = tmp, curv = v;
            }
            if (++sinceGain > 30000) curv = -1e9L, restarts++;
        }
        printf("mode walk, seed %u, %lld steps, at most %d points, weights a = %.10Lf, b = %.10Lf, g = %.10Lf, second picture used: %d, pairs of adjacent vertices with two neighbours each counted as places: %d\n", seed, steps, nmax, d16W[0], d16W[1], d16W[2], (int)d16Dual, (int)d16Pair);
        printf("reduced connected planar pictures evaluated (repeats possible): %lld; restarts: %lld; pictures of value above 1: %lld (different ones written: %zu)\n", evaluated, restarts, above, seenAbove.size());
        printf("largest value: %.6Lf at %s\n", best, bestPic.c_str());
        printf("largest value by number of points:");
        for (auto &q : bestByN) printf(" %d: %.5Lf,", q.first, q.second);
        printf("\nFAILURES: %lld\n", failures);
        if (out) fclose(out);
    } else if (mode == "climb") {
        unsigned seed = atoi(argv[2]);
        ll steps = atoll(argv[3]);
        int nmax = atoi(argv[4]);
        mt19937_64 rng(seed);
        auto rnd = [&](int k) { return (int)(rng() % (u64)k); };
        auto uni = [&]() { return (rng() >> 11) * (1.0 / 9007199254740992.0); };
        auto value = [&](const Pic &p) -> long double {
            Bip b;
            if (!makeBip(p, b)) return -1;
            Eval ev;
            ev.b = &b;
            return testInequality(p, b, ev.f(b.XM, b.YM));
        };
        auto fresh = [&]() {
            Pic p;
            p.n = 3 + rnd(6);
            for (int i = 1; i < p.n; i++) p.T.push_back({rnd(i), i});
            int m = 2 + rnd(2 * p.n);
            for (int j = 0; j < m; j++) {
                int a = rnd(p.n), d = rnd(p.n);
                if (a != d) p.H.push_back({a, d});
            }
            return p;
        };
        Pic cur = fresh();
        long double curv = value(cur);
        ll sinceGain = 0;
        for (ll it = 0; it < steps; it++) {
            Pic q = cur;
            int moves = 1 + rnd(2);
            for (int mv = 0; mv < moves; mv++) {
                int kind = rnd(8);
                if (kind == 0 && q.H.size() < 60) {
                    int a = rnd(q.n), d = rnd(q.n);
                    if (a != d) q.H.push_back({a, d});
                } else if (kind == 1 && !q.H.empty()) {
                    q.H.erase(q.H.begin() + rnd(q.H.size()));
                } else if (kind == 2 && !q.H.empty()) {
                    int i = rnd(q.H.size()), s = rnd(2), v = rnd(q.n);
                    if (v != q.H[i][1 - s]) q.H[i][s] = v;
                } else if (kind == 3 && q.n < nmax) {
                    q.T.push_back({rnd(q.n), q.n});
                    q.n++;
                } else if (kind == 4 && q.n < nmax && !q.T.empty()) {
                    int k = rnd(q.T.size()), bq = q.T[k][1];
                    q.T[k][1] = q.n;
                    q.T.push_back({q.n, bq});
                    q.n++;
                } else if (kind == 5 && q.n > 3) {
                    u64 xm = BIT(q.H.size()) - 1, ym = (BIT(q.T.size()) - 1) & ~BIT(rnd(q.T.size()));
                    q = subPic(q, xm, ym);
                    vector<array<int, 2>> h2;
                    for (auto &e : q.H)
                        if (e[0] != e[1]) h2.push_back(e);
                    q.H = h2;
                } else if (kind == 6 && q.n > 3) {
                    // hang a leaf at another point
                    vector<int> deg(q.n, 0);
                    for (auto &e : q.T) deg[e[0]]++, deg[e[1]]++;
                    int k = rnd(q.T.size());
                    int s = deg[q.T[k][0]] == 1 ? 0 : deg[q.T[k][1]] == 1 ? 1 : -1;
                    if (s >= 0) {
                        int v = rnd(q.n);
                        if (v != q.T[k][s]) q.T[k][1 - s] = v;
                    }
                } else if (kind == 7 && q.n + 3 <= nmax) {
                    // a cherry with its joining edge
                    int at = rnd(q.n), c = q.n, l1 = q.n + 1, l2 = q.n + 2;
                    q.n += 3;
                    q.T.push_back({at, c});
                    q.T.push_back({c, l1});
                    q.T.push_back({c, l2});
                    q.H.push_back({l1, l2});
                    q.H.push_back({l1, rnd(c)});
                    q.H.push_back({l2, rnd(c)});
                }
            }
            long double v = value(q);
            if (v < 0) continue;
            if (v >= curv || uni() < exp((double)((v - curv) / 0.03L))) {
                if (v > curv) sinceGain = 0;
                cur = q, curv = v;
            }
            if (++sinceGain > 3000) {
                cur = fresh();
                curv = value(cur);
                sinceGain = 0;
            }
        }
        printf("mode climb, seed %u, %lld steps, at most %d points\n", seed, steps, nmax);
        summary();
    }
    return failures ? 1 : 0;
}
