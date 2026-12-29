// The cases of the proof that |f| <= a^rank * b^|X| * g^|Y| for every picture, checked on given pictures.
//
// A picture is a tree T (its edges are the class Y) with a graph H on the points of T (its edges are the class X); x is adjacent to y
// when y lies on the tree path between the ends of x. The proof splits f into terms in the cases S1, S2, I1 to I4. For every reduced
// connected picture, every cluster of leaves and every vertex x that the proof allows, this code decides which case applies from the
// wording of the proof and checks (1) that f is the stated sum of terms, (2) that every term loses at least the stated rank and
// number of vertices of X and Y, (3) that every term is again a picture with fewer vertices. It also tests the inequality itself.
//
// This is a copy of the referee's program D13_cases.cpp without its generators of pictures. It has its own rank and its own three
// computations of f and shares no code with graph.hpp. It belongs to one proof and is not a general tool.
#pragma once
#include <bits/stdc++.h>

namespace two_step_cases {
using namespace std;
typedef unsigned long long u64;
typedef long long ll;
static inline int pc(u64 x) { return __builtin_popcountll(x); }
static inline int lo(u64 x) { return __builtin_ctzll(x); }
#define BIT(i) (1ULL << (i))

static const long double Wt = 25.0L / 42.0L, Wb = 25.0L / 21.0L, Wg = 1.043L;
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

// ---------------------------------------------------------------------------------------------------------------
// statistics
static map<string, ll> casesSeen;
static map<string, array<int, 3>> minLoss;   // smallest losses seen for each term of each case
static map<string, array<int, 3>> claimLoss;
static ll nChecked = 0, nInstances = 0, nTerms = 0, nPicturesTested = 0, nSecond = 0, nThird = 0, nSingleEdge = 0;
static long double bestRatio = 0;
static string bestRatioPic;
static long double bestRatioByRank[64];
static string bestPicByRank[64];
static ll failures = 0;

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
    if (ratio > 1 - 1e-9L && b.nx + b.ny > 0) fail(p, "inequality of Theorem A violated or too close to call, ratio " + to_string((double)ratio));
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
        for (auto &t : ts) {
            ll v = F(t.s);
            sum += t.sign * v;
            int li = rG - rankOf(b, t.s.x, t.s.y), lj = b.nx - pc(t.s.x), lk = b.ny - pc(t.s.y);
            string key = cs + " / " + t.name;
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
        casesSeen[cs]++;
    }

    // ---- the cases; all vertex names as in the proof ----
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
        int d1 = pc(b.row[u1]), d2 = pc(b.row[u2]);
        if (d1 == 2 || d2 == 2) {
            if (d1 != 2) return 0;   // the other naming does it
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
        if (k1 >= 3 && k2 == 2) {
            // A remark that the proof does not use: the formula of I3 needs only k1 >= 3 in the naming used,
            // so case I4 is needed only when k1 = k2 = 2. the proof treats this configuration under I4 (below).
            Sub Bt = rmNx(rmx(full(), u1), x);
            verify("remark: I3 formula when k1 >= 3, k2 = 2", {{+1, RP1, 2, 3, 5, "R-P1"}, {-1, Bt, 1, 2, 2, "G-u1-N[x]"}});
        }
        if (k1 >= 3 && k2 >= 3) {
            Sub Bt = rmNx(rmx(full(), u1), x);
            verify("I3", {{+1, RP1, 2, 3, 5, "R-P1"}, {-1, Bt, 1, 2, 2, "G-u1-N[x]"}});
            return 1;
        }
        if (k2 != 2) return 0;   // the other naming has k2 = 2
        int y = lo(P2 & ~BIT(w));
        int dw = pc(b.col[w] & R.x), dy = pc(b.col[y] & R.x);
        if (dy < 1) {
            fail(p, "I4: d_y = 0");
            return 1;
        }
        if (dw == 0) {
            if (fR != 0) fail(p, "I4.0: f(R) is not 0");
            verify("I4.0", {{+1, RP1, 2, 3, 4, "R-P1"}, {+1, RP2, 2, 3, 4, "R-P2"}});
            return 1;
        }
        Sub RNw = rmNy(R, w), RwNy = rmNy(rmy(R, w), y), RNy = rmNy(R, y), RyNw = rmNy(rmy(R, y), w);
        if (fG != fRP1 + F(RNw) + F(RwNy)) fail(p, "I4: formula (i) fails");
        if (fG != fRP1 + F(RNy) + F(RyNw)) fail(p, "I4: formula (ii) fails");
        // the general losses stated before the sub-cases
        auto lossOK = [&](Sub s, int i, int j, int k) { return rG - rankOf(b, s.x, s.y) >= i && b.nx - pc(s.x) >= j && b.ny - pc(s.y) >= k; };
        if (!lossOK(RNw, 3, 3 + dw, 3) || !lossOK(RwNy, 3, 3 + dy, 4) || !lossOK(RNy, 3, 3 + dy, 3) || !lossOK(RyNw, 3, 3 + dw, 4)) fail(p, "I4: a general loss fails");
        // the shorter proof of the paper: one formula for all of I4 with d_w >= 1, no second step
        verify("shorter proof: I4 with one formula", {{+1, RP1, 2, 3, 4, "R-P1"}, {+1, RNw, 3, 4, 3, "R-N[w]"}, {+1, RwNy, 3, 4, 4, "R-w-N[y]"}});
        if (dy == 1) {
            int z = lo(b.col[y] & R.x);
            if (b.row[z] >> w & 1) {
                fail(p, "I4.a: z is adjacent to w");
                return 1;
            }
            if (!(RNw.y >> y & 1) || (b.col[y] & RNw.x) != BIT(z)) {
                fail(p, "I4.a: y does not have the single neighbour z in R-N[w]");
                return 1;
            }
            Sub Bt = rmNx(RNw, z);
            verify("I4.a", {{+1, RP1, 2, 3, 4, "R-P1"}, {-1, Bt, 4, 5, 5, "R-N[w]-N[z]"}, {+1, RwNy, 3, 4, 4, "R-w-N[y]"}});
            return 1;
        }
        if (dw == 1) {
            int z = lo(b.col[w] & R.x);
            if (b.row[z] >> y & 1) {
                if (F(RNy) != 0) fail(p, "I4.b: the term that should vanish does not");
                verify("I4.b (second term vanishes)", {{+1, RP1, 2, 3, 4, "R-P1"}, {+1, RyNw, 3, 4, 4, "R-y-N[w]"}});
                return 1;
            }
            if (!(RNy.y >> w & 1) || (b.col[w] & RNy.x) != BIT(z)) {
                fail(p, "I4.b: w does not have the single neighbour z in R-N[y]");
                return 1;
            }
            Sub Bt = rmNx(RNy, z);
            verify("I4.b", {{+1, RP1, 2, 3, 4, "R-P1"}, {-1, Bt, 4, 6, 5, "R-N[y]-N[z]"}, {+1, RyNw, 3, 4, 4, "R-y-N[w]"}});
            return 1;
        }
        verify("I4.c", {{+1, RP1, 2, 3, 4, "R-P1"}, {+1, RNw, 3, 5, 3, "R-N[w]"}, {+1, RwNy, 3, 5, 4, "R-w-N[y]"}});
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
        if (cross && b.ny <= 12 && fD(b, b.XM, b.YM) != fG) fail(p, "the two evaluators of f disagree on the picture");
        if (cross && b.nx + b.ny <= 16) {
            nThird++;
            if (fDef(b, b.XM, b.YM) != fG) fail(p, "f from the definition disagrees");
        }
        testInequality(p, b, fG);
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
        // size bound |Y| <= 2 rank - 1 for reduced pictures (used by the proof for Theorem B)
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
            }
        }
        if (!clusters) fail(p, "no cluster of leaves exists");
    }
};

// ---------------------------------------------------------------------------------------------------------------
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
        Checker ch(q);
        ch.run(cross);
    }
}

static void summary() {
    printf("reduced connected pictures checked: %lld; instances (picture, cluster, x in B): %lld; terms checked: %lld\n", nChecked, nInstances, nTerms);
    printf("pictures on which the inequality was tested: %lld; second evaluator used %lld times, definition used %lld times; single edges skipped: %lld\n", nPicturesTested, nSecond, nThird, nSingleEdge);
    printf("cases (number of times checked):\n");
    for (auto &c : casesSeen) printf("   %-30s %lld\n", c.first.c_str(), c.second);
    printf("smallest losses seen, as (rank; X; Y), against the claimed losses:\n");
    for (auto &c : minLoss) {
        auto &q = claimLoss[c.first];
        printf("   %-48s claimed (%d;%d;%d)  smallest seen (%d;%d;%d)\n", c.first.c_str(), q[0], q[1], q[2], c.second[0], c.second[1], c.second[2]);
    }
    printf("largest |f|/bound over non-empty pictures: %.6Lf at %s\n", bestRatio, bestRatioPic.c_str());
    printf("largest |f|/bound by rank:\n");
    for (int r = 0; r < 64; r++)
        if (bestRatioByRank[r] > 0) printf("   rank %2d: %.6Lf at %s\n", r, bestRatioByRank[r], bestPicByRank[r].c_str());
    printf("FAILURES: %lld\n", failures);
}

}  // namespace two_step_cases
