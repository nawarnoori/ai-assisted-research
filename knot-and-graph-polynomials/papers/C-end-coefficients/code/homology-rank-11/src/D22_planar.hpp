// Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
// Build and run: see D22_run.sh and README.md of the folder code.
// Is a simple graph with at most 32 points planar? Left-right test (de Fraysseix and Rosenstiehl, in the form of Brandes), only the decision.
// a[v] is the set of neighbours of v; the points are 0..n-1. Compared with Boost's test by D22_planar_test.cpp.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstring>
namespace d22 {
struct LeftRight { typedef uint32_t W; int n, edges; const W* a; W open[32]; signed char height[32]; short parent[32];
    signed char from[96], to[96]; short low[96], low2[96], nest[96], ref[96], lowedge[96], order[32][32]; int outs[32], bottom[96];
    struct Interval { short lo, hi; bool empty() const { return lo < 0 && hi < 0; } }; struct Pair { Interval l, r; } S[200]; int top;
    void dfs1(int v) { int e = parent[v];
        for (W q; (q = open[v]);) { int w = __builtin_ctz(q); open[v] &= ~(W(1) << w); open[w] &= ~(W(1) << v); int x = edges++; from[x] = v; to[x] = w; low[x] = low2[x] = height[v];
            if (height[w] < 0) { parent[w] = x; height[w] = height[v] + 1; dfs1(w); } else low[x] = height[w];
            nest[x] = 2 * low[x] + (low2[x] < height[v]); order[v][outs[v]++] = x;
            if (e >= 0) { if (low[x] < low[e]) { low2[e] = std::min(low[e], low2[x]); low[e] = low[x]; } else if (low[x] > low[e]) low2[e] = std::min(low2[e], low[x]); else low2[e] = std::min(low2[e], low2[x]); } } }
    bool conflict(const Interval& i, int b) const { return !i.empty() && low[i.hi] > low[b]; }
    int lowest(const Pair& p) const { return p.l.empty() ? low[p.r.lo] : p.r.empty() ? low[p.l.lo] : std::min(low[p.l.lo], low[p.r.lo]); }
    void link(int x, int y) { if (x >= 0) ref[x] = y; }
    bool constrain(int x, int e) { Pair P{{-1, -1}, {-1, -1}};
        do { Pair Q = S[--top]; if (!Q.l.empty()) std::swap(Q.l, Q.r); if (!Q.l.empty()) return false;
            if (low[Q.r.lo] > low[e]) { if (P.r.empty()) P.r = Q.r; else link(P.r.lo, Q.r.hi); P.r.lo = Q.r.lo; } else link(Q.r.lo, lowedge[e]); } while (top != bottom[x]);
        while (top && (conflict(S[top - 1].l, x) || conflict(S[top - 1].r, x))) { Pair Q = S[--top]; if (conflict(Q.r, x)) std::swap(Q.l, Q.r); if (conflict(Q.r, x)) return false;
            link(P.r.lo, Q.r.hi); if (Q.r.lo >= 0) P.r.lo = Q.r.lo; if (P.l.empty()) P.l = Q.l; else link(P.l.lo, Q.l.hi); P.l.lo = Q.l.lo; }
        if (!P.l.empty() || !P.r.empty()) S[top++] = P; return true; }
    void remove(int e) { int u = from[e]; while (top && lowest(S[top - 1]) == height[u]) top--;
        if (top) { Pair& P = S[top - 1]; while (P.l.hi >= 0 && to[P.l.hi] == u) P.l.hi = ref[P.l.hi]; if (P.l.hi < 0 && P.l.lo >= 0) { ref[P.l.lo] = P.r.lo; P.l.lo = -1; }
            while (P.r.hi >= 0 && to[P.r.hi] == u) P.r.hi = ref[P.r.hi]; if (P.r.hi < 0 && P.r.lo >= 0) { ref[P.r.lo] = P.l.lo; P.r.lo = -1; } }
        if (low[e] < height[u]) { int hl = S[top - 1].l.hi, hr = S[top - 1].r.hi; ref[e] = hl >= 0 && (hr < 0 || low[hl] > low[hr]) ? hl : hr; } }
    bool dfs2(int v) { int e = parent[v]; for (int i = 0; i < outs[v]; i++) { int x = order[v][i], w = to[x]; bottom[x] = top;
            if (parent[w] == x) { if (!dfs2(w)) return false; } else { lowedge[x] = x; S[top++] = Pair{{-1, -1}, {(short)x, (short)x}}; }
            if (low[x] < height[v]) { if (i == 0) lowedge[e] = lowedge[x]; else if (!constrain(x, e)) return false; } }
        if (e >= 0) remove(e); return true; }
    bool planar(int points, const W* adjacent) { n = points; a = adjacent; edges = 0; int m = 0; for (int v = 0; v < n; v++) { open[v] = a[v]; height[v] = -1; parent[v] = -1; outs[v] = 0; m += __builtin_popcount(a[v]); } m /= 2;
        if (n >= 3 && m > 3 * n - 6) return false; memset(ref, 255, sizeof ref); memset(lowedge, 255, sizeof lowedge);
        for (int v = 0; v < n; v++) if (height[v] < 0) { height[v] = 0; dfs1(v); }
        for (int v = 0; v < n; v++) for (int i = 1; i < outs[v]; i++) { short x = order[v][i]; int j = i; while (j && nest[order[v][j - 1]] > nest[x]) order[v][j] = order[v][j - 1], j--; order[v][j] = x; }
        for (int v = 0; v < n; v++) if (height[v] == 0) { top = 0; if (!dfs2(v)) return false; } return true; } };
}
