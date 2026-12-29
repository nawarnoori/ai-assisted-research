// The search for all reduced bipartite circle graphs of rank R with a smaller class of n vertices.
//
// The class Y is a system of n disjoint chords (chord_systems.hpp), which cut the circle into L = 2n arcs. A vertex of X is a pair of
// arcs; its neighbours are the chords of Y that separate the two arcs. For every system Y the search goes through all sets X of pairs
// such that no two pairs alternate on the circle, no neighbourhood contains another one of the same class, every vertex has at least
// two neighbours, the rank is R and X has at least n elements. So only circle graphs are produced, and no test for circle graphs is
// needed afterwards. Each X is found once for each Y; isomorphic graphs can come from different pairs (Y, X).
//
// The state of the search is a set of chosen pairs and a set of candidates. One condition that still needs a candidate is picked; one of
// its candidates is first added and then excluded. The regions of the disc are called points. A pair joins two points, and the
// rank is n + 1 minus the number of components of the graph that the chosen pairs form on the points.
//
// The proofs that no graph is lost are in README.md, section "Why the pruning rules are valid".
#pragma once
#include "graph.hpp"
#include <utility>

namespace cg {
constexpr int MAX_N = 23;                 // R = 12 gives n = 23, 46 arcs, 1035 pairs of arcs, 17 words
constexpr int MAX_WORDS = 17;
constexpr int MAX_X = 64 - 2;

// WORDS is the number of 64-bit words for a set of pairs of arcs. Report is called as report(rows, number of rows) for each set X.
template <int WORDS, class Report> class Search {
    struct alignas(WORDS >= 4 ? 32 : 8) Set { Mask w[WORDS]; };
    static bool has(const Set& s, int i) { return s.w[i >> 6] >> (i & 63) & 1; }
    static void put(Set& s, int i) { s.w[i >> 6] |= bit(i & 63); }
    static void drop(Set& s, int i) { s.w[i >> 6] &= ~bit(i & 63); }
    static int common(const Set& a, const Set& b) { int c = 0; for (int k = 0; k < WORDS; k++) c += size_of(a.w[k] & b.w[k]); return c; }
    static int size(const Set& a) { int c = 0; for (int k = 0; k < WORDS; k++) c += size_of(a.w[k]); return c; }
    static Set empty() { Set s; memset(&s, 0, sizeof s); return s; }

    // The components of the graph of chosen pairs. A component has the name of one of its points; size is 0 for all other names.
    struct Components { signed char of[MAX_N + 1], size[MAX_N + 1]; bool narrow[MAX_N + 1]; };   // narrow: some point has at most two tree edges

    const int R, N, L;
    Report& report;
    // Fixed tables for n: the pairs, for each pair the pairs that do not alternate with it, for each arc the pairs that contain it.
    std::vector<std::pair<int, int>> pairs;
    std::vector<Set> beside, at_arc;
    // Tables for the present system Y.
    int point[2 * MAX_N], degree[MAX_N + 1];
    Mask arcs_at[MAX_N + 1];
    Set through[MAX_N], usable;           // pairs that a chord separates; pairs with at least two neighbours
    std::vector<Set> condition;           // for neighbouring tree edges e, g: the usable pairs that e separates and g does not
    // Pairs that may stand next to pair x, computed when x is used for the first time.
    std::vector<Set> compatible;
    std::vector<char> known;
    std::vector<Mask> neighbours;
    Mask rows[MAX_X];
    int chosen = 0;

public:
    uint64_t nodes = 0;
    bool use_rules = true;                // false switches rules A and B off; used only in the tests
    Search(int rank, int n, Report& report) : R(rank), N(n), L(2 * n), report(report) {
        for (int i = 0; i < L; i++) for (int j = i + 1; j < L; j++) pairs.push_back({i, j});
        size_t P = pairs.size();
        beside.assign(P, empty()); at_arc.assign(L, empty());
        compatible.resize(P); known.resize(P); neighbours.resize(P); condition.resize(N * N);
        for (size_t x = 0; x < P; x++) {
            auto [a, b] = pairs[x];
            put(at_arc[a], x); put(at_arc[b], x);
            for (size_t y = 0; y < P; y++) {
                auto [c, d] = pairs[y];
                bool share = c == a || c == b || d == a || d == b;
                if (share || (a < c && c < b) == (a < d && d < b)) put(beside[x], y);
            }
        }
    }

    // All sets X for the system Y given by the list of mates.
    void run(const std::vector<int>& mate) {
        int upper[MAX_N], lower[MAX_N], from[MAX_N], to[MAX_N], open[MAX_N + 1], top = 0, points = 1, e = 0;
        memset(degree, 0, sizeof degree); memset(arcs_at, 0, sizeof arcs_at);
        open[0] = 0;
        // Arc i lies directly before end i of a chord. The chord with the ends i < j separates the arcs i+1, ..., j from the others.
        for (int i = 0; i < L; i++) {
            int p = open[top];
            point[i] = p; arcs_at[p] |= bit(i); degree[p]++;
            if (mate[i] > i) { upper[e] = p; lower[e] = points; from[e] = i + 1; to[e] = mate[i]; e++; open[++top] = points++; }
            else top--;
        }
        Set once = empty(); usable = empty();
        for (int e = 0; e < N; e++) {
            Set t = empty();
            for (int i = from[e]; i <= to[e]; i++) for (int k = 0; k < WORDS; k++) t.w[k] ^= at_arc[i].w[k];
            for (int k = 0; k < WORDS; k++) { usable.w[k] |= once.w[k] & t.w[k]; once.w[k] |= t.w[k]; }
            through[e] = t;
        }
        // It is enough to ask that N(e) is not inside N(g) for tree edges e and g with a common point (rule C in README.md).
        int conditions = 0;
        for (int e = 0; e < N; e++) for (int g = 0; g < N; g++)
            if (g != e && (upper[e] == upper[g] || upper[e] == lower[g] || lower[e] == upper[g])) {
                Set& c = condition[conditions++];
                for (int k = 0; k < WORDS; k++) c.w[k] = through[e].w[k] & ~through[g].w[k] & usable.w[k];
            }
        std::fill(known.begin(), known.end(), 0);
        Components c;
        for (int q = 0; q <= N; q++) { c.of[q] = q; c.size[q] = 1; c.narrow[q] = degree[q] <= 2; }
        short all[MAX_N * MAX_N];
        for (int i = 0; i < conditions; i++) all[i] = i;
        chosen = 0;
        go(usable, size(usable), c, 0, all, conditions);
    }

private:
    int number(int i, int j) const { if (i > j) std::swap(i, j); return i * L - i * (i + 1) / 2 + j - i - 1; }

    const Set& row_of_compatible(int x) {
        if (known[x]) return compatible[x];
        known[x] = 1;
        Mask s = 0;
        Set above, meets = empty();       // pairs whose neighbourhood contains N(x); pairs with a neighbour outside N(x)
        memset(&above, 255, sizeof above);
        for (int e = 0; e < N; e++)
            if (has(through[e], x)) { s |= bit(e); for (int k = 0; k < WORDS; k++) above.w[k] &= through[e].w[k]; }
            else for (int k = 0; k < WORDS; k++) meets.w[k] |= through[e].w[k];
        neighbours[x] = s;
        for (int k = 0; k < WORDS; k++) compatible[x].w[k] = beside[x].w[k] & ~above.w[k] & meets.w[k];
        return compatible[x];
    }

    // Rule A, used while the rank is below R: enough joins of components must be left, and X must be able to reach n elements.
    bool can_still_fit(const Components& c, int rank) const {
        int single = 0, two = 0, free_points = 0, wide_two = 0;
        for (int q = 0; q <= N; q++) {
            if (c.size[q] == 1) { if (c.narrow[q]) single++; else free_points++; }
            else if (c.size[q] == 2) { if (c.narrow[q]) two++; else wide_two++; }
        }
        int joins = std::max((single + two + 1) / 2, (2 * single + two + 2) / 3);
        return joins <= R - rank && 3 * R - 3 * (N + 1 - R - free_points) + wide_two >= N;
    }

    // Rule B, used when the rank has reached R, so that the components are final: an upper bound for the size of X.
    bool has_room(const Components& c) const {
        int most = 0, first[MAX_N + 1], last[MAX_N + 1], arcs[MAX_N + 1], sides[MAX_N + 1];
        for (int q = 0; q <= N; q++) first[q] = -1, arcs[q] = sides[q] = 0;
        for (int i = 0; i < L; i++) {
            int q = c.of[point[i]];
            if (first[q] < 0) first[q] = i; else sides[q] += has(usable, number(last[q], i));
            last[q] = i; arcs[q]++;
        }
        for (int q = 0; q <= N; q++) {
            if (c.size[q] == 2) most++;
            else if (c.size[q] > 2) most += std::min(3 * c.size[q] - 6, arcs[q] - 3 + sides[q] + (int)has(usable, number(first[q], last[q])));
        }
        return most >= N;
    }

    // Removes the pairs that join two components. For a component with the arc set A the pairs with exactly one end in A are a sum
    // modulo 2 of the sets at_arc.
    void keep_inside(Set& cand, const Components& c) const {
        Set cut[MAX_N + 1];
        for (int q = 0; q <= N; q++) if (c.size[q]) cut[q] = empty();
        for (int i = 0; i < L; i++) { Set& t = cut[c.of[point[i]]]; for (int k = 0; k < WORDS; k++) t.w[k] ^= at_arc[i].w[k]; }
        for (int q = 0; q <= N; q++) if (c.size[q]) for (int k = 0; k < WORDS; k++) cand.w[k] &= ~cut[q].w[k];
    }

    // left is the number of candidates.
    void go(Set cand, int left, const Components& c, int rank, const short* open, int opens) {
        nodes++;
        if (use_rules && opens && !(rank == R ? has_room(c) : can_still_fit(c, rank))) return;
        int count[MAX_N * MAX_N];
        for (int i = 0; i < opens; i++) if (!(count[i] = common(condition[open[i]], cand))) return;
        while (chosen + left >= N) {
            int best = 1 << 30, which = -1;
            for (int i = 0; i < opens; i++) if (count[i] < best) best = count[i], which = i;
            if (best == 0) return;
            if (which < 0) {              // all conditions hold: every compatible set of candidates may still be added
                if (rank == R && chosen >= N) report(rows, chosen);
                for (int k = 0; k < WORDS; k++)
                    while (cand.w[k]) {
                        int x = 64 * k + lowest(cand.w[k]);
                        cand.w[k] &= cand.w[k] - 1; left--;
                        take(x, cand, c, rank, open, 0);
                        if (chosen + left < N) return;
                    }
                return;
            }
            const Set& f = condition[open[which]];
            int x = 0;
            for (int k = 0; k < WORDS; k++) if (Mask m = f.w[k] & cand.w[k]) { x = 64 * k + lowest(m); break; }
            drop(cand, x); left--;
            take(x, cand, c, rank, open, opens);           // first all sets with x, then the loop goes on without x
            for (int i = 0; i < opens; i++) count[i] -= has(condition[open[i]], x);
        }
    }

    void take(int x, const Set& cand, const Components& c, int rank, const short* open, int opens) {
        int u = c.of[point[pairs[x].first]], v = c.of[point[pairs[x].second]];
        if (u != v && rank == R) return;
        const Set& ok = row_of_compatible(x);
        Set next;
        for (int k = 0; k < WORDS; k++) next.w[k] = cand.w[k] & ok.w[k];
        int left = size(next);
        if (chosen + 1 + left < N) return;
        short rest[MAX_N * MAX_N];
        int rests = 0;
        for (int i = 0; i < opens; i++) { rest[rests] = open[i]; rests += !has(condition[open[i]], x); }
        rows[chosen++] = neighbours[x];
        if (u == v) go(next, left, c, rank, rest, rests);
        else {
            Components d = c;
            for (int q = 0; q <= N; q++) if (d.of[q] == v) d.of[q] = u;
            d.size[u] += d.size[v]; d.size[v] = 0; d.narrow[u] |= d.narrow[v];
            if (rank + 1 == R) { keep_inside(next, d); left = size(next); }
            if (chosen + left >= N) go(next, left, d, rank + 1, rest, rests);
        }
        chosen--;
    }
};

// Calls job(search) with a Search object of the right width.
template <int WORDS = 1, class Report, class Job> void with_search(int rank, int n, Report& report, Job&& job) {
    if constexpr (WORDS <= MAX_WORDS) {
        if ((n * (2 * n - 1) + 63) / 64 <= WORDS) { Search<WORDS, Report> s(rank, n, report); job(s); }
        else with_search<WORDS + 1>(rank, n, report, job);
    } else { fputs("the smaller class may have at most 23 vertices\n", stderr); exit(2); }
}
}  // namespace cg
