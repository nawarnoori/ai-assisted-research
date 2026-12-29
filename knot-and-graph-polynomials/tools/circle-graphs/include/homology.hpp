// The reduced homology of the independence complex Ind(G): its simplices are the non-empty independent sets of G.
// b is the total rank of this homology. The alternating sum of the Betti numbers is plus or minus f, so |f| <= b.
//
//   betti_bound   an upper bound for b over every field, very fast
//   FastHomology  Betti numbers by deleting vertices, with two certificates: `free` (homology free over the integers, ranks exact)
//                 and `wedge` (Ind(G) is contractible or a wedge of spheres)
//   ExactHomology integral homology with torsion from a matching of independent sets; it needs no certificate
//
// In all three, degree k-1 is stored at the position k, so position 0 belongs to the complex of the empty graph.
#pragma once
#include "graph.hpp"
#include <map>
#include <unordered_map>

namespace cg {
// Used below: the cofibre sequence Ind(G - N[v]) -> Ind(G - v) -> Ind(G) gives b(G) <= b(G - v) + b(G - N[v]). An isolated vertex makes
// Ind(G) contractible, a vertex with the single neighbour u gives the suspension of Ind(G - N[u]), and v may be deleted if some other
// vertex w that is not adjacent to v has N(w) inside N(v).
//
// If betti_bound equals |f|, then b = |f| over every field, and the homology is free over the integers.
inline int betti_bound(const Mask* adjacent, Mask left) {
    for (;;) {
        if (!left) return 1;
        int least = 99, x = 0;
        bool again = false;
        for (Mask m = left; m; m &= m - 1) {
            int w = lowest(m);
            Mask near = adjacent[w] & left;
            if (!near) return 0;
            if (!(near & (near - 1))) { left &= ~(near | adjacent[lowest(near)]); again = true; break; }
            Mask over = left & ~adjacent[w] & ~bit(w);
            for (Mask t = near; t && over; t &= t - 1) over &= adjacent[lowest(t)];
            if (over) { left &= ~over; again = true; break; }
            if (size_of(near) < least) least = size_of(near), x = w;
        }
        if (again) continue;
        int v = -1, most = -1;                 // the neighbour of x with the largest degree
        for (Mask t = adjacent[x] & left; t; t &= t - 1) {
            int k = size_of(adjacent[lowest(t)] & left);
            if (k > most) most = k, v = lowest(t);
        }
        Mask rest = left & ~bit(v);
        return betti_bound(adjacent, rest) + betti_bound(adjacent, rest & ~adjacent[v]);
    }
}

constexpr int DEGREES = 24;
struct Betti {
    uint16_t at[DEGREES];
    bool free, wedge;
    int total() const { int s = 0; for (int x : at) s += x; return s; }
    int alternating() const { int s = 0; for (int k = 0; k < DEGREES; k++) s += k & 1 ? -at[k] : at[k]; return abs(s); }
    int degrees() const { int s = 0; for (int x : at) s += x != 0; return s; }
    int low() const { for (int k = 0; k < DEGREES; k++) if (at[k]) return k; return 1000; }
    int high() const { for (int k = DEGREES; k-- > 0;) if (at[k]) return k; return -1000; }
    const char* certificate() const { return wedge ? "wedge" : free ? "free" : "open"; }
    std::string text() const {
        std::string s;
        for (int k = 0; k < DEGREES; k++) if (at[k]) s += std::to_string(k - 1) + ":" + std::to_string(at[k]) + ",";
        return s.empty() ? "0" : s;
    }
};

// Method and certificates of the project's programs D9, D11 and betti9. Without the certificate `free` the total is only an upper bound for b.
class FastHomology {
    struct Slot { Mask key; uint32_t stamp; Betti value; };
    const Mask* adjacent = nullptr;
    std::vector<Slot> table;                  // results for vertex sets of the present graph; old entries have an old stamp
    uint32_t stamp = 0;
    size_t used = 0;

    // A number that does not fit ends the program, so that no result can be wrong without notice.
    [[noreturn]] static void stop(const char* why) { fprintf(stderr, "%s\n", why); exit(9); }
    static uint16_t fit(long x) { if (x > 65535) stop("a Betti number is too large"); return uint16_t(x); }
    static Betti zero() { Betti r; memset(r.at, 0, sizeof r.at); r.free = r.wedge = true; return r; }

    Slot* find(Mask key) {
        size_t mask = table.size() - 1, h = key * 0x9e3779b97f4a7c15ull, i = (h ^ h >> 29) & mask;
        while (table[i].stamp == stamp && table[i].key != key) i = (i + 1) & mask;
        return &table[i];
    }
    void store(Mask key, const Betti& value) {
        if (2 * ++used > table.size()) {
            std::vector<Slot> old(2 * table.size());
            for (auto& s : old) s.stamp = 0;
            old.swap(table);
            for (auto& s : old) if (s.stamp == stamp) *find(s.key) = s;
        }
        *find(key) = {key, stamp, value};
    }

    // Uses the three equalities of homotopy types above as long as possible.
    Betti simplify(Mask left) {
        int up = 0;
        for (bool again = true; again && left;) {
            again = false;
            for (Mask m = left; m; m &= m - 1) {
                int w = lowest(m);
                Mask near = adjacent[w] & left;
                if (!near) return zero();
                if (!(near & (near - 1))) { left &= ~(near | adjacent[lowest(near)]); up++; again = true; break; }
                Mask over = left & ~adjacent[w] & ~bit(w);
                for (Mask t = near; t && over; t &= t - 1) over &= adjacent[lowest(t)];
                if (over) { left &= ~over; again = true; break; }   // w stays, so all of them may go at once
            }
        }
        Betti r;
        if (left) r = split(left); else { r = zero(); r.at[0] = 1; }
        if (up) {
            if (r.high() + up >= DEGREES) stop("a degree is too large");
            memmove(r.at + up, r.at, sizeof(uint16_t) * (DEGREES - up));
            memset(r.at, 0, sizeof(uint16_t) * up);
        }
        return r;
    }

    Betti split(Mask left) {
        if (Slot* s = find(left); s->stamp == stamp) return s->value;
        Mask part = left & -left;
        for (Mask fresh = part; fresh;) {
            Mask near = 0;
            for (; fresh; fresh &= fresh - 1) near |= adjacent[lowest(fresh)] & left;
            fresh = near & ~part; part |= near;
        }
        Betti r;
        if (part != left) {                    // Ind of a disjoint union is the join of the two complexes
            Betti a = simplify(part), b = simplify(left & ~part);
            r = zero(); r.free = a.free && b.free; r.wedge = a.wedge && b.wedge;
            for (int i = 0; i < DEGREES; i++) if (a.at[i])
                for (int j = 0; j < DEGREES; j++) if (b.at[j]) {
                    if (i + j >= DEGREES) stop("a degree is too large");
                    r.at[i + j] = fit(r.at[i + j] + long(a.at[i]) * b.at[j]);
                }
            store(left, r);
            return r;
        }
        // Vertices are tried until one gives the certificate `wedge`: first the neighbours of a vertex of smallest degree, then the others.
        int least = 99, x = 0;
        for (Mask m = left; m; m &= m - 1) { int k = size_of(adjacent[lowest(m)] & left); if (k < least) least = k, x = lowest(m); }
        Mask first = adjacent[x] & left;
        bool have = false; int best = 0;
        for (int pass = 0; pass < 2; pass++)
            for (Mask m = pass ? left & ~first : first; m; m &= m - 1) {
                int v = lowest(m);
                Betti p = simplify(left & ~bit(v)), q = simplify(left & ~bit(v) & ~adjacent[v]), t = p;
                bool meet = false;
                if (q.at[DEGREES - 1]) stop("a degree is too large");
                for (int k = 0; k + 1 < DEGREES; k++) if (q.at[k]) { t.at[k + 1] = fit(long(t.at[k + 1]) + q.at[k]); meet |= p.at[k] != 0; }
                // If no degree occurs in both parts, the connecting maps are zero. Then the ranks add up. If moreover all spheres of
                // Ind(G - N[v]) have a smaller dimension than those of Ind(G - v), the inclusion is homotopic to a constant map and Ind(G)
                // is a wedge. Free homology in at most two neighbouring degrees also gives a wedge.
                t.free = p.free && q.free && !meet;
                t.wedge = t.free && ((p.wedge && q.wedge && q.high() < p.low()) || t.high() - t.low() <= 1);
                int score = 4 * t.total() + (t.free ? 0 : 2) + (t.wedge ? 0 : 1);
                if (!have || score < best) r = t, best = score, have = true;
                if (r.wedge) { store(left, r); return r; }
            }
        store(left, r);
        return r;
    }

public:
    FastHomology() : table(1 << 12) { for (auto& s : table) s.stamp = 0; }
    Betti of(const Adjacency& g) {
        adjacent = g.of;
        if (!++stamp) { for (auto& s : table) s.stamp = 0; stamp = 1; }
        used = 0;
        return simplify(g.all());
    }
};

// Method of the project's program D17. A decision tree matches independent sets in pairs that differ in one vertex. The sets that
// stay without a partner span a chain complex with the same homology. Its boundary matrices are computed over the integers by following the matching,
// and their diagonal form gives ranks and torsion.
class ExactHomology {
public:
    struct Result {
        std::vector<int> rank;                 // rank[k] belongs to degree k-1
        std::vector<std::pair<int, long>> torsion;   // degree and order of each cyclic summand of the diagonal form
        int total() const { int s = 0; for (int x : rank) s += x; return s; }
        int alternating() const { int s = 0; for (size_t k = 0; k < rank.size(); k++) s += k & 1 ? -rank[k] : rank[k]; return abs(s); }
        std::string text() const {
            std::string s;
            for (size_t k = 0; k < rank.size(); k++) if (rank[k]) s += std::to_string((int)k - 1) + ":" + std::to_string(rank[k]) + ",";
            for (auto [d, t] : torsion) s += std::to_string(d) + ":Z/" + std::to_string(t) + ",";
            return s.empty() ? "0" : s;
        }
    };
    Result of(const Adjacency& g) {
        adjacent = g.of; everything = g.all();
        tree.clear(); paths.clear(); index.clear();
        std::vector<std::vector<Mask>> cells(TOP);
        collect(everything, 0, cells);
        for (auto& l : cells) for (size_t i = 0; i < l.size(); i++) index[l[i]] = i;
        std::vector<int> r(TOP + 1, 0);
        Result h;
        Matrix before;
        for (int d = 1; d < TOP; d++) {
            Matrix M;
            if (cells[d].size() && cells[d - 1].size()) {
                M.assign(cells[d].size(), std::vector<long>(cells[d - 1].size(), 0));
                for (size_t i = 0; i < cells[d].size(); i++)
                    for (Mask q = cells[d][i]; q; q &= q - 1) {
                        int v = lowest(q);
                        for (auto& [j, y] : follow(cells[d][i] & ~bit(v))) M[i][j] += sign(cells[d][i], v) * y;
                    }
                if (before.size())
                    for (auto& row : M) for (size_t j = 0; j < before[0].size(); j++) {
                        long s = 0;
                        for (size_t k = 0; k < row.size(); k++) s += row[k] * before[k][j];
                        if (s) { fputs("the square of the boundary is not zero\n", stderr); exit(9); }
                    }
                std::vector<long> t;
                r[d] = diagonal(M, t);
                for (long x : t) h.torsion.push_back({d - 2, x});
            }
            before = M;
        }
        for (int d = 0; d < TOP; d++) h.rank.push_back((int)cells[d].size() - r[d] - r[d + 1]);
        return h;
    }

private:
    static constexpr int TOP = 40;             // independent sets of the decision tree without partner have fewer elements
    typedef std::vector<std::pair<int, long>> Chain;
    typedef std::vector<std::vector<long>> Matrix;
    // Kinds: DONE no vertex is left; FREE p is isolated; END p has the single neighbour v; SPLIT decide whether v is in the set.
    enum Kind : char { DONE, FREE, END, SPLIT };
    struct Node { Kind kind; signed char p, v; int count; };   // count: number of sets without partner below this node
    const Mask* adjacent = nullptr;
    Mask everything = 0;
    std::unordered_map<Mask, Node> tree;
    std::unordered_map<Mask, Chain> paths;
    std::unordered_map<Mask, int> index;

    int without(Mask left, int v) { return node(left & ~bit(v)).count; }
    int with(Mask left, int v) { return node(left & ~bit(v) & ~adjacent[v]).count; }
    Node node(Mask left) {
        auto it = tree.find(left);
        if (it != tree.end()) return it->second;
        Node n{DONE, -1, -1, 1};
        int least = 99, x = 0;
        for (Mask m = left; m; m &= m - 1) { int p = lowest(m), d = size_of(adjacent[p] & left); if (d < least) least = d, x = p; }
        if (left) {
            if (least == 0) n = {FREE, (signed char)x, -1, 0};
            else if (least == 1) { int v = lowest(adjacent[x] & left); n = {END, (signed char)x, (signed char)v, with(left, v)}; }
            else {
                int over = -1;
                for (Mask m = left; m && over < 0; m &= m - 1) {
                    int w = lowest(m); Mask d = left & ~adjacent[w] & ~bit(w);
                    for (Mask t = adjacent[w] & left; t && d; t &= t - 1) d &= adjacent[lowest(t)];
                    if (d) over = lowest(d);
                }
                if (over >= 0) n = {SPLIT, -1, (signed char)over, without(left, over) + with(left, over)};
                else {
                    n.count = 1 << 30;
                    for (Mask t = adjacent[x] & left; t; t &= t - 1) {
                        int v = lowest(t), c = without(left, v) + with(left, v);
                        if (c < n.count) n = {SPLIT, -1, (signed char)v, c};
                    }
                }
            }
        }
        return tree[left] = n;
    }
    // The vertex by which the independent set s differs from its partner, or -1.
    int partner(Mask s) {
        for (Mask left = everything;;) {
            Node n = node(left);
            if (n.kind == DONE) return -1;
            if (n.kind == FREE) return n.p;
            bool in = s >> n.v & 1;
            if (n.kind == END && !in) return n.p;
            left &= ~bit(n.v);
            if (in) left &= ~adjacent[n.v];
        }
    }
    void collect(Mask left, Mask s, std::vector<std::vector<Mask>>& out) {
        Node n = node(left);
        if (n.kind == DONE) { if (size_of(s) >= TOP) { fputs("a degree is too large\n", stderr); exit(9); } out[size_of(s)].push_back(s); return; }
        if (!n.count) return;
        if (n.kind == SPLIT) collect(left & ~bit(n.v), s, out);
        collect(left & ~adjacent[n.v] & ~bit(n.v), s | bit(n.v), out);
    }
    static long sign(Mask s, int v) { return size_of(s & (bit(v) - 1)) & 1 ? -1 : 1; }   // of the face s - v in the boundary of s
    static long checked(__int128 x) { if (x > INT64_MAX || x < INT64_MIN) { fputs("a number is too large\n", stderr); exit(9); } return (long)x; }
    const Chain& follow(Mask s) {
        auto it = paths.find(s);
        if (it != paths.end()) return it->second;
        int p = partner(s);
        Chain r;
        if (p < 0) r = {{index.at(s), 1}};
        else if (!(s >> p & 1)) {
            Mask bigger = s | bit(p);
            long e = sign(bigger, p);
            std::map<int, long> sum;
            for (Mask q = s; q; q &= q - 1) {
                int v = lowest(q);
                for (auto [i, y] : follow(bigger & ~bit(v))) if (!(sum[i] = checked(sum[i] - __int128(e * sign(bigger, v)) * y))) sum.erase(i);
            }
            r.assign(sum.begin(), sum.end());
        }
        return paths[s] = r;
    }
    // Diagonal form over the integers. The entries need not divide each other, so torsion is listed up to regrouping.
    static int diagonal(Matrix M, std::vector<long>& torsion) {
        int rows = M.size(), cols = rows ? M[0].size() : 0, at = 0;
        while (at < rows && at < cols) {
            int bi = -1, bj = -1; long small = 0;
            for (int i = at; i < rows; i++) for (int j = at; j < cols; j++) if (M[i][j] && (!small || labs(M[i][j]) < small)) small = labs(M[i][j]), bi = i, bj = j;
            if (!small) break;
            std::swap(M[at], M[bi]);
            for (auto& r : M) std::swap(r[at], r[bj]);
            bool clean = true; long p = M[at][at];
            for (int i = at + 1; i < rows; i++) {
                if (long q = M[i][at] / p) for (int j = at; j < cols; j++) M[i][j] = checked(M[i][j] - __int128(q) * M[at][j]);
                clean &= !M[i][at];
            }
            if (!clean) continue;
            for (int j = at + 1; j < cols; j++) {
                if (long q = M[at][j] / p) for (int i = at; i < rows; i++) M[i][j] = checked(M[i][j] - __int128(q) * M[i][at]);
                clean &= !M[at][j];
            }
            if (clean) { if (small > 1) torsion.push_back(small); at++; }
        }
        return at;
    }
};
}  // namespace cg
