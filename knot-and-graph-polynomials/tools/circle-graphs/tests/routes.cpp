// routes: tests that compute the same thing in two or three independent ways. Built and run by tests/run.sh.
// Every line that is printed names a check; the status is 1 if one of them fails.
#include "../include/canonical.hpp"
#include "../include/chord_systems.hpp"
#include "../include/homology.hpp"
#include "../include/picture.hpp"
#include "../include/search.hpp"
#include <map>
#include <random>
#include <set>
using namespace cg;

static int failures = 0;
static void check(const std::string& what, bool good) { printf("%s  %s\n", good ? "ok    " : "FAILED", what.c_str()); failures += !good; }

// Number of graphs and largest |f| for each size of X.
typedef std::map<std::pair<int, int>, std::pair<uint64_t, long>> Table;
static Table table(int R, bool filter, bool rules) {
    Table t;
    for (int n = R; n < 2 * R; n++) {
        ChordSystems s(n, R, filter);
        auto report = [&](const Mask* rows, int m) { Adjacency a(n, rows, m); auto& x = t[{n, m}]; x.first++; x.second = std::max(x.second, labs(alternating_count(a.of, a.all()))); };
        with_search(R, n, report, [&](auto& search) { search.use_rules = rules; for (size_t i = 0; i < s.count(); i++) search.run(s.system(i)); });
    }
    return t;
}

int main() {
    std::mt19937_64 random(20261225);
    // Zigzag pictures: rank m-1 and |f| = F_m.
    bool f = true, second = true, rank = true, betti = true;
    for (int m = 4; m <= 17; m++) {
        Picture p = zigzag(m); Bipartite g = to_graph(p);
        f &= labs(alternating_count(g)) == fibonacci(m);
        if (g.ny <= 20) second &= alternating_count_by_subsets(g) == alternating_count(g);
        rank &= rank_of(g) == m - 1 && rank_of(p) == m - 1;
        if (m <= 13) betti &= FastHomology().of(Adjacency(g)).total() == fibonacci(m);
    }
    check("zigzag pictures with 4 to 17 leaves: |f| is a Fibonacci number", f);
    check("zigzag pictures: the sum over subsets of Y gives the same f", second);
    check("zigzag pictures: rank by elimination = points minus components of H = leaves minus 1", rank);
    check("zigzag pictures with at most 13 leaves: b = |f|", betti);

    // Random pictures, most of them neither reduced nor planar.
    bool same_f = true, same_rank = true, reduction = true, canonical = true, homology = true, bound = true, certified = true; int torsion = 0;
    for (int k = 0; k < 3000; k++) {
        Picture p; p.points = 4 + random() % 9;
        for (int v = 1; v < p.points; v++) p.tree.push_back({int(random() % v), v});
        for (int e = p.points + random() % p.points; e; e--) { int a = random() % p.points, b = random() % p.points; if (a != b) p.chords.push_back({a, b}); }
        Bipartite g = to_graph(p), t; t.ny = g.nx(); t.rows = g.columns();      // t: the same graph with X and Y exchanged
        Adjacency a(g);
        long x = alternating_count(g);
        same_f &= x == alternating_count_by_subsets(g);
        same_rank &= rank_of(g) == rank_of(p) && rank_of(t) == rank_of(g);
        Reduction r = reduce(g);
        reduction &= x == (r.zero ? 0 : (r.suspensions & 1 ? -1 : 1) * alternating_count(r.graph)) && (r.zero || !r.graph.nx() || is_reduced(r.graph));
        Bipartite q; std::vector<int> move(g.ny); std::iota(move.begin(), move.end(), 0); std::shuffle(move.begin(), move.end(), random);
        q.ny = g.ny; for (Mask row : g.rows) { Mask z = 0; for (; row; row &= row - 1) z |= bit(move[lowest(row)]); q.rows.push_back(z); }
        std::shuffle(q.rows.begin(), q.rows.end(), random);
        canonical &= canonical_key(a) == canonical_key(Adjacency(q)) && canonical_key(a) == canonical_key(Adjacency(t));
        if (k % 3 == 0) {
            Betti h = FastHomology().of(a); auto e = ExactHomology().of(a);
            homology &= e.alternating() == labs(x) && h.alternating() == labs(x);
            certified &= !h.free || (h.total() == e.total() && e.torsion.empty() && h.text() == e.text());
            bound &= betti_bound(a.of, a.all()) >= e.total() && h.total() >= e.total();
            torsion += !e.torsion.empty();
        }
    }
    check("3000 random pictures: two ways of computing f agree", same_f);
    check("3000 random pictures: rank by rows, by columns and by components agree", same_rank);
    check("3000 random pictures: reduction keeps f up to the stated sign and gives a reduced graph", reduction);
    check("3000 random pictures: the canonical key does not depend on names or on the order of the classes", canonical);
    check("1000 random pictures: both homology programs have the alternating sum f", homology);
    check("1000 random pictures: certified Betti numbers equal the integral homology", certified);
    check("1000 random pictures: the fast bound is never below b", bound);

    // A graph with torsion: its independence complex is the barycentric subdivision of the projective plane with six vertices.
    int triangles[10][3] = {{0,1,3},{0,1,4},{0,2,4},{0,2,5},{0,3,5},{1,2,3},{1,2,5},{1,4,5},{2,3,4},{3,4,5}};
    std::set<int> cells; for (auto& t : triangles) for (int s = 1; s < 8; s++) { int c = 0; for (int i = 0; i < 3; i++) if (s >> i & 1) c |= 1 << t[i]; cells.insert(c); }
    std::vector<int> v(cells.begin(), cells.end()); Adjacency a; a.n = v.size(); memset(a.of, 0, sizeof a.of);
    for (int i = 0; i < a.n; i++) for (int j = 0; j < a.n; j++) if ((v[i] & ~v[j]) && (v[j] & ~v[i])) a.of[i] |= bit(j);
    auto h = ExactHomology().of(a);
    check("projective plane: the exact program finds the torsion group Z/2 in degree 1 and rank 0", h.text() == "1:Z/2,");

    // The pruning rules lose nothing: the search without them finds the same numbers of sets and the same largest |f|.
    for (int R = 3; R <= 6; R++) {
        auto t = table(R, true, true);
        check("rank " + std::to_string(R) + ": same table without conditions (T1) and (T2) and without rules A and B", t == table(R, false, false));
    }
    return failures ? 1 : 0;
}
