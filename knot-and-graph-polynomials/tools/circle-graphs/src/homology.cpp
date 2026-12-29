// homology: the largest total rank b of the reduced homology of the independence complex, and certificates for its shape.
// Build: ./build.sh. Run: bin/homology --rank 8 --threads 4 --out h8.txt; then bin/merge h8.txt
// Used for: general version of the program betti9 of Paper C (end coefficients), Section 9.10: the bound b <= F_(g+1) up to genus 11.
#include "../include/homology.hpp"
#include "../include/parts.hpp"
using namespace cg;

static const char* HELP =
"homology: Betti numbers of the independence complexes of all reduced bipartite circle graphs of rank R.\n"
"  --mode full     (default) Betti numbers and certificates for every graph. Records:\n"
"                  T n m graphs max|f| max_b graphs_with_b>|f| largest_b_among_them graphs_with_several_degrees most_degrees\n"
"                    graphs_with_zero_homology not_certified_free not_certified_wedge lowest_and_highest_degree_differ_by_2_or_more\n"
"                  G n m |f| b certificate degree:rank,... rows     one graph with the largest b of the part\n"
"                  X (same form)                                    every graph that is not certified as a wedge of spheres\n"
"  --mode largest  only the largest b. A fast upper bound is computed first, and the Betti numbers only for graphs whose bound is above the\n"
"                  largest b found so far in the part. Records: T n m graphs max|f| max_b, and G as above\n"
"  --exact FILE    do not search. Read records G or X from FILE (- for standard input) and print the integral homology of each graph with\n"
"                  torsion, by a method that needs no certificate. A line 'E n a-b a-b ...' gives any graph with the vertices 0 to n-1.\n"
"                  Ranks of b that are not certified as free are upper bounds; this mode gives the exact values.\n";

struct Collect {
    bool full; int n = 0; uint64_t graphs = 0; FastHomology homology;
    struct Line { uint64_t number = 0, more = 0, several = 0, zero = 0, open = 0, no_wedge = 0, wide = 0; int f = 0, b = -1, more_b = 0, degrees = 0; std::string best; };
    std::map<int, Line> table; std::string open;
    void start(int size) { n = size; graphs = 0; table.clear(); open.clear(); }
    std::string line(const char* kind, const Mask* rows, int m, const Betti& h) {
        return std::string(kind) + " " + std::to_string(n) + " " + std::to_string(m) + " " + std::to_string(h.alternating()) + " " + std::to_string(h.total()) + " " + h.certificate() + " " + h.text() + rows_text(rows, m) + "\n";
    }
    void operator()(const Mask* rows, int m) {
        Adjacency a(n, rows, m);
        int f = labs(alternating_count(a.of, a.all()));
        graphs++;
        Line& l = table[m]; l.number++;
        l.f = std::max(l.f, f);
        if (!full && betti_bound(a.of, a.all()) <= l.b) return;
        Betti h = homology.of(a);
        int b = h.total();
        if (h.alternating() != f) { fputs("the alternating sum of the Betti numbers is not f\n", stderr); exit(8); }
        if (b > l.b) l.b = b, l.best = line("G", rows, m, h);
        if (!h.wedge) { l.no_wedge++; open += line("X", rows, m, h); }
        l.open += !h.free;
        if (!full) return;
        if (b > f) l.more++, l.more_b = std::max(l.more_b, b);
        l.several += h.degrees() > 1; l.degrees = std::max(l.degrees, h.degrees()); l.zero += !b;
        l.wide += b && h.high() - h.low() > 1;
    }
    std::string records() {
        std::ostringstream t; std::string g;
        for (auto& [m, l] : table) {
            t << "T " << n << " " << m << " " << l.number << " " << l.f << " " << l.b;
            if (full) t << " " << l.more << " " << l.more_b << " " << l.several << " " << l.degrees << " " << l.zero << " " << l.open << " " << l.no_wedge << " " << l.wide;
            t << "\n"; g += l.best;
        }
        return t.str() + g + open;
    }
};

static int exact(const std::string& name) {
    std::ifstream file;
    if (name != "-") { file.open(name); if (!file) wrong("cannot read " + name); }
    std::istream& in = name == "-" ? std::cin : file;
    std::string line; ExactHomology e; long graphs = 0, torsion = 0, different = 0;
    while (getline(in, line)) {
        std::stringstream s(line); std::string kind; s >> kind;
        Adjacency a; long stated = -1; std::string head;
        if (kind == "E") {
            s >> a.n; if (!s || a.n < 1 || a.n > 64) wrong("bad line: " + line);
            memset(a.of, 0, sizeof a.of);
            for (std::string x; s >> x;) { int u, v; if (sscanf(x.c_str(), "%d-%d", &u, &v) != 2 || u < 0 || v < 0 || u >= a.n || v >= a.n || u == v) wrong("not an edge: " + x); a.of[u] |= bit(v); a.of[v] |= bit(u); }
            head = "graph with " + std::to_string(a.n) + " vertices";
        } else if (kind == "G" || kind == "X") {
            std::vector<std::string> w; for (std::string x; s >> x;) w.push_back(x);
            if (w.size() < 2) wrong("bad line: " + line);
            Bipartite g; g.ny = atoi(w[0].c_str()); int m = atoi(w[1].c_str());
            if (m < 1 || g.ny < 1 || (int)w.size() < 2 + m) wrong("bad line: " + line);
            for (size_t i = w.size() - m; i < w.size(); i++) g.rows.push_back(strtoull(w[i].c_str(), nullptr, 10));
            if ((int)w.size() == m + 6) stated = atol(w[3].c_str());
            a = Adjacency(g); head = "classes " + w[0] + " " + w[1];
        } else continue;
        auto h = e.of(a);
        printf("%s: |f| %d, b %d over the rationals, homology %s%s\n", head.c_str(), h.alternating(), h.total(), h.text().c_str(), stated >= 0 && stated != h.total() ? ", DIFFERENT from the stated b" : "");
        graphs++; torsion += !h.torsion.empty(); different += stated >= 0 && stated != h.total();
    }
    printf("%ld graphs, %ld with torsion, %ld different from the stated b\n", graphs, torsion, different);
    return different ? 1 : 0;
}

int main(int argc, char** argv) {
    std::string mode = "full";
    if (argc == 3 && !strcmp(argv[1], "--exact")) return exact(argv[2]);
    Options o = read_options(argc, argv, HELP, [&](const std::string& a, auto next) { if (a != "--mode") return false; mode = next(); if (mode != "full" && mode != "largest") wrong("--mode is full or largest"); return true; });
    o.option = mode;
    return run_parts<Collect>("homology", o, [&] { auto c = std::make_unique<Collect>(); c->full = mode == "full"; return c; });
}
