// kappa: the largest |f| over all reduced bipartite circle graphs of a given rank, for each pair of class sizes.
// Build: ./build.sh. Run: bin/kappa --rank 8 --threads 4 --out kappa8.txt; then bin/merge kappa8.txt
// Used for: general version of program E of Paper C (end coefficients), Section 9: the constants kappa(g) for g up to 10.
#include "../include/parts.hpp"
using namespace cg;

static const char* HELP =
"kappa: the largest |f| over all reduced bipartite circle graphs of rank R, for each pair of class sizes.\n"
"Records: T n m graphs largest|f|, and G n m |f| rows for one graph with the largest |f| of the part.\n"
"  --print-from F  also print every graph with |f| >= F\n";

struct Collect {
    long from; int n = 0; uint64_t graphs = 0; std::string text;
    struct Line { uint64_t number = 0; long f = -1; std::string best; };
    std::map<int, Line> table;
    void start(int size) { n = size; graphs = 0; text.clear(); table.clear(); }
    std::string line(const Mask* rows, int m, long f) { return "G " + std::to_string(n) + " " + std::to_string(m) + " " + std::to_string(f) + rows_text(rows, m) + "\n"; }
    void operator()(const Mask* rows, int m) {
        Adjacency a(n, rows, m);
        long f = labs(alternating_count(a.of, a.all()));
        graphs++;
        Line& l = table[m]; l.number++;
        if (f > l.f) l.f = f, l.best = f >= from ? "" : line(rows, m, f);
        if (f >= from) text += line(rows, m, f);
    }
    std::string records() {
        std::string t, g;
        for (auto& [m, l] : table) t += "T " + std::to_string(n) + " " + std::to_string(m) + " " + std::to_string(l.number) + " " + std::to_string(l.f) + "\n", g += l.best;
        return t + g + text;
    }
};

int main(int argc, char** argv) {
    long from = 1L << 40;
    Options o = read_options(argc, argv, HELP, [&](const std::string& a, auto next) { if (a != "--print-from") return false; from = number(a, next()); return true; });
    o.option = from == 1L << 40 ? "0" : "from" + std::to_string(from);
    return run_parts<Collect>("kappa", o, [&] { auto c = std::make_unique<Collect>(); c->from = from; return c; });
}
