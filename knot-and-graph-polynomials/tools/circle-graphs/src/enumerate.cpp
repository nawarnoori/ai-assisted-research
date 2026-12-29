// enumerate: lists all reduced bipartite circle graphs of a given rank in which every vertex has at least two neighbours.
// Build: ./build.sh. Run: bin/enumerate --rank 7 --out rank7.txt --threads 4; then bin/merge --different rank7-list.txt rank7.txt
// Used for: general version of program E of Paper C (end coefficients), which gave the lists of ranks 7 to 10.
#include "../include/parts.hpp"
using namespace cg;

static const char* HELP =
"enumerate: all reduced bipartite circle graphs of rank R in which every vertex has at least two neighbours.\n"
"One record for each graph found: G, size n of the smaller class, size m of the larger class, and for each of the m vertices its\n"
"neighbours among the n vertices as a binary number. Isomorphic graphs can be found several times; merge --different removes repeats.\n"
"  --count-only    print no graphs, only their number for each pair of class sizes (records T n m number)\n";

struct Collect {
    bool list; int n = 0; uint64_t graphs = 0; std::string text; std::map<int, uint64_t> number;
    void start(int size) { n = size; graphs = 0; text.clear(); number.clear(); }
    void operator()(const Mask* rows, int m) {
        graphs++; number[m]++;
        if (list) text += "G " + std::to_string(n) + " " + std::to_string(m) + rows_text(rows, m) + "\n";
    }
    std::string records() {
        std::string t;
        for (auto [m, k] : number) t += "T " + std::to_string(n) + " " + std::to_string(m) + " " + std::to_string(k) + "\n";
        return t + text;
    }
};

int main(int argc, char** argv) {
    bool list = true;
    Options o = read_options(argc, argv, HELP, [&](const std::string& a, auto) { if (a != "--count-only") return false; list = false; return true; });
    o.option = list ? "list" : "count";
    return run_parts<Collect>("enumerate", o, [&] { auto c = std::make_unique<Collect>(); c->list = list; return c; });
}
