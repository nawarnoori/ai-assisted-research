// merge: puts the output files of enumerate, kappa or homology together, and verifies that every part is there exactly once.
// Build: ./build.sh. Run: bin/merge out/*.txt
// Used for: general version of the scripts merge.py of the project's distributed searches.
#include "../include/canonical.hpp"
#include "../include/parts.hpp"
using namespace cg;

static const char* HELP =
"merge [--different FILE] FILES...: checks the output files of one search and prints the combined table.\n"
"The last line says COMPLETE, and the status is 0, only if every part appears exactly once, all parts belong to the same search, every\n"
"block has the stated number of records and the stated checksum, and every printed graph is reduced, has the stated rank and the stated |f|.\n"
"  --different FILE   write one graph for each isomorphism class among the printed graphs to FILE, with a key in front that is equal\n"
"                     exactly for isomorphic graphs (up to an accident of probability below 2^-80), in the order of the keys\n";

// What to do with each number behind "T n m": s add, M take the largest.
static const std::map<std::string, std::pair<std::string, std::vector<std::string>>> RULES = {
    {"enumerate count", {"s", {"graphs"}}}, {"enumerate list", {"s", {"graphs"}}},
    {"kappa", {"sM", {"graphs", "max|f|"}}},
    {"homology largest", {"sMM", {"graphs", "max|f|", "max b"}}},
    {"homology full", {"sMMsMsMssss", {"graphs", "max|f|", "max b", "b>|f|", "max b there", "sev.degrees", "most degrees", "zero", "not free", "not wedge", "wide"}}}};

int main(int argc, char** argv) {
    std::string different; std::vector<std::string> files;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--help" || a == "-h") { fputs(HELP, stdout); return 0; }
        if (a == "--different" && i + 1 < argc) different = argv[++i];
        else files.push_back(a);
    }
    if (files.empty()) { fputs(HELP, stderr); return 2; }

    std::string search, program; int rank = 0; size_t parts = 0; long problems = 0;
    std::map<size_t, int> times;
    std::map<std::pair<int, int>, std::vector<uint64_t>> table;
    std::map<std::pair<int, int>, std::pair<long, std::string>> best;    // graph with the largest value for each pair of sizes
    std::map<std::pair<int, int>, uint64_t> classes;
    std::map<Key, std::string> list; std::vector<std::string> open;
    std::string rule; std::vector<std::string> columns; double seconds = 0, longest = 0; uint64_t nodes = 0;
    auto problem = [&](const std::string& s) { if (problems++ < 20) printf("PROBLEM: %s\n", s.c_str()); };

    for (auto& name : files) {
        std::ifstream in(name);
        if (!in) { problem("cannot read " + name); continue; }
        std::string line, block; std::vector<std::string> records; bool broken = false; long at = 0;
        while (getline(in, line)) {
            at++;
            std::string where = name + " line " + std::to_string(at);
            if (in.eof()) { problem(where + " has no line break at its end"); broken = true; }
            if (line.compare(0, 4, "end ")) { records.push_back(line); block += line + "\n"; continue; }
            auto f = fields(line);
            std::vector<std::string> mine; mine.swap(records); std::string text; text.swap(block);
            std::string s = "program=" + f["program"] + " rank=" + f["rank"] + " sizes=" + f["sizes"] + " parts=" + f["parts"] + " option=" + f["option"];
            if (search.empty()) {
                search = s; rank = atoi(f["rank"].c_str());
                program = f["program"];
                auto r = RULES.find(program == "kappa" ? program : program + " " + f["option"]);
                if (r == RULES.end() || rank < 2) { problem(where + ": unknown search " + s); search.clear(); continue; }
                rule = r->second.first; columns = r->second.second;
                size_t sizes = f["sizes"] == "all" ? rank : 1 + std::count(f["sizes"].begin(), f["sizes"].end(), ',');
                parts = sizes * atol(f["parts"].c_str());
            }
            if (s != search) { problem(where + " belongs to another search: " + s); continue; }
            if (f["seconds"].empty() || std::to_string(mine.size()) != f["records"] || hex(checksum(text)) != f["checksum"]) { problem(where + ": the block does not agree with its end line"); continue; }
            size_t part = atol(f["part"].c_str());
            if (part >= parts) { problem(where + ": unknown part"); continue; }
            if (times[part]++) continue;                       // counted once only; reported below
            double t = atof(f["seconds"].c_str()); seconds += t; longest = std::max(longest, t); nodes += strtoull(f["nodes"].c_str(), nullptr, 10);
            uint64_t graphs = 0, printed = 0;
            for (auto& r : mine) {
                std::stringstream w(r); std::string kind; int n = 0, m = 0; w >> kind >> n >> m;
                if (kind == "T") {
                    std::vector<uint64_t> x; for (uint64_t v; w >> v;) x.push_back(v);
                    if (x.size() != rule.size()) { problem(where + ": bad record " + r); continue; }
                    graphs += x[0];
                    auto& y = table[{n, m}]; y.resize(rule.size(), 0);
                    for (size_t i = 0; i < x.size(); i++) y[i] = rule[i] == 's' ? y[i] + x[i] : std::max(y[i], x[i]);
                    continue;
                }
                printed++;
                long f = -1, value = 0; std::string skip;
                if (program == "kappa") { w >> f; value = f; }
                if (program == "homology") w >> f >> value >> skip >> skip;
                Bipartite g; g.ny = n; for (Mask x; w >> x;) g.rows.push_back(x);
                bool right = (kind == "G" || kind == "X") && n > 0 && m > 0 && n + m <= 64 && g.nx() == m;
                for (Mask x : g.rows) right = right && !(x & ~first_bits(n));
                if (!right || rank_of(g) != rank || !is_reduced(g) || (f >= 0 && labs(alternating_count(g)) != f)) { problem(where + ": a graph does not pass the checks: " + r); continue; }
                if (kind == "X") { open.push_back(r); continue; }
                if (f >= 0) { auto& b = best[{n, m}]; if (b.second.empty() || value > b.first || (value == b.first && r < b.second)) b = {value, r}; }
                if (!different.empty()) {
                    // A graph with several components can occur for two pairs of sizes; it is then counted once for each pair.
                    Key k = canonical_key(Adjacency(g)) ^ (Key(n) * 0x9e3779b97f4a7c15ull << 32);
                    if (list.emplace(k, r).second) classes[{n, m}]++;
                }
            }
            if (std::to_string(graphs) != f["graphs"] || (search.find("option=list") != std::string::npos && printed != graphs)) problem(where + ": the number of graphs is wrong");
        }
        if (!records.empty() || broken) problem(name + ": " + std::to_string(records.size()) + " lines at the end belong to no finished part");
    }

    size_t missing = 0, twice = 0; std::string which;
    for (size_t p = 0; p < parts; p++) { int k = times.count(p) ? times[p] : 0; missing += k == 0; twice += k > 1; if (k != 1 && which.size() < 200) which += " " + std::to_string(p); }
    printf("%s: %zu of %zu parts are present, %zu missing, %zu more than once\n", search.c_str(), parts - missing, parts, missing, twice);
    if (!which.empty()) printf("missing or repeated:%s\n", which.c_str());
    printf("processor time %.3f core-hours (%.1f s), longest part %.1f s, nodes of the search %llu\n", seconds / 3600, seconds, longest, (unsigned long long)nodes);
    printf("%3s %3s", "n", "m"); for (auto& c : columns) printf(" %12s", c.c_str()); if (!different.empty()) printf(" %12s", "different"); puts("");
    std::vector<uint64_t> all(rule.size(), 0);
    for (auto& [k, x] : table) {
        printf("%3d %3d", k.first, k.second);
        for (size_t i = 0; i < x.size(); i++) { printf(" %12llu", (unsigned long long)x[i]); all[i] = rule[i] == 's' ? all[i] + x[i] : std::max(all[i], x[i]); }
        if (!different.empty()) printf(" %12llu", (unsigned long long)classes[k]);
        puts("");
    }
    printf("all    "); for (uint64_t x : all) printf(" %12llu", (unsigned long long)x); if (!different.empty()) printf(" %12zu", list.size()); puts("");
    if (program == "kappa" || program == "homology") printf("F_%d = %ld\n", rank + 1, fibonacci(rank + 1));
    for (auto& [k, b] : best) printf("example of the largest value: %s\n", b.second.c_str());
    std::sort(open.begin(), open.end());
    if (program == "homology") printf("graphs without a certificate: %zu\n", open.size());
    for (auto& x : open) printf("%s\n", x.c_str());
    if (!different.empty()) {
        std::ofstream out(different);
        for (auto& [k, r] : list) out << key_text(k) << " " << r << "\n";
        out.flush();
        if (!out) problem("cannot write " + different);
    }
    bool complete = !search.empty() && !missing && !twice && !problems;
    puts(complete ? "COMPLETE: every part is there exactly once, and all checks succeed" : "NOT COMPLETE: the table above may lack graphs");
    return complete ? 0 : 1;
}
