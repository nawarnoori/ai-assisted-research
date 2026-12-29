// check-picture: checks one picture or a list of pictures (a tree with a graph on its points).
// Build: ./build.sh. Run: echo 'hexagon T: 0-1 0-2 0-3 ; H: 1-2 2-3 1-3' | bin/check-picture; or bin/check-picture --zigzag 10
// Used for: general front end of the project's program D13, which checked the proof of the exponential bound in Paper C.
#include "../include/homology.hpp"
#include "../include/picture.hpp"
#include "../include/two_step_cases.hpp"
#include <fstream>
#include <iostream>
using namespace cg;

static const char* HELP =
"check-picture [FILE]: reads pictures, one in each line, from FILE or standard input.\n"
"check-picture --zigzag M: the zigzag picture with M leaves (M from 4 to 17), whose |f| is the Fibonacci number F_M.\n"
"Form of a line: any words T: 0-1 0-2 0-3 ; H: 1-2 2-3 1-3     (T: edges of the tree, H: edges of the graph on its points)\n"
"For each picture it prints f and the rank, each computed in at least two ways, whether the graph is reduced, and b with its certificate.\n"
"Then it reduces the picture and checks on it every case of the proof of |f| <= a^rank b^|X| g^|Y| (include/two_step_cases.hpp).\n"
"The status is 0 only if all checks succeed.\n";

int main(int argc, char** argv) {
    std::vector<std::string> lines;
    if (argc > 1 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) { fputs(HELP, stdout); return 0; }
    if (argc == 3 && !strcmp(argv[1], "--zigzag")) {
        int m = atoi(argv[2]);
        if (m < 4 || m > 17) { fputs("M must be from 4 to 17, because at most 64 vertices are possible\n", stderr); return 2; }
        lines.push_back("zigzag with " + std::to_string(m) + " leaves " + picture_text(zigzag(m)));
    } else if (argc <= 2) {
        std::ifstream file;
        if (argc == 2) { file.open(argv[1]); if (!file) { fprintf(stderr, "cannot read %s\n", argv[1]); return 2; } }
        std::istream& in = argc == 2 ? file : std::cin;
        for (std::string l; getline(in, l);) if (!l.empty() && l[0] != '#') lines.push_back(l);
    } else { fputs(HELP, stderr); return 2; }

    int problems = 0;
    FastHomology fast;
    for (auto& line : lines) {
        Picture p; std::string why;
        if (!read_picture(line, p, why) || components(p.points, p.tree) != 1) { printf("PROBLEM: not a picture (%s): %s\n", why.empty() ? "T is not connected" : why.c_str(), line.c_str()); problems++; continue; }
        Bipartite g = to_graph(p);
        long f = alternating_count(g);
        bool good = true;
        printf("%s\n  |X| = %d, |Y| = %d, f = %ld", line.substr(0, line.find("T:")).c_str(), g.nx(), g.ny, f);
        if (g.ny <= 24) { long second = alternating_count_by_subsets(g); good &= second == f; printf(" (sum over subsets of Y: %ld)", second); }
        int r = rank_of(g), s = rank_of(p);
        good &= r == s;
        printf(", rank = %d (points minus components of H: %d), %s\n", r, s, is_reduced(g) ? "reduced" : "not reduced");
        Betti h = fast.of(Adjacency(g));
        good &= h.alternating() == labs(f);
        printf("  homology of the independence complex, degree:rank = %s  b %s %d, certificate: %s\n", h.text().c_str(), h.free ? "=" : "<=", h.total(), h.certificate());
        if (!good) { puts("  PROBLEM: two ways of computing the same number disagree"); problems++; }
        two_step_cases::Pic q; q.n = p.points;
        for (auto [a, b] : p.tree) q.T.push_back({a, b});
        for (auto [a, b] : p.chords) q.H.push_back({a, b});
        two_step_cases::reduceAndCheck(q, true);
    }
    puts("Cases of the proof, for all pictures together:");
    two_step_cases::summary();
    printf("%zu pictures, %d problems, %lld failures in the cases\n", lines.size(), problems, two_step_cases::failures);
    return problems || two_step_cases::failures ? 1 : 0;
}
