// Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
// Build and run: see D22_run.sh and README.md of the folder code.
// The search of the package in ../circle-graphs (its headers are unchanged) with the output routine D22_hook.hpp in place of its own output.
// usage: D22_E RANK N PARTS FIRST STEP DIR LOG    parts are numbered as in bin/homology --parts PARTS; a part with a line "end" in LOG is skipped
#include "chord_systems.hpp"
#include "search.hpp"
#include "D22_hook.hpp"
#include <fstream>
#include <ctime>
static d22::Out OUT; static int N; static unsigned long long hits = 0;
struct Report { void operator()(const cg::Mask* rows, int m) { hits++; OUT.add(N, std::vector<uint64_t>(rows, rows + m)); } };
int main(int c, char** v) { if (c < 8) return 2; int R = atoi(v[1]); N = atoi(v[2]); int parts = atoi(v[3]), first = atoi(v[4]), step = atoi(v[5]); std::string dir = v[6], log = v[7]; OUT.bounds = getenv("D22_BOUND"); if (getenv("D22_SHOW")) OUT.show = atoi(getenv("D22_SHOW"));
    std::vector<char> done(parts, 0); { std::ifstream f(log); std::string l; while (getline(f, l)) if (l.compare(0, 4, "end ") == 0 && l.back() == ';') done[atoi(l.c_str() + 4)] = 1; }
    int last = getenv("D22_LAST") ? atoi(getenv("D22_LAST")) : parts; cg::ChordSystems Y(N, R); FILE* o = fopen(log.c_str(), "a"); if (!o) return 3; fputs("\n", o); Report r;
    cg::with_search(R, N, r, [&](auto& s) { for (int p = first; p < last; p += step) if (!done[p]) { clock_t t0 = clock(); auto h0 = hits; int systems = 0; for (size_t i = p; i < Y.count(); i += parts) { s.run(Y.system(i)); systems++; }
        std::string text = OUT.finish(dir + "/" + std::to_string(p), p, N); fprintf(o, "%send %d systems %d hits %llu seconds %.2f ;\n", text.c_str(), p, systems, hits - h0, double(clock() - t0) / CLOCKS_PER_SEC); fflush(o); } });
    fclose(o); }
