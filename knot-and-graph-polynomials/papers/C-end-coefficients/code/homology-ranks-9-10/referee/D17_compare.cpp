// Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
// Build and run: see README.md of the folder code.
// Compares two sets of files written by D17_hook.hpp. usage: D17_compare E-FILES... -- C-FILES...
// Per pair of class sizes: different graphs on each side, graphs on one side only, largest b, torsion.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <tuple>
#include <vector>
struct Rec { uint64_t hi, lo; unsigned char n, m, b, flag, f, deg, r[2]; };
static bool less(const Rec& a, const Rec& b) { return std::tie(a.n, a.m, a.hi, a.lo) < std::tie(b.n, b.m, b.hi, b.lo); }
static bool same(const Rec& a, const Rec& b) { return !less(a, b) && !less(b, a); }
int main(int c, char** v) { std::vector<Rec> s[2]; int k = 0; for (int i = 1; i < c; i++) { if (!strcmp(v[i], "--")) { k = 1; continue; } FILE* f = fopen(v[i], "rb"); if (!f) { perror(v[i]); return 1; } fseek(f, 0, SEEK_END); size_t n = ftell(f) / sizeof(Rec), o = s[k].size(); rewind(f); s[k].resize(o + n); if (fread(&s[k][o], sizeof(Rec), n, f) != n) return 1; fclose(f); }
    for (auto& x : s) { std::sort(x.begin(), x.end(), less); x.erase(std::unique(x.begin(), x.end(), same), x.end()); }
    struct T { size_t e = 0, c = 0, eo = 0, co = 0, more = 0, tors = 0, zero = 0; size_t top = 0, fd = 0; int b = 0, f = 0, fc = 0, deg = 0; }; std::map<std::pair<int, int>, T> t; size_t i = 0, j = 0; auto &E = s[0], &C = s[1];
    while (i < E.size() || j < C.size()) { bool e = i < E.size() && (j == C.size() || !less(C[j], E[i])), q = j < C.size() && (i == E.size() || !less(E[i], C[j])); const Rec& r = e ? E[i] : C[j]; T& x = t[{r.n, r.m}]; x.e += e; x.c += q; x.eo += e && !q; x.co += q && !e; if (e && q && E[i].f != C[j].f) x.fd++;
        if (e) { x.more += r.b > r.f; x.tors += r.flag; x.zero += !r.b; x.f = std::max<int>(x.f, r.f); x.deg = std::max<int>(x.deg, r.deg); if (r.b > x.b) x.b = r.b, x.top = 0; x.top += r.b == x.b; } if (q) x.fc = std::max<int>(x.fc, C[j].f); i += e; j += q; }
    puts("classes  different(E) different(C)  only E  only C  other f  max|f|E max|f|C  max b  graphs with max b  b>|f|  torsion  b=0  widest range of degrees"); T a; for (auto& [z, x] : t) { printf("%2d %2d %10zu %10zu %6zu %6zu %4zu %5d %5d %5d %6zu %10zu %4zu %9zu %d\n", z.first, z.second, x.e, x.c, x.eo, x.co, x.fd, x.f, x.fc, x.b, x.top, x.more, x.tors, x.zero, x.deg); a.e += x.e; a.c += x.c; a.eo += x.eo; a.co += x.co; a.tors += x.tors; a.fd += x.fd; }
    printf("all: %zu %zu, only E %zu, only C %zu, other f %zu, torsion %zu\n", a.e, a.c, a.eo, a.co, a.fd, a.tors); }
