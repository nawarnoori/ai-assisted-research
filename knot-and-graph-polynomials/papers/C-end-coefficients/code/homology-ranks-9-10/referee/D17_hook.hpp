// Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
// Build and run: see README.md of the folder code.
// Takes the place of tally.hpp when the search of program E (../src/betti9.cpp) or of program C (../checks/listC.cpp,
// ../../kappa-list-C/Q2_list_filter.cpp) is compiled for the referee. For every graph found it computes the key of a canonical form;
// every new graph of this process is written to $D17_OUT (24 bytes: key, n, m, b, flags). With D17_HOM=1 the integral homology is computed too.
// D17_LIMIT=n: for every graph an upper bound for b, or the exact value if the bound is larger than n.
// D17_TABLE=file with lines "n m b": the exact value is computed when the bound is at least b, and the graph is printed if the value is.
// The rows of graphs whose key modulo $D17_MOD is 0 are printed to $D17_OUT.txt. The search itself is not changed.
#pragma once
#include "D17_lib.hpp"
#include <string>
typedef uint64_t U;
namespace d17 {
struct Rec { V hi, lo; unsigned char n, m, b, flag, f, deg, r[2]; };
struct Hook { std::vector<K> t; size_t used = 0; unsigned long long hits = 0; FILE *o, *x; bool hom; int limit; V mod; int top[32][32]; Morse M;
    Hook() : t(1 << 16, 0) { const char* s = getenv("D17_OUT"); if (!s) exit(7); o = fopen(s, "wb"); x = fopen((std::string(s) + ".txt").c_str(), "w"); hom = getenv("D17_HOM"); limit = getenv("D17_LIMIT") ? atoi(getenv("D17_LIMIT")) : 0; mod = getenv("D17_MOD") ? atol(getenv("D17_MOD")) : ~V(0); if (!o || !x) exit(7);
        memset(top, 0, sizeof top); if (const char* q = getenv("D17_TABLE")) { FILE* g = fopen(q, "r"); int n, m, b; if (!g) exit(7); while (fscanf(g, "%d %d %d", &n, &m, &b) == 3) top[n][m] = b; fclose(g); limit = 255; } }
    ~Hook() { fprintf(x, "end hits %llu different %zu\n", hits, used); fclose(o); fclose(x); }
    bool put(K k) { if (2 * used >= t.size()) { std::vector<K> old(2 * t.size(), 0); old.swap(t); for (K y : old) if (y) { size_t i = V(y) & (t.size() - 1); while (t[i]) i = (i + 1) & (t.size() - 1); t[i] = y; } }
        size_t i = V(k) & (t.size() - 1); while (t[i]) { if (t[i] == k) return false; i = (i + 1) & (t.size() - 1); } t[i] = k; used++; return true; }
    void add(int N, const std::vector<U>& rows, long f) { hits++; Gr g = graph(N, rows); K k0 = key(g), k = k0 ^ K(rows.size()) << 7 ^ K(N); if (!put(k)) return; Rec r{V(k0 >> 64), V(k0), (unsigned char)N, (unsigned char)rows.size(), 0, 0, (unsigned char)labs(f), 0, {0, 0}};
        // Without D17_HOM only an upper bound for b is stored (r[0] = 1); above $D17_LIMIT the exact value is computed.
        if (!hom && limit) { int z = bound(g.a, (V(1) << g.n) - 1); r.b = std::min(z, 255); r.r[0] = 1; }
        if (hom || (limit && r.b > limit) || (top[N][rows.size()] && r.b >= top[N][rows.size()])) { r.r[0] = 0; Hom h = M.of(g.a, (V(1) << g.n) - 1); if (!h.ok) { puts("bad boundary"); exit(8); } if (f >= 0 && h.f() != f) { puts("f differs"); exit(8); } r.b = h.b(); r.deg = h.b() ? h.high() - h.low() + 1 : 0; r.flag = !h.torsion.empty(); }
        fwrite(&r, sizeof r, 1, o); bool largest = !r.r[0] && top[N][rows.size()] && r.b >= top[N][rows.size()]; if (r.flag || largest || r.hi % mod == 0) { fprintf(x, "%s%d %zu f=%d b=%d rows", r.flag ? "TORSION " : largest ? "LARGEST " : "", N, rows.size(), r.f, r.b); for (U y : rows) fprintf(x, " %llu", (unsigned long long)y); fputs("\n", x); } } };
inline Hook& hook() { static Hook h; return h; } }
// The interface which betti9.cpp and listC.cpp expect.
#include <map>
struct Tally { U n = 0, more = 0, several = 0, zero = 0, open = 0, nowedge = 0, wide = 0; int f = 0, b = 0, bmore = 0, deg = 0; std::map<U, std::string> top; };
struct Counter { std::map<int, Tally> t; std::vector<std::string> bad; FILE* dump = nullptr; long floor_b = 0; std::map<U, std::string> large; void add(int N, const std::vector<U>& rows, long f) { t[rows.size()].n++; d17::hook().add(N, rows, f); } };
