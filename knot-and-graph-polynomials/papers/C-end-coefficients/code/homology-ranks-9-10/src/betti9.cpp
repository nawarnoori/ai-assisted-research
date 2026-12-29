// Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
// Build and run: see README.md of the folder code.
// Lists all reduced bipartite circle graphs with rho = RANK in which every vertex has at least two neighbours, and computes for each of
// them the homology of its independence complex. The search is mode "fast" of program E of Paper 4 (../../kappa-list-E/S_gen.cpp,
// class Work, unchanged except for the array sizes, which are those of W_gen.cpp). It uses no bound on |f| or b.
// usage: betti9 run RANK SIZES FIRST STEP OUTFILE     parts FIRST, FIRST+STEP, ...; one line for each finished part is added to OUTFILE
//        betti9 count RANK SIZES                       number of parts
//        betti9 parts RANK SIZES                       number, size of the smaller class, share of each part
// SIZES: all, or a list of sizes of the smaller class such as 16 or 16,17
#include "tally.hpp"
#include <ctime>
#include <fcntl.h>
#include <fstream>
#include <set>
#include <sstream>
#include <unistd.h>
using namespace std;
int R, N, NW; U nodes = 0; Counter* counter;
struct Bits { U w[11]; };
static inline int meetcount(const Bits& a, const Bits& b) { int c = 0; for (int i = 0; i < NW; i++) c += __builtin_popcountll(a.w[i] & b.w[i]); return c; }
static inline bool has(const Bits& a, int i) { return a.w[i >> 6] >> (i & 63) & 1; }
static inline void put(Bits& a, int i) { a.w[i >> 6] |= U(1) << (i & 63); }
static inline void drop(Bits& a, int i) { a.w[i >> 6] &= ~(U(1) << (i & 63)); }
static long value(const U* a, U s) { long sign = 1;
    for (;;) { if (!s) return sign; int v = -1, d = 99;
        for (U m = s; m; m &= m - 1) { int x = __builtin_ctzll(m), k = __builtin_popcountll(a[x] & s); if (k < d) { d = k; v = x; if (k < 2) break; } }
        if (d == 0) return 0;
        int u = __builtin_ctzll(a[v] & s); U without = s & ~(U(1) << u);
        if (d == 1) { sign = -sign; s = without & ~a[u]; continue; }
        return sign * (value(a, without) - value(a, without & ~a[u])); } }
static void report(const vector<U>& rows) { int m = rows.size(); U a[64] = {0}; for (int i = 0; i < m; i++) { a[N + i] = rows[i]; for (U x = rows[i]; x; x &= x - 1) a[__builtin_ctzll(x)] |= U(1) << (N + i); }
    counter->add(N, rows, labs(value(a, (U(1) << (N + m)) - 1))); }

struct Work { int np; vector<U> nb; vector<Bits> ok, fam; vector<int> want; vector<U> rows;
    Work(const vector<int>& mate) { vector<pair<int, int>> p; for (int i = 0; i < 2 * N; i++) for (int j = i + 1; j < 2 * N; j++) { U s = 0; int id = 0; for (int q = 0; q < 2 * N; q++) if (mate[q] > q) { bool a = q > i && q <= j, b = mate[q] > i && mate[q] <= j; if (a != b) s |= U(1) << id; id++; } if (__builtin_popcountll(s) > 1) p.push_back({i, j}), nb.push_back(s); }
        np = p.size(); NW = (np + 63) / 64; if (NW > 11) exit(4); Bits z; memset(&z, 0, sizeof z); ok.assign(np, z);
        for (int x = 0; x < np; x++) for (int y = 0; y < np; y++) { int a = p[x].first, b = p[x].second, c = p[y].first, d = p[y].second; bool in1 = a < c && c < b, in2 = a < d && d < b, on = c == a || c == b || d == a || d == b; if ((on || in1 == in2) && (nb[x] & ~nb[y]) && (nb[y] & ~nb[x])) put(ok[x], y); }
        for (int e = 0; e < N; e++) { Bits b = z; for (int x = 0; x < np; x++) if (nb[x] >> e & 1) put(b, x); fam.push_back(b); want.push_back(2); }
        for (int e = 0; e < N; e++) for (int g = 0; g < N; g++) if (g != e) { Bits b = z; for (int x = 0; x < np; x++) if ((nb[x] >> e & 1) && !(nb[x] >> g & 1)) put(b, x); fam.push_back(b); want.push_back(1); } }
    static bool inspan(U x, const U* piv) { while (x) { int b = __builtin_ctzll(x); if (!piv[b]) return false; x ^= piv[b]; } return true; }
    static bool insert(U x, U* piv) { while (x) { int b = __builtin_ctzll(x); if (!piv[b]) { piv[b] = x; return true; } x ^= piv[b]; } return false; }
    void go(Bits cand, const U* piv, int rk, const vector<pair<int, int>>& open) { nodes++;
        if (rk == R) for (int i = 0; i < NW; i++) for (U m = cand.w[i]; m; m &= m - 1) if (!inspan(nb[64 * i + __builtin_ctzll(m)], piv)) cand.w[i] &= ~(m & -m);
        for (;;) { int left = 0; for (int i = 0; i < NW; i++) left += __builtin_popcountll(cand.w[i]); if ((int)rows.size() + left < N) return;
            int best = 9999, which = -1; for (auto& o : open) { int c = meetcount(fam[o.first], cand); if (c < o.second) return; if (c - o.second < best) best = c - o.second, which = o.first; }
            if (rk < R) { U q[20]; memcpy(q, piv, sizeof q); int k = rk; for (int i = 0; i < NW && k < R; i++) for (U m = cand.w[i]; m && k < R; m &= m - 1) k += insert(nb[64 * i + __builtin_ctzll(m)], q); if (k < R) return; }
            if (which < 0) { // every remaining condition holds or concerns the rank or the size
                if (rk == R && (int)rows.size() >= N) report(rows);
                for (int x = 0; x < np; x++) if (has(cand, x)) { drop(cand, x); take(x, cand, piv, rk, open); } return; }
            int x = 0; for (int i = 0; i < NW; i++) if (U m = fam[which].w[i] & cand.w[i]) { x = 64 * i + __builtin_ctzll(m); break; }
            drop(cand, x); take(x, cand, piv, rk, open); } } // first all sets with x, then the loop continues without x
    void take(int x, const Bits& cand, const U* piv, int rk, const vector<pair<int, int>>& open) { Bits c; memset(&c, 0, sizeof c); for (int i = 0; i < NW; i++) c.w[i] = cand.w[i] & ok[x].w[i]; U q[20]; memcpy(q, piv, sizeof q); int k = rk + insert(nb[x], q); vector<pair<int, int>> o; o.reserve(open.size()); for (auto& y : open) { int w = y.second - has(fam[y.first], x); if (w) o.push_back({y.first, w}); } rows.push_back(nb[x]); go(c, q, k, o); rows.pop_back(); }
    void start() { Bits c; memset(&c, 0, sizeof c); for (int x = 0; x < np; x++) put(c, x); U piv[20] = {0}; vector<pair<int, int>> o; for (size_t i = 0; i < fam.size(); i++) o.push_back({(int)i, want[i]}); go(c, piv, 0, o); } };

// The systems of N disjoint chords, one for each class under rotations and reflections, in a fixed order. Bit q of a word: an opening bracket.
static vector<U> words(int n) { int L = 2 * n; vector<U> out; vector<int> d(L), e(L), mate(L); U w = 0; auto gen = [&](auto&& self, int i, int depth, vector<int>& st) -> void { if (i == L) {
            for (int q = 0; q < L; q++) d[q] = (mate[q] - q + L) % L;
            for (int q = 0; q < L; q++) e[(L - q) % L] = L - d[q];
            for (auto* s : {&d, &e}) for (int t = 0; t < L; t++) for (int q = 0; q < L; q++) { int z = q + t; int y = (*s)[z < L ? z : z - L]; if (y < d[q]) return; if (y > d[q]) break; }
            out.push_back(w); return; }
        if (depth < L - i) { st.push_back(i); w |= U(1) << i; self(self, i + 1, depth + 1, st); w &= ~(U(1) << i); st.pop_back(); } if (depth) { int a = st.back(); st.pop_back(); mate[a] = i; mate[i] = a; self(self, i + 1, depth - 1, st); st.push_back(a); } };
    vector<int> st; gen(gen, 0, 0, st); return out; }
static vector<int> mates(U w, int n) { vector<int> m(2 * n), st; for (int i = 0; i < 2 * n; i++) if (w >> i & 1) st.push_back(i); else { int a = st.back(); st.pop_back(); m[a] = i; m[i] = a; } return m; }

struct Part { int n, share, of; };
static const int SHARES = 256;   // every size of the smaller class is cut into so many parts
static vector<Part> all_parts(const string& sizes) { vector<int> l; if (sizes == "all") { for (int n = 2 * R - 2; n >= R; n--) l.push_back(n); l.insert(l.begin() + 1, 2 * R - 1); }
    else { stringstream s(sizes); string x; while (getline(s, x, ',')) { int n = atoi(x.c_str()); if (n < R || n > 2 * R - 1) { fprintf(stderr, "a size must be from RANK to 2 RANK - 1\n"); exit(2); } l.push_back(n); } }
    vector<Part> p; for (int n : l) for (int i = 0; i < SHARES; i++) p.push_back({n, i, SHARES}); return p; }
static double seconds() { timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

int main(int c, char** v) { string mode = c > 1 ? v[1] : ""; if (!((mode == "run" && c == 7) || ((mode == "count" || mode == "parts") && c == 4))) { fputs("usage: betti9 run RANK SIZES FIRST STEP OUTFILE | betti9 count|parts RANK SIZES\n", stderr); return 2; }
    R = atoi(v[2]); if (R < 3 || R > 10) { fputs("RANK must be from 3 to 10\n", stderr); return 2; } string sizes = v[3]; auto part = all_parts(sizes);
    if (mode == "count") { printf("%zu\n", part.size()); return 0; } if (mode == "parts") { for (size_t i = 0; i < part.size(); i++) printf("%zu %d %d %d\n", i, part[i].n, part[i].share, part[i].of); return 0; }
    string name = "rank" + to_string(R) + " sizes " + sizes; size_t first = atol(v[4]), step = atol(v[5]); if (!step || first >= step) { fputs("FIRST must be smaller than STEP\n", stderr); return 2; }
    // The parts that OUTFILE already holds. A last line that was cut off when the process was killed is removed from the file.
    set<size_t> done; { ifstream in(v[6]); stringstream s; s << in.rdbuf(); string all = s.str(); size_t whole = all.rfind('\n') == string::npos ? 0 : all.rfind('\n') + 1; stringstream l(all.substr(0, whole)); string x, head = name + " part ";
        while (getline(l, x)) { if (x.compare(0, head.size(), head) || x.size() < 4 || x.substr(x.size() - 4) != " end") { fprintf(stderr, "the output file holds a line that is not from this search: %.90s\n", x.c_str()); return 2; } done.insert(atol(x.c_str() + head.size())); }
        if (whole < all.size() && truncate(v[6], whole)) { perror("truncate"); return 2; } }
    int file = open(v[6], O_WRONLY | O_CREAT | O_APPEND, 0644); if (file < 0) { perror(v[6]); return 2; }
    const char* dog = getenv("BETTI_WATCHDOG"); const char* dump = getenv("BETTI_DUMP"); long floor_b = getenv("BETTI_FROM") ? atol(getenv("BETTI_FROM")) : 1 << 30; FILE* df = dump ? fopen(dump, "wb") : nullptr;
    vector<U> list; int have = 0; size_t todo = 0; for (size_t p = first; p < part.size(); p += step) todo += !done.count(p); fprintf(stderr, "%s: %zu parts to do in this process, %zu already finished\n", name.c_str(), todo, done.size());
    for (size_t p = first; p < part.size(); p += step) { if (done.count(p)) continue;
        if (dog && access((string("/proc/") + dog).c_str(), F_OK)) { fputs("the watchdog is gone, stopping\n", stderr); return 3; }
        N = part[p].n; if (have != N) { list = words(N); have = N; } double t0 = seconds(); Counter k; k.dump = df; k.floor_b = floor_b; counter = &k; nodes = 0; size_t used = 0;
        for (size_t i = part[p].share; i < list.size(); i += part[p].of) { used++; Work(mates(list[i], N)).start(); }
        ostringstream o; U n = 0; for (auto& [m, s] : k.t) n += s.n; char sec[32]; snprintf(sec, sizeof sec, "%.2f", seconds() - t0);
        o << name << " part " << p << " size " << N << " share " << part[p].share << " words " << used << " nodes " << nodes << " graphs " << n << " seconds " << sec;
        for (auto& [m, s] : k.t) o << " | T " << m << " " << s.n << " " << s.f << " " << s.b << " " << s.more << " " << s.bmore << " " << s.several << " " << s.deg << " " << s.zero << " " << s.open << " " << s.nowedge << " " << s.wide;
        for (auto& [m, s] : k.t) for (auto& [h, x] : s.top) o << " | G " << x;
        for (auto& [h, x] : k.large) o << " | L " << x;
        for (auto& x : k.bad) o << " | X " << x;
        o << " end\n"; string s = o.str(); size_t at = 0; while (at < s.size()) { ssize_t w = write(file, s.data() + at, s.size() - at); if (w < 0) { perror("write"); return 4; } at += w; } }
    if (df) fclose(df); fprintf(stderr, "%s: all parts of this process are finished, %.1f s of processor time\n", name.c_str(), seconds()); }
