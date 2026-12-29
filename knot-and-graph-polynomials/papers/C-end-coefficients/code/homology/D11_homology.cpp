// Used for: Theorem thm:betti, ranks up to 8.
// Build and run: see README.md of the folder code.
// Independent check of the Betti numbers in D9: reduced homology of the full independence complex by reduction of its boundary matrices.
// Shares no code with D9_homology.hpp. Input lines: "r m k ... rows a b c" (D9 format) or "r m k f a b c" (program C format);
// each number is the set of neighbours of one vertex of X among the m vertices of Y.
// Modulus 0 means integers: every pivot must be +1 or -1. If all are, every rank is the same over every field and the homology is free over Z.
// usage: D11_homology [moduli...] < graphs      default moduli: 0 2 3
// A line "E n x y x y ..." gives any graph by its edges and is done without deleting vertices first.
// output: r m k f b H=dim:rank,... Z=unit|NONUNIT rows ...
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std; typedef uint64_t u; typedef vector<pair<int, long>> Col;
static vector<u> prune(vector<u> a) {   // deletes v when some non-neighbour w has N(w) inside N(v); returns the induced graph
    size_t n = a.size(); u left = n == 64 ? ~0ull : (1ull << n) - 1; bool go = true;
    while (go) { go = false; for (size_t v = 0; v < n && !go; v++) if (left >> v & 1) for (size_t w = 0; w < n; w++) if (w != v && (left >> w & 1) && !(a[v] >> w & 1) && (a[w] & left) && !((a[w] & left) & ~a[v])) { left &= ~(1ull << v); go = true; break; } }
    vector<int> id; for (size_t v = 0; v < n; v++) if (left >> v & 1) id.push_back(v);
    vector<u> b(id.size(), 0); for (size_t i = 0; i < id.size(); i++) for (size_t j = 0; j < id.size(); j++) if (a[id[i]] >> id[j] & 1) b[i] |= 1ull << j; return b; }
static vector<long> homology(const vector<u>& a, long p, bool& unit) { int n = a.size(); vector<vector<u>> F(1, vector<u>{0}); unit = true;
    while (true) { vector<u> G; for (u s : F.back()) for (int v = s ? 64 - __builtin_clzll(s) : 0; v < n; v++) { bool ok = true; for (u t = s; t; t &= t - 1) if (a[__builtin_ctzll(t)] >> v & 1) { ok = false; break; } if (ok) G.push_back(s | 1ull << v); }
        if (G.empty()) break; sort(G.begin(), G.end()); F.push_back(G); }
    int top = F.size(); vector<long> rk(top + 1, 0); vector<char> dead;   // dead[j]: column j is known to reduce to zero
    for (int d = top - 1; d >= 1; d--) { const auto& C = F[d]; const auto& R = F[d - 1]; vector<char> next(R.size(), 0); vector<int> owner(R.size(), -1); vector<Col> kept; dead.resize(C.size(), 0);
        for (size_t j = 0; j < C.size(); j++) { if (dead[j]) continue; Col c; long s = 1; for (u t = C[j]; t; t &= t - 1, s = -s) c.push_back({int(lower_bound(R.begin(), R.end(), C[j] & ~(t & -t)) - R.begin()), p ? (s + p) % p : s}); sort(c.begin(), c.end());
            while (!c.empty() && owner[c.back().first] >= 0) { const Col& q = kept[owner[c.back().first]]; long m = c.back().second * q.back().second;   // the pivot of q is its own inverse for +-1
                if (p > 3) { fprintf(stderr, "only moduli 0, 2, 3\n"); exit(1); }
                Col e; size_t x = 0, y = 0; while (x < c.size() || y < q.size()) { if (y == q.size() || (x < c.size() && c[x].first < q[y].first)) e.push_back(c[x++]); else { long z = -m * q[y].second; int r = q[y].first; if (x < c.size() && c[x].first == r) z += c[x++].second; y++; if (p) z = ((z % p) + p) % p; if (z) e.push_back({r, z}); } } c.swap(e); }
            if (c.empty()) continue; if (!p && c.back().second != 1 && c.back().second != -1) { unit = false; return {}; }
            next[c.back().first] = 1; owner[c.back().first] = kept.size(); kept.push_back(c); rk[d]++; }
        dead = next; }
    vector<long> h; for (int d = 0; d < top; d++) h.push_back((long)F[d].size() - rk[d] - rk[d + 1]); return h; }
int main(int c, char** v) { vector<long> mod; for (int i = 1; i < c; i++) mod.push_back(atol(v[i])); if (mod.empty()) mod = {0, 2, 3}; string l; long n = 0, nonunit = 0, differ = 0;
    while (getline(cin, l)) { istringstream s(l);
        if (l[0] == 'E') { char ch; int N; s >> ch >> N; vector<u> a(N, 0); int x, y; while (s >> x >> y) { a[x] |= 1ull << y; a[y] |= 1ull << x; }   // any graph: "E n x y x y ..."; no vertex is deleted first
            for (long p : mod) { bool un; auto h = homology(a, p, un); printf("graph with %d vertices, modulus %ld:", N, p); if (!un) printf(" a pivot is not +-1"); for (size_t i = 0; i < h.size(); i++) if (h[i]) printf(" degree %d rank %ld", (int)i - 1, h[i]); puts(""); } n++; continue; } int r, m, k; if (!(s >> r >> m >> k)) continue; size_t q = l.find("rows"); vector<u> rows; if (q != string::npos) { s.clear(); s.str(l.substr(q + 4)); s.seekg(0); } else { long f; s >> f; } u x; while (s >> x) rows.push_back(x);
        if ((int)rows.size() != k) { puts("bad line"); return 1; }
        vector<u> a(m + k, 0); for (int i = 0; i < k; i++) for (int e = 0; e < m; e++) if (rows[i] >> e & 1) { a[e] |= 1ull << (m + i); a[m + i] |= 1ull << e; }
        auto g = prune(a); vector<long> h; bool allunit = true; for (long p : mod) { bool un; auto t = homology(g, p, un); if (!un) { allunit = false; nonunit++; continue; } if (h.empty()) h = t; else if (h != t) differ++; }
        long f = 0, b = 0; string o; for (size_t i = 0; i < h.size(); i++) { f += i & 1 ? -h[i] : h[i]; b += h[i]; if (h[i]) o += to_string((int)i - 1) + ":" + to_string(h[i]) + ","; }
        printf("%d %d %d f=%ld b=%ld H=%s Z=%s rows", r, m, k, labs(f), b, o.c_str(), allunit ? "unit" : "NONUNIT"); for (u t : rows) printf(" %llu", (unsigned long long)t); puts(""); n++; }
    fprintf(stderr, "%ld graphs, %ld with a pivot other than +-1, %ld where the moduli differ\n", n, nonunit, differ); }
