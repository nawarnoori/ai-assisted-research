# Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
# Build and run: see D22_run.sh and README.md of the folder code.
# Makes D22_C.cpp from the source of program C of the paper. The search tree is not changed (D22_OLD=1 runs the original steps). Changes:
# (1) output by D22_hook.hpp; (2) the planarity test of T + chosen paths + one more path: points with at most one edge are deleted, points
# with two edges are replaced by an edge, and the rest is tested by D22_planar.hpp in place of Boost; (3) one tree is one part, with
# resumption; (4) the test whether an exchange of branches carries a set to itself ends early.
# usage: python3 -I D22_make_C.py CODE > D22_C.cpp     CODE is the folder code of the paper
import sys
s=open(sys.argv[1]+'/kappa-list-C/Q2_list_filter.cpp').read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
s='// Made by D22_make_C.py from Q2_list_filter.cpp (program C of the paper). See there for the changes.\n'+s
rep('#include <set>','#include <set>\n#include <fstream>\n#include <ctime>\n#include "D22_hook.hpp"\n#include "D22_planar.hpp"\nstatic d22::Out OUT; static d22::LeftRight LR; static bool OLD = getenv("D22_OLD");')
rep('EACH(i, cand) if (!planar(i)) cand','EACH(i, cand) if (!(OLD ? planar(i) : planar2(i))) cand')
rep('for (int s : sym) if (act(swaps[s], in) == in && act(swaps[s], cand) == cand && act(swaps[s], branch) == branch)', 'for (int s : sym) if (OLD ? act(swaps[s], in) == in && act(swaps[s], cand) == cand && act(swaps[s], branch) == branch : keeps(swaps[s], in) && keeps(swaps[s], branch) && keeps(swaps[s], cand))')
rep('    Mask act(const', '''    // Does q carry the set s to itself? The same as act(q, s) == s, with an early end.
    static bool keeps(const vector<int>& q, const Mask& s) { for (int k = 0; k < 3; k++) for (u64 x = s.w[k]; x; x &= x - 1) { int j = q[64 * k + __builtin_ctzll(x)]; if (!(s.w[j >> 6] >> (j & 63) & 1)) return false; } return true; }
    Mask act(const''')
rep('''    bool planar(int extra) const {''','''    bool planar2(int extra) const { u32 a[32] = {0}; auto put = [&](int x, int y) { a[x] |= 1u << y; a[y] |= 1u << x; }; for (auto [x, y] : t.e) put(x, y); for (int c : chosen) put(ends[c].first, ends[c].second); put(ends[extra].first, ends[extra].second);
        u32 left = (1u << t.n) - 1; for (u32 todo = left; todo;) { int v = __builtin_ctz(todo); todo &= todo - 1; if (!(left >> v & 1)) continue; int d = __builtin_popcount(a[v]); if (d > 2) continue; u32 N = a[v]; left &= ~(1u << v); todo |= N;
            for (u32 q = N; q; q &= q - 1) a[__builtin_ctz(q)] &= ~(1u << v); if (d == 2) put(__builtin_ctz(N), 31 - __builtin_clz(N)); a[v] = 0; }
        int n = __builtin_popcount(left); if (n < 5) return true; int name[32], k = 0; u32 b[32]; for (u32 q = left; q; q &= q - 1) name[__builtin_ctz(q)] = k++;
        for (u32 q = left; q; q &= q - 1) { int v = __builtin_ctz(q); u32 r = 0; for (u32 z = a[v]; z; z &= z - 1) r |= 1u << name[__builtin_ctz(z)]; b[name[v]] = r; } return LR.planar(n, b); }
    bool planar(int extra) const {''')
a=s.index('    void report() {'); b=s.index('};\nint main')
s=s[:a]+'    void report() { hits++; std::vector<uint64_t> rows; for (int c : chosen) rows.push_back(path[c]); OUT.add(m, rows); }\n};\n'+r'''// usage: D22_C RANK N FIRST STEP DIR LOG   (trees from the file $Q_TREES-(N+1); tree number k is part k; parts FIRST, FIRST + STEP, ...)
// D22_BOUND=1: upper bounds for b; D22_SHOW=v: print graphs with bound >= v. A tree with a line "end" in LOG is skipped.
int main(int c, char** v) { if (c < 7) return 2; FILTER = true; R = atoi(v[1]); CAP = 2 * R - 1; int m = atoi(v[2]), first = atoi(v[3]), step = atoi(v[4]); std::string dir = v[5], log = v[6];
    OUT.bounds = getenv("D22_BOUND"); if (getenv("D22_SHOW")) OUT.show = atoi(getenv("D22_SHOW")); vector<char> done(1, 0); { std::ifstream f(log); std::string l; while (getline(f, l)) if (l.compare(0, 4, "end ") == 0 && l.back() == ';') { int k = atoi(l.c_str() + 4); if (k >= (int)done.size()) done.resize(k + 1, 0); done[k] = 1; } }
    int last = getenv("D22_LAST") ? atoi(getenv("D22_LAST")) : 1 << 30; auto l = trees_cached(m + 1); if (done.size() < l.size()) done.resize(l.size(), 0); FILE* o = fopen(log.c_str(), "a"); if (!o) return 3; fputs("\n", o);
    for (int k = first; k < (int)l.size() && k < last; k += step) if (!done[k]) { Search s(l[k]); u64 n0 = nodes, h0 = hits; clock_t t0 = clock(); std::string text; if (s.tree_possible()) { vector<int> sym(s.swaps.size()); for (size_t i = 0; i < sym.size(); i++) sym[i] = (int)i; Mask all; for (int i = 0; i < s.np; i++) all |= one(i); s.run(0, all, sym); text = OUT.finish(dir + "/" + std::to_string(k), k, m); }
        fprintf(o, "%send %d nodes %llu hits %llu seconds %.2f ;\n", text.c_str(), k, (unsigned long long)(nodes - n0), (unsigned long long)(hits - h0), double(clock() - t0) / CLOCKS_PER_SEC); fflush(o); }
    fclose(o); }
'''
print(s,end='')
