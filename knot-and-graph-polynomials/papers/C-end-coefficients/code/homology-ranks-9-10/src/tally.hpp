// Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
// Build and run: see README.md of the folder code.
// What is counted for each pair of class sizes, and which graphs are kept for the output.
#pragma once
#include "homology.hpp"
#include <algorithm>
#include <map>
#include <string>
constexpr size_t KEEP = 6;   // at most so many different graphs with the largest b are kept for each pair of class sizes and part
struct Tally { U n = 0, more = 0, several = 0, zero = 0, open = 0, nowedge = 0, wide = 0; int f = 0, b = 0, bmore = 0, deg = 0; std::map<U, std::string> top; };
static U mixer(U x) { x += 0x9e3779b97f4a7c15ull; x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9ull; x = (x ^ x >> 27) * 0x94d049bb133111ebull; return x ^ x >> 31; }
// A number that is equal for isomorphic graphs. It is used only to print fewer repeats and in the tests.
static U invariant(const U* a, int n) { U c[64], d[64]; for (int v = 0; v < n; v++) c[v] = 1; for (int k = 0; k < 7; k++) { for (int v = 0; v < n; v++) { U t = 0; for (U m = a[v]; m; m &= m - 1) t += mixer(c[__builtin_ctzll(m)]); d[v] = mixer(t ^ mixer(c[v] + 7)); } memcpy(c, d, sizeof(U) * n); } U h = n; for (int v = 0; v < n; v++) h += mixer(c[v]); return h; }
static std::string text(int N, const std::vector<U>& rows, const Cells& r) { std::string o = std::to_string(N) + " " + std::to_string(rows.size()) + " f=" + std::to_string(r.alt()) + " b=" + std::to_string(r.sum()) + (r.wedge ? " wedge" : r.perfect ? " free" : " open") + " H="; for (int k = 0; k < DEG; k++) if (r.c[k]) o += std::to_string(k - 1) + ":" + std::to_string(r.c[k]) + ","; o += " rows"; for (U x : rows) o += " " + std::to_string(x); return o; }
struct Counter { std::map<int, Tally> t; std::vector<std::string> bad; Homology h; FILE* dump = nullptr; long floor_b = 1 << 30; std::map<U, std::string> large;
    // rows: the neighbourhoods of the larger class in the smaller class of N vertices. f: |f| computed in another way.
    void add(int N, const std::vector<U>& rows, long f) { int m = rows.size(); U a[64] = {0}; for (int i = 0; i < m; i++) { a[N + i] = rows[i]; for (U x = rows[i]; x; x &= x - 1) a[__builtin_ctzll(x)] |= U(1) << (N + i); }
        Cells r = h.of(a, (U(1) << (N + m)) - 1); int b = r.sum(), g = r.alt(), d = r.support(); if (g != f) { puts("the Euler characteristic is not f"); exit(8); }
        Tally& s = t[m]; s.n++; s.f = std::max(s.f, g); if (b > g) s.more++, s.bmore = std::max(s.bmore, b); s.several += d > 1; s.deg = std::max(s.deg, d); s.zero += !b; s.open += !r.perfect; s.nowedge += !r.wedge; if (b && r.high() - r.low() > 1) s.wide++;
        if (b > s.b) s.b = b, s.top.clear();
        if (b == s.b && s.top.size() < KEEP) { U k = invariant(a, N + m); if (!s.top.count(k)) s.top[k] = text(N, rows, r); }
        if (b >= floor_b) large.emplace(invariant(a, N + m), text(N, rows, r));
        if (!r.wedge) bad.push_back(text(N, rows, r));
        if (dump) { U k = invariant(a, N + m); int o[4] = {N, m, b, g}; fwrite(&k, 8, 1, dump); fwrite(o, 4, 4, dump); } } };
