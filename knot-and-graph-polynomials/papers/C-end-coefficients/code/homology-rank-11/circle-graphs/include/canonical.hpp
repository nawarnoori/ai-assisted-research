// A key that is equal for isomorphic graphs, and the comparison of lists of graphs.
//
// canonical_form gives the smallest adjacency list over the orders of the vertices that remain after colour refinement: vertices are
// separated by a colour that depends on the colours of their neighbours; if a class of equal colour is left, each of its vertices is
// singled out in turn. Components are treated one by one and sorted. Two graphs are isomorphic exactly when their forms are equal.
// The colours are hash values, so the form of a graph never depends on the names of its vertices, and equal forms always mean
// isomorphic graphs because the form contains the whole adjacency list. canonical_key is a 128-bit hash of the form.
#pragma once
#include "graph.hpp"

namespace cg {
typedef unsigned __int128 Key;
inline Mask scramble(Mask x) {
    x += 0x9e3779b97f4a7c15ull;
    x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9ull;
    x = (x ^ x >> 27) * 0x94d049bb133111ebull;
    return x ^ x >> 31;
}

class CanonicalForm {
    const Mask* adjacent = nullptr;
    Mask part = 0;
    int n = 0;
    std::vector<Mask> best;

    int classes(const Mask* colour) const {
        Mask s[64]; int k = 0;
        for (Mask m = part; m; m &= m - 1) s[k++] = colour[lowest(m)];
        std::sort(s, s + k);
        return int(std::unique(s, s + k) - s);
    }
    void refine(Mask* colour) const {
        for (int k = classes(colour); k < n;) {
            Mask next[64];
            for (Mask m = part; m; m &= m - 1) {
                int v = lowest(m); Mask sum = 0;
                for (Mask q = adjacent[v]; q; q &= q - 1) sum += scramble(colour[lowest(q)]);
                next[v] = scramble(colour[v] * 3 + scramble(sum));
            }
            for (Mask m = part; m; m &= m - 1) colour[lowest(m)] = next[lowest(m)];
            int now = classes(colour);
            if (now == k) break;
            k = now;
        }
    }
    void branch(const Mask* given) {
        Mask colour[64];
        for (Mask m = part; m; m &= m - 1) colour[lowest(m)] = given[lowest(m)];
        refine(colour);
        std::pair<Mask, int> order[64]; int k = 0;
        for (Mask m = part; m; m &= m - 1) order[k++] = {colour[lowest(m)], lowest(m)};
        std::sort(order, order + n);
        int at = -1, size = 99;               // the first of the smallest classes with more than one vertex
        for (int i = 0, j; i < n; i = j) {
            for (j = i; j < n && order[j].first == order[i].first;) j++;
            if (j - i > 1 && j - i < size) size = j - i, at = i;
        }
        if (at < 0) {
            int place[64]; std::vector<Mask> form(n, 0);
            for (int i = 0; i < n; i++) place[order[i].second] = i;
            for (int i = 0; i < n; i++) for (Mask q = adjacent[order[i].second]; q; q &= q - 1) form[i] |= bit(place[lowest(q)]);
            if (best.empty() || form < best) best = form;
            return;
        }
        for (int i = at; i < at + size; i++) {
            Mask old = colour[order[i].second];
            colour[order[i].second] = scramble(old ^ 0x5bd1e995);
            branch(colour);
            colour[order[i].second] = old;
        }
    }

public:
    std::vector<Mask> of(const Adjacency& g) {
        std::vector<std::vector<Mask>> forms;
        for (Mask left = g.all(); left; left &= ~part) {
            part = left & -left;
            for (Mask fresh = part; fresh;) {
                Mask near = 0;
                for (; fresh; fresh &= fresh - 1) near |= g.of[lowest(fresh)];
                fresh = near & ~part; part |= near;
            }
            adjacent = g.of; n = size_of(part); best.clear();
            Mask one[64]; for (Mask& c : one) c = 1;
            branch(one);
            forms.push_back(best);
        }
        std::sort(forms.begin(), forms.end());
        std::vector<Mask> all;
        for (auto& f : forms) { all.push_back(f.size()); all.insert(all.end(), f.begin(), f.end()); }
        return all;
    }
};
inline Key canonical_key(const Adjacency& g) {
    static thread_local CanonicalForm c;
    Mask a = 1, b = 2;
    for (Mask x : c.of(g)) { a = scramble(a ^ x); b = scramble(b + x * 0xc2b2ae3d27d4eb4full); }
    return Key(a) << 64 | b;
}
inline std::string key_text(Key k) { char s[40]; snprintf(s, sizeof s, "%016llx%016llx", (unsigned long long)(k >> 64), (unsigned long long)k); return s; }
}  // namespace cg
