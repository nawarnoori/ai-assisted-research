// Pictures: a tree T with a graph H on its points. The edges of T are the class Y, the edges of H are the class X, and x is adjacent
// to y when y lies on the tree path between the two ends of x. The rank over the field with two elements is the number of points
// minus the number of components of H. If T and H can be drawn together in the plane, the graph is a circle graph; this is not tested here.
//
// Text form of a picture: "any words T: 0-1 0-2 0-3 ; H: 1-2 2-3 1-3". The points are 0, 1, 2, ... without gaps.
#pragma once
#include "graph.hpp"
#include <numeric>
#include <sstream>

namespace cg {
struct Picture {
    int points = 0;
    std::vector<std::pair<int, int>> tree, chords;
};

// Returns false and a reason if the text is not a picture.
inline bool read_picture(const std::string& line, Picture& p, std::string& why) {
    size_t t = line.find("T:"), h = line.find("H:");
    if (t == std::string::npos || h == std::string::npos || h < t) { why = "the line has no T: and H:"; return false; }
    p = Picture();
    auto edges = [&](std::string s, std::vector<std::pair<int, int>>& out) {
        std::replace(s.begin(), s.end(), ';', ' ');
        std::stringstream in(s); std::string x;
        while (in >> x) {
            int a, b; char rest;
            if (sscanf(x.c_str(), "%d-%d%c", &a, &b, &rest) != 2 || a < 0 || b < 0 || a > 63 || b > 63) { why = "not an edge: " + x; return false; }
            out.push_back({a, b}); p.points = std::max({p.points, a + 1, b + 1});
        }
        return true;
    };
    if (!edges(line.substr(t + 2, h - t - 2), p.tree) || !edges(line.substr(h + 2), p.chords)) return false;
    if ((int)p.tree.size() != p.points - 1) { why = "T does not have one edge less than points"; return false; }
    if (p.tree.size() + p.chords.size() > 64) { why = "more than 64 edges"; return false; }
    return true;
}

inline int components(int points, const std::vector<std::pair<int, int>>& edges) {
    std::vector<int> r(points);
    std::iota(r.begin(), r.end(), 0);
    auto root = [&](int v) { while (r[v] != v) v = r[v] = r[r[v]]; return v; };
    for (auto [a, b] : edges) if (root(a) != root(b)) r[root(a)] = root(b), points--;
    return points;
}
inline int rank_of(const Picture& p) { return p.points - components(p.points, p.chords); }

// The bipartite graph of a picture. T must be connected.
inline Bipartite to_graph(const Picture& p) {
    std::vector<Mask> up(p.points, 0);         // tree edges between point 0 and each point
    std::vector<char> seen(p.points, 0);
    seen[0] = 1;
    for (bool again = true; again;) {
        again = false;
        for (size_t e = 0; e < p.tree.size(); e++)
            for (auto [a, b] : {p.tree[e], std::make_pair(p.tree[e].second, p.tree[e].first)})
                if (seen[a] && !seen[b]) { seen[b] = 1; up[b] = up[a] | bit(e); again = true; }
    }
    Bipartite g;
    g.ny = p.tree.size();
    for (auto [a, b] : p.chords) g.rows.push_back(up[a] ^ up[b]);
    return g;
}

// The zigzag picture with m >= 4 leaves: T has the leaves l_1, ..., l_m in order along a spine, two at each end of the spine and one at
// each inner point; H has the edges l_i l_(i+1) and l_i l_(i+2). Its rank is m-1 and |f| is the Fibonacci number F_m.
inline Picture zigzag(int m) {
    Picture p; p.points = 2 * m - 2;
    auto spine = [&](int j) { return m + j - 1; };   // j from 1 to m-2
    for (int j = 1; j < m - 2; j++) p.tree.push_back({spine(j), spine(j + 1)});
    for (int i = 1; i <= m; i++) p.tree.push_back({i - 1, spine(i <= 2 ? 1 : i >= m - 1 ? m - 2 : i - 1)});
    for (int i = 0; i + 1 < m; i++) p.chords.push_back({i, i + 1});
    for (int i = 0; i + 2 < m; i++) p.chords.push_back({i, i + 2});
    return p;
}
inline std::string picture_text(const Picture& p) {
    std::string s = "T:";
    for (auto [a, b] : p.tree) s += " " + std::to_string(a) + "-" + std::to_string(b);
    s += " ; H:";
    for (auto [a, b] : p.chords) s += " " + std::to_string(a) + "-" + std::to_string(b);
    return s;
}
}  // namespace cg
