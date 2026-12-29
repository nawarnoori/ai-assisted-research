// All systems of n disjoint chords in a circle, one for each class under rotations and reflections, without those that a proved
// condition excludes.
//
// A system is the same as a plane tree with n edges: the regions of the disc are the points of the tree and the chords are its edges.
// The 2n ends of the chords have the numbers 0 to 2n-1. The list `mate` gives for each end the other end of its chord.
//
// The search looks for sets X of further chords such that the bipartite graph of crossings is reduced and has rank R. A chord of X is
// an edge of a graph H on the points of the tree, and it crosses exactly the tree edges on the path between its two points. So two
// conditions on the tree alone are necessary (proofs in README.md, section "Why the pruning rules are valid"):
//   (T1) no leaf is joined to a point with exactly two tree edges;
//   (T2) if D points have three or more tree edges, then 3R - 3*max(1, n+1-R-D) >= n.
#pragma once
#include <algorithm>
#include <cstdint>
#include <vector>

namespace cg {
class ChordSystems {
public:
    // With filter = false every class is listed, also those that (T1) or (T2) excludes. This is used only in the tests.
    ChordSystems(int n, int rank, bool filter = true) : n(n), L(2 * n), R(rank), filter(filter), mate(L), step(L), back(L) {
        if (n < 2) return;
        // The smallest cyclic word begins with a chord whose ends are neighbours, so only these are generated.
        mate[0] = 1; mate[1] = 0;
        stack.push_back({-1, 1, 1});
        extend(2);
    }
    size_t count() const { return words.size(); }
    std::vector<int> system(size_t i) const {
        std::vector<int> m(L), open;
        for (int q = 0; q < L; q++)
            if (words[i] >> q & 1) open.push_back(q);
            else { m[q] = open.back(); m[open.back()] = q; open.pop_back(); }
        return m;
    }

private:
    // An open chord (or the whole circle at the bottom): its first end, the number of chords directly inside, how many are leaves.
    struct Open { int end, inside, leaves; };
    int n, L, R;
    bool filter;
    std::vector<int> mate, step, back;
    std::vector<Open> stack;
    std::vector<uint64_t> words;   // bit q is set if end q opens a chord
    uint64_t word = 1;
    int branching = 0;             // number of closed chords with at least two chords directly inside

    void extend(int i) {
        if (i == L) { finish(); return; }
        if ((int)stack.size() - 1 < L - i) {
            word |= uint64_t(1) << i;
            stack.push_back({i, 0, 0});
            extend(i + 1);
            stack.pop_back();
            word &= ~(uint64_t(1) << i);
        }
        if (stack.size() > 1) {
            Open top = stack.back();
            if (filter && top.inside == 1 && top.leaves == 1) return;   // condition (T1)
            stack.pop_back();
            Open before = stack.back();
            stack.back().inside++;
            stack.back().leaves += top.inside == 0;
            branching += top.inside >= 2;
            mate[top.end] = i; mate[i] = top.end;
            extend(i + 1);
            branching -= top.inside >= 2;
            stack.back() = before;
            stack.push_back(top);
        }
    }
    void finish() {
        if (filter) {
            const Open& root = stack[0];
            if (root.inside == 2 && root.leaves) return;                // condition (T1) at the outer region
            int D = branching + (root.inside >= 3);
            if (3 * R - 3 * std::max(1, n + 1 - R - D) < n) return;     // condition (T2)
        }
        // A rotation is a cyclic shift of the list of steps from each end to its mate; a reflection reverses it.
        for (int q = 0; q < L; q++) step[q] = (mate[q] - q + L) % L;
        for (int q = 0; q < L; q++) back[(L - q) % L] = L - step[q];
        for (const auto* s : {&step, &back})
            for (int t = 0; t < L; t++)
                for (int q = 0; q < L; q++) {
                    int z = q + t, y = (*s)[z < L ? z : z - L];
                    if (y < step[q]) return;   // a smaller word of the same class exists
                    if (y > step[q]) break;
                }
        words.push_back(word);
    }
};
}  // namespace cg
