# Program W: how it lists the graphs, and why none is lost

Program W (`W_direct.cpp`) lists all drawings of the graphs in L(r) whose smaller class Y has n vertices. L(r) is the set of reduced bipartite circle graphs of rank r in which every vertex has at least two neighbours. X is the other class, so |X| ≥ n. Labels such as `thm:size` are those of `paper.tex`.

1. **The model.** Y is a system of n disjoint chords in the disc, that is, a plane tree T with n edges whose points are the regions of the disc. One tree is taken from each class under rotation and reflection. X is a set of chords outside the disc which do not cross. It gives a graph H on the points of T, and H has n + 1 − r components, because the rank is n + 1 minus this number. A vertex x of X is adjacent to the tree edges on the path between its two ends.
2. **Few points of T are empty.** Let q components of H have an edge. By formula `eq:blocks`, |X| ≤ 2r − q, because there are at least as many blocks as such components. Since |X| ≥ n, q ≤ 2r − n. So exactly n + 1 − r − q points of T are empty, that is, no element of X ends there.
3. **An empty point has at least three tree edges.** With one tree edge, this edge would be an isolated vertex. With two, both would have the same neighbours.
4. **The search for X.** The program chooses T and the empty points first. X is then a set of sides and diagonals, without crossings, of the polygon whose corners are the k corners at the other points. There are at most k − 3 diagonals without crossings, so |X| is at most the number of sides which are still allowed plus k − 3.
5. **Only neighbouring tree edges are compared.** The condition N(e) ⊄ N(g) is asked only for tree edges e, g with a common point. This is enough: if N(e) ⊆ N(g), let h be the edge next to e on the way to g. A path through e and g contains h, so N(e) ⊆ N(h). The condition also gives e two neighbours.
6. **No leaf lies next to a point with exactly two tree edges.** Let e be the edge at the leaf and g the other edge. A path through e and not through g would be e alone, and x would have only one neighbour. So N(e) ⊆ N(g), which is excluded.
7. **Every X is found once for each T.** The program picks a chord, goes through all sets with it, and then through all sets without it. It removes only chords which can no longer belong to X.

For n = 2r − 1 there is one component with an edge, and every point is a leaf or an empty point with exactly three tree edges.

## What the program relies on, and what it does not test

- The bound that a class has at most 2r − 1 vertices (`thm:size`) and formula `eq:blocks`, which follows from its proof. All searches of the paper for r ≥ 8 rely on `thm:size`, and none of them tests it.
- The model with chords inside and outside a circle is the one of programs D and E. Only program C uses another description. The order of the search and the conditions 2 to 4 are new. No code of programs A to G is used. The author had read the paper, the source of F, the first lines of E and the README of the package `circle-graphs` (see `../homology-rank-11/circle-graphs/`), where condition 6 also occurs.

## Comparisons

Programs W and E count the same thing: pairs of a system Y, up to rotations and reflections, and a set X. The numbers and the largest |f| agree for all pairs of class sizes for r = 8, 9 and 10, and for r = 11 with classes 20, 20 and 20, 21. The graphs with large |f| were tested again by `W_lists.py` with other code (rank, reducedness, |f| as a sum over subsets) and compared up to isomorphism with the stored lists. There was no difference (`results/cmp_*`).

The values for r = 11 with a smaller class of 19 or 21 vertices and for r = 12 come from program W alone. Programs F and G confirm that no graph has |f| ≥ 95 for r = 11 and a class of 19 vertices, or |f| ≥ 189 for r = 12 and a class of 22. The log files `results/F_*.log` are runs of program F on the graphs which W found, in place of the lists of C and E. Program G was not run again on these.
