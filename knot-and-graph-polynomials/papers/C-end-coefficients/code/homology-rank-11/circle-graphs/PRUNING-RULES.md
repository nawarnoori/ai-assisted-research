# The package circle-graphs: what is copied here, and why its pruning rules are valid

`include/` and `src/` are the files of the package which the run for rank 11 with a smaller class of 20 vertices used. They are unchanged copies. The search is that of program E of the paper, with the additional rules T1, T2, A, B and C below. The supplement of the paper (`supplement/search-rules.tex`) states and proves these rules in full. The shorter proofs below are copied from the README of the package. The author of the programs `D22_*` read them, compared them with the source and found no error. A referee of the paper proved them again, compared them with the source line by line, and found two places where the text skips a step (the size of X in rule A, and the sides and diagonals in rule B); the missing steps are in the supplement. Here R is the rank and n the number of chords.

Build, in this folder (g++ 11 or newer):

    g++ -O3 -march=native -std=c++20 -pthread src/homology.cpp -o homology
    g++ -O3 -march=native -std=c++20 -pthread src/merge.cpp -o merge

## How circle graphs are recognised

They are not tested; the search produces only circle graphs. Y is a system of n disjoint chords. A vertex of X is a pair of the 2n arcs between their ends, that is, a chord drawn outside the circle,
and the pairs of one set X do not cross each other. Every bipartite circle graph has such a drawing. `check-picture` accepts any graph H, and does not say whether the result is a circle graph.

## Why the pruning rules are valid

The regions of the disc are the points of a tree T whose edges are the chords of Y, and X gives a graph H on these points. Then x is adjacent to the tree edges on the path between its ends. Facts used below:

- H has no loop and no two edges with the same ends, because the graph is reduced. T and H together are drawn without crossings, so H is planar.
- The rank is n + 1 minus the number of components of H, because the path of x is the sum of the paths from a fixed point to its two ends.
- **(P)** A point with at most two tree edges lies in a component of H with at least three points. *Proof.* If the point is a leaf with tree edge e, the neighbours of e are the edges of H at this point; there are at
  least two, and they have different other ends. If the point has the two tree edges e and g, some x passes through e and not g, and some x′ through g and not e. Both end at this point, on different sides, so their other ends differ. ∎

| Rule | Statement | Proof |
|---|---|---|
| T1 | no leaf is joined to a point with exactly two tree edges | Let e be the edge at the leaf and g the other edge. A path through e and not g would be e alone, so x would have one neighbour. Hence N(e) ⊆ N(g). |
| T2 | 3R − 3·max(1, n+1−R−D) ≥ n, where D is the number of points with at least three tree edges | Let H have z isolated points, k₂ components with two points and k₃ larger ones. By (P), z + 2k₂ ≤ D and k₃ ≥ 1. Also z + k₂ + k₃ = n + 1 − R, so k₃ ≥ n+1−R−D. A planar graph with s ≥ 3 points has at most 3s − 6 edges. Since the sum of (size − 1) is R, \|X\| ≤ 3R − 2k₂ − 3k₃. |
| A | the same during the search, for the components of the chosen pairs. With a single points and c components of two points that contain a point as in (P), at least max((a+c)/2, (2a+c)/3) joins are still needed | Every final component with such a part has at least three points and arises from g ≥ 2 present ones by g − 1 joins. If it contains a′ and c′ of these parts, then g − 1 ≥ g/2 ≥ (a′+c′)/2. For g ≥ 3, g − 1 ≥ 2g/3 ≥ (2a′+c′)/3. For g = 2 not both parts are single points, so 2a′ + c′ ≤ 3. For the size of X: if d single points have three or more tree edges and p chosen components consist of two such points, the count of T2 gives \|X\| ≤ 3R − 3(n+1−R−d) + p. |
| B | when the rank is R, a component with s ≥ 3 points and A arcs has at most min(3s − 6, A − 3 + t) edges, where t counts the allowed pairs of consecutive arcs | Edges that do not cross are diagonals and sides of a polygon with A corners, and it has at most A − 3 diagonals without a crossing. |
| C | it is enough to ask N(e) ⊄ N(g) for tree edges with a common point | If N(e) ⊆ N(g), let h be the edge next to e on the way to g. A path with e and g contains h, so N(e) ⊆ N(h). The condition also gives e two neighbours: if N(e) = {x}, then x has another neighbour next to e, and N(e) lies in its neighbourhood. |

Every set X is found once for each system Y: when a pair is picked, the search goes through all sets with it and then through all sets without it, and it removes only pairs that no longer fit.
