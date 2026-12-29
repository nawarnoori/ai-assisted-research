# Reduced bipartite circle graphs: lists, the alternating count f, and homology

These programs work with the graphs behind the first and last coefficients of the Jones polynomial. A **circle graph** has a vertex for each chord of a
circle, and two vertices are adjacent when their chords cross. Here the graph Γ is bipartite, with the classes X and Y.

| Notation | Meaning |
|---|---|
| f(Γ) | sum of (−1)^\|S\| over all sets S of vertices without an edge inside, the empty set included |
| rank ρ(Γ) | rank of the matrix of Γ (rows X, columns Y) over the field with two elements |
| b(Γ) | total rank of the reduced homology of the independence complex of Γ; always \|f\| ≤ b |
| reduced | no neighbourhood lies inside another one of the same class. The programs also ask that every vertex has at least two neighbours |
| κ(g) | largest \|f\| at rank at most g |
| R, n, m | rank, size of the smaller class Y, size of the larger class X. By a theorem of Paper C, n and m are at most 2R − 1 |

## Programs

| Program | What it does |
|---|---|
| `enumerate` | lists all reduced bipartite circle graphs of rank R, for all sizes n or some of them |
| `kappa` | largest \|f\| for each pair of class sizes |
| `homology` | largest b, Betti numbers and certificates; with `--exact`, integral homology with torsion of given graphs |
| `check-picture` | f, rank, homology and the cases of the proof of the exponential bound for given pictures |
| `merge` | puts output files together, checks that every part is there exactly once, removes isomorphic repeats |

Each program explains itself with `--help`. The programs need a C++20 compiler (g++ 11 or newer) and Linux, and no other library.

    ./build.sh            # for this machine
    ./build.sh portable   # one file per program without shared libraries, for other x86-64 machines
    tests/run.sh          # all tests, about 15 seconds on three cores (and a minute for building, if needed)

## Examples

    bin/kappa --rank 8 --threads 4 --out k8.txt && bin/merge k8.txt          # largest value 34 = F_9
    bin/enumerate --rank 7 --out e7.txt && bin/merge --different list7.txt e7.txt    # 43,038 different graphs
    bin/homology --rank 9 --sizes 16 --mode largest --threads 6 --out h.txt && bin/merge h.txt
    grep '^G' h.txt | bin/homology --exact -                                 # exact homology of the printed graphs
    bin/check-picture --zigzag 12
    echo 'hexagon T: 0-1 0-2 0-3 ; H: 1-2 2-3 1-3' | bin/check-picture

**Stopping and carrying on.** The same command with the same `--out` file carries on: finished parts are left out, and an unfinished block at the end is removed.
**Several processes.** Give each process its own file and `--first I --step K`, then merge all files. `../distributed-run/` has scripts for shared machines.

## Formats

*Graph records* are lines `G n m ... r_1 ... r_m`. The number r_i, written in binary, is the set of neighbours in Y of the i-th vertex of X.

| Program | Records |
|---|---|
| `enumerate` | `T n m graphs`, then `G n m rows` for every graph |
| `kappa` | `T n m graphs max\|f\|`, `G n m \|f\| rows` |
| `homology` | `T n m graphs max\|f\| max_b ...` (columns in `--help`), `G n m \|f\| b certificate degree:rank,... rows`, and `X ...` in the same form for every graph without the certificate `wedge` |

*Parts.* For each size n the chord systems are divided into P shares; a part is one share of one size. The records of a part are followed by one line
`end program=... rank=... sizes=... parts=... option=... part=... records=... checksum=... seconds=...`. The number of graphs counts repeats: an isomorphic graph can be found from another drawing.

*Certificates.* `wedge`: the complex is proved to be contractible or a wedge of spheres. `free`: the homology is free and the ranks are exact. `open`: the ranks are only upper bounds; use `--exact`.

*Pictures.* A tree T with a graph H on its points. The edges of T are Y, the edges of H are X, and x is adjacent to y when y lies on the tree path between the ends of x.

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
`tests/run.sh` compares the tables for ranks 3 to 6 with those of the search without T1, T2, A and B. The number n ≤ 2R − 1 is taken from Paper C and is not tested here.

## Files

| File | Content |
|---|---|
| `include/graph.hpp` | graphs as bit rows, f in two ways, rank, reduction (twins, dominated vertices, vertices with one neighbour, isolated edges) |
| `include/canonical.hpp` | canonical form and a 128-bit key |
| `include/chord_systems.hpp`, `include/search.hpp` | the systems Y and the search for X |
| `include/homology.hpp` | fast bound, Betti numbers with certificates, integral homology with torsion |
| `include/picture.hpp`, `include/two_step_cases.hpp` | pictures, and the case checks of one proof |
| `include/parts.hpp` | parts, threads, output, carrying on |
| `INVENTORY.md`, `BENCHMARKS.md` | the older programs of the project, and the comparison with them |

## How the paper used these methods

Paper C (`../../papers/C-end-coefficients/`) used the older programs named in `INVENTORY.md`, and its folder keeps them unchanged. With them it shows κ(g) = F_(g+1) for small g, where F are the Fibonacci numbers, and the bound b ≤ F_(g+1) up to genus 11.
This package came later. It shares the search method with program E and must not be counted as an independent confirmation (see the end of `INVENTORY.md`).

## Speed

| Work, processor time on one core | Fastest older program | This package |
|---|---|---|
| rank 7, all sizes, largest \|f\| | 7.1 s | 0.17 s |
| rank 8, all sizes, largest \|f\| | 125 s | 5.9 s |
| rank 9, smaller class 16, largest \|f\| | 499 s | 20.6 s |
| rank 8, all sizes, homology with certificates | 136 s | 10.5 s |
| rank 10, smaller class 18, homology with certificates | 3.94 core-hours | 0.34 core-hours |

Details and exact commands are in `BENCHMARKS.md`.
