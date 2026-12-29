# Used for: Theorem thm:twelve and Remark rem:thirteen (kappa(13) = 377), and the last row of Table tab:refined.
# Build and run: see README.md of the folder code. The method is explained in METHOD.md.
"""Second computation of |f|, the rank and the conditions for the first graphs in given outputs of W_direct (smallest |f| to print: 0). It reads the routines of W_lists.py. Output of the recorded run: results/random.txt; the inputs are not stored."""
import sys
src = open("W_lists.py").read().split("t, cls =")[0]; exec(src)
for name in sys.argv[1:]:
    done = 0
    for line in open(name):
        w = line.split()
        if w[0] != "G": continue
        r, n, m, f, *rows = map(int, w[1:]); cols = [sum(1 << i for i in range(m) if rows[i] >> j & 1) for j in range(n)]
        assert len(rows) == m and rank(rows) == r and f_cover(rows, n) == f, line
        for s in (rows, cols):
            assert all(a & ~b for i, a in enumerate(s) for j, b in enumerate(s) if i != j) and all(a.bit_count() > 1 for a in s)
        done += 1
    print(name, done, "graphs, all correct")
