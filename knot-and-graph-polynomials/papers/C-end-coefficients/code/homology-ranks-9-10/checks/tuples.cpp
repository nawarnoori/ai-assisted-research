// Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
// Build and run: see README.md of the folder code.
// Reads graphs in the format of D9_out/rankR.txt ("R n m f=.. b=.. ... rows a b c") and writes the same dump as betti9 with BETTI_DUMP.
// It stops if the stored f, b or homology differs from the result of src/homology.hpp. usage: tuples OUT.dump < LIST
#include "../src/tally.hpp"
#include <iostream>
#include <sstream>
int main(int, char** v) { Counter k; k.dump = fopen(v[1], "wb"); std::string l; long lines = 0; while (std::getline(std::cin, l)) { std::istringstream s(l); int r, n, m; std::string f, b, w, H; s >> r >> n >> m >> f >> b >> w >> H; std::vector<U> rows; U x; std::istringstream q(l.substr(l.find("rows") + 4)); while (q >> x) rows.push_back(x);
        k.add(n, rows, atol(f.c_str() + 2)); U a[64] = {0}; for (int i = 0; i < m; i++) { a[n + i] = rows[i]; for (int e = 0; e < n; e++) if (rows[i] >> e & 1) a[e] |= U(1) << (n + i); }
        Homology h; if (text(n, rows, h.of(a, (U(1) << (n + m)) - 1)).find(" " + f + " " + b + " wedge " + H + " rows") == std::string::npos) { puts("different result"); return 1; } lines++; }
    fclose(k.dump); printf("%ld graphs of D9 have the same f, b and Betti numbers\n", lines); }
