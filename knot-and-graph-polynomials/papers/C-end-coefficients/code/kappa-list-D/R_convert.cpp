// Used for: program D: Proposition prop:values.
// Build and run: see README.md of the folder code.
// Turn a list into the common form "rank smaller larger |f| canonical-form", sorted, without repetitions. Rank, sizes and f are computed again.
// usage: R_convert q FILE...   lines of Q_list: rank m n f rows
//        R_convert k FILE...   lines of the kappa programs: "f edges cuts [(a, b), ...] ; [cut, ...]", also several per line after " | "
//        R_convert b FILE...   lines of program B: "F f m n rows", other lines are skipped
#include "R_canon.hpp"
int main(int c, char** v) { Out o; size_t bad = 0; std::string kind = v[1];
    for (int i = 2; i < c; i++) { std::ifstream in(v[i]); std::string l; while (std::getline(in, l)) { if (l.empty() || l[0] == '#') continue;
        if (kind == "q") { std::istringstream s(l); int r, m, n; long f; s >> r >> m >> n >> f; std::vector<W> rows(n); for (auto& x : rows) s >> x; bool ok = !s.fail(); o.add(m, rows); if (!ok || rank_of(rows) != r || labs(f_of(m, rows)) != f || !good(m, rows)) bad++; }
        else if (kind == "b") { if (l[0] != 'F') continue; std::istringstream s(l); std::string w; long f; int m, n; s >> w >> f >> m >> n; std::vector<W> rows(n); for (auto& x : rows) s >> x; if (s.fail() || !good(m, rows) || labs(f_of(m, rows)) != labs(f)) bad++; else o.add(m, rows); }
        else { for (size_t p = l.find('['); p != std::string::npos;) { size_t q = l.find(';', p), z = l.find(']', q); if (q == std::string::npos) break;
                auto nums = [](std::string t) { for (char& ch : t) if (!isdigit(ch)) ch = ' '; std::istringstream s(t); std::vector<W> o; W x; while (s >> x) o.push_back(x); return o; };
                auto e = nums(l.substr(p, q - p)), cuts = nums(l.substr(q, z - q)); std::vector<W> rows; for (W k : cuts) { W r = 0; for (size_t d = 0; d + 1 < e.size(); d += 2) if ((k >> e[d] ^ k >> e[d + 1]) & 1) r |= W(1) << (d / 2); rows.push_back(r); }
                if (!good((int)e.size() / 2, rows)) bad++; else o.add((int)e.size() / 2, rows); p = l.find('[', z); } } } }
    o.print(); fprintf(stderr, "%zu graphs read, %zu with a wrong entry or not reduced, %zu classes\n", o.raw, bad, o.lines.size()); }
